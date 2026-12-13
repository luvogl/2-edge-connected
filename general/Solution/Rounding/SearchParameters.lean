module

public import Solution.Rounding.EllipsoidSearch
public import Solution.Machines.GraphValues
import all Solution.Rounding.SearchRegion
import all Solution.Optimization.ExactLP.Slack.BinaryLPEllipsoidInitial
import all Solution.Optimization.ExactLP.Slack.BoundedLPBitBounds
import all Solution.Optimization.ExactLP.Slack.EllipsoidProgress
import all Solution.Optimization.ExactLP.Slack.BoundedLPFeasibilityGap
import Solution.Optimization.ExactLPBridge
import Solution.Machines.GraphHeader
import Solution.Graph.QueryOperations
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.Composition
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Budget the fixed-width ellipsoid calculation from a vector of graph
prices and a constant margin coordinate. The stored LP layout is used
only by the shared precision and grid routines. -/

public section
noncomputable section
open Finset
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace WeightedECSS.Rounding
open Graph ExactLP

private def marginSize : ℚ := ((2 : ℕ)^(marginExponent+1) : ℕ)

private def precisionData (G : Graph) : ListedRationalLP :=
  (List.ofFn G.c ++ [0,marginSize],[])

private abbrev precisionLength (G : Graph) := (listedLPWord (precisionData G)).length

private lemma precision_dim (G : Graph) : (precisionData G).1.length = Dimension G := by
  simp [precisionData]

private lemma precision_rect (G : Graph) : ListedLPRectangular (precisionData G) := by
  simp [ListedLPRectangular,precisionData]

private def precisionQuery : WordQuery graphWord (fun G => listedLPWord (precisionData G)) :=
  let raw := WordQuery.id graphWord
  let m := raw.edgeTicks (G := id)
  let n := m.nextTicks.nextTicks.natValue
  let c := raw.mapOutput Machine.graphPriceVector (fun G => by simpa using Machine.runs_graphPriceVector G [])
  (n.append ((WordQuery.const graphWord (natWord 0)).append
    (c.append (WordQuery.const graphWord (ratWord 0 ++ ratWord marginSize))))).castOutput
      (fun G => by
        simp only [precisionData,listedLPWord,vectorWord,List.length_append,List.length_ofFn,List.length_cons,
        List.length_nil,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
        have hNat (n : ℕ) : ExactLP.natWord n = natWord n := rfl
        simp only [hNat,ExactLP.ratWord_eq,id_eq,Nat.zero_add,Nat.add_assoc]
        rw [show ExactLP.ratWord = ratWord from funext ExactLP.ratWord_eq])

private lemma price_wire_length (G : Graph) (q : ℚ) (hq : q ∈ (precisionData G).1) :
    (ratWord q).length ≤ precisionLength G := by
  have hh := encoded_member_length_le ExactLP.ratWord _ _ hq
  rw [ExactLP.ratWord_eq] at hh
  unfold precisionLength listedLPWord
  simp only [List.length_append]
  omega

private lemma price_parts (G : Graph) (e : E G) :
    (G.c e).den ≤ 2^precisionLength G ∧ (G.c e).num.natAbs ≤ 2^precisionLength G :=
  rat_parts_le_power_of_wire_length _ _ (price_wire_length G _ (by simp [precisionData]))

private lemma precision_large (G : Graph) : marginExponent+2 ≤ precisionLength G := by
  have hh := price_wire_length G marginSize (by simp [precisionData])
  have hs : marginExponent+1 < ((2 : ℕ)^(marginExponent+1)).size := by
    have h := Nat.lt_size_self ((2 : ℕ)^(marginExponent+1))
    by_contra! hBad
    exact h.not_ge (Nat.pow_le_pow_right (by decide) hBad)
  rw [← ExactLP.ratWord_eq,rat_word_length] at hh
  simp only [marginSize,Rat.num_natCast,Int.natAbs_natCast] at hh
  omega

private lemma inner_large (G : Graph) :
    marginExponent+3*precisionLength G+2+(G.m+3) ≤ lpEllipsoidInnerExponent (precisionLength G) (Dimension G) := by
  have hL := precision_large G
  let L := precisionLength G
  let P := 4*L+listedLPPrecision L+8
  have hP : 4*L+8 ≤ P := by dsimp only [P]; omega
  have hp : 1 ≤ P := by omega
  have hsq : P ≤ P^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hp
  have hGap : P ≤ feasibilityGapExponent L := by
    change P ≤ 2*P^3+6*P^2
    omega
  unfold lpEllipsoidInnerExponent Dimension
  change marginExponent+3*L+2+(G.m+3) ≤ feasibilityGapExponent L+2+L+(G.m+2)
  omega

private lemma paid_price (G : Graph) (e : E G) (he : e ∈ G.links) :
    inverseDyadic (precisionLength G) ≤ (G.c e : ℝ) := by
  let L := precisionLength G
  let q := G.c e
  have hq : 0 < q := lt_of_le_of_ne (G.nonneg e) (fun h => (mem_sdiff.mp he).2 ((G.mem_free_iff e).mpr h.symm))
  have hd : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
  have hD : (q.den : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast (price_parts G e).1
  have hn : (0 : ℤ) < q.num := Rat.num_pos.mpr hq
  have hN : (1 : ℝ) ≤ q.num := by exact_mod_cast (show (1 : ℤ) ≤ q.num by omega)
  have heq : (q : ℝ) = (q.num : ℝ)/(q.den : ℝ) := by
    have h := congrArg (fun r : ℚ => (r : ℝ)) q.num_div_den
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using h.symm
  rw [heq,inverseDyadic,← one_div]
  exact (one_div_le_one_div_of_le hd hD).trans (div_le_div_of_nonneg_right hN hd.le)

private lemma full_price_bound (G : Graph) :
    (G.price univ : ℝ) ≤ (2 : ℝ)^(2*precisionLength G) := by
  let L := precisionLength G
  have hm : G.m ≤ L := by
    have h := (listed_lp_dimensions_le_wire (precisionData G)).1
    rw [precision_dim] at h
    change G.m+2 ≤ L at h
    exact (Nat.le_add_right _ _).trans h
  have hp (e : E G) : (G.c e : ℝ) ≤ (2 : ℝ)^L := by
    let q := G.c e
    have hn : (0 : ℤ) ≤ q.num := Rat.num_nonneg.mpr (G.nonneg e)
    have hN : (q.num : ℝ) ≤ (2 : ℝ)^L := by
      have hh := (price_parts G e).2
      have hI : q.num ≤ (((2 : ℕ)^L : ℕ) : ℤ) := by
        rw [← Int.natAbs_of_nonneg hn]
        exact_mod_cast hh
      exact_mod_cast hI
    have hD : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    have heq : (q : ℝ) = (q.num : ℝ)/(q.den : ℝ) := by
      have h := congrArg (fun r : ℚ => (r : ℝ)) q.num_div_den
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using h.symm
    rw [heq]
    exact (div_le_self ((by exact_mod_cast hn)) hD).trans hN
  have hM : (G.m : ℝ) ≤ (2 : ℝ)^L := by
    have h := (Nat.lt_two_pow_self (n := G.m)).le.trans (Nat.pow_le_pow_right (by decide) hm)
    exact_mod_cast h
  rw [price,Rat.cast_sum]
  calc
    _ ≤ ∑ _ : E G,(2 : ℝ)^L := sum_le_sum (fun e _ => hp e)
    _ = (G.m : ℝ)*(2 : ℝ)^L := by simp
    _ ≤ _ := by
      rw [two_mul,pow_add]
      exact mul_le_mul_of_nonneg_right hM (by positivity)

end WeightedECSS.Rounding
