module

public import Solution.Graph.RepriceEncoding
public import Solution.Surplus.JoinBudgetBounds
import Solution.Optimization.BoundedCeiling
import Solution.Machines.NaturalQueries
import Solution.Machines.UnaryArithmetic
import Solution.Surplus.JoinCandidate
import Solution.Surplus.TreeBackups
import Mathlib.Algebra.Order.Floor.Semiring

/-! Capping and rounding temporary prices loses at most a quarter unit of cost. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

structure JoinPriceInput where
  graph : JoinGraph
  B : Edges graph.G
  minimum : graph.G.minCost = 1

namespace JoinPriceInput

abbrev G (a : JoinPriceInput) := a.graph.G

@[expose] def word (a : JoinPriceInput) : Word := frameWord a.graph.word (setWord a.B)
@[expose] def temp (a : JoinPriceInput) (e : E a.G) : ℚ := if e ∈ a.B then 1 else a.G.c e
@[expose] def cap (a : JoinPriceInput) (e : E a.G) : ℚ := min (a.G.m+1 : ℕ) (a.temp e)
@[expose] def roundCost (a : JoinPriceInput) (e : E a.G) : ℕ := ⌈(joinScale a.G.m : ℚ)*a.cap e⌉₊

lemma temp_ge_one (a : JoinPriceInput) (e : E a.G) : 1 ≤ a.temp e := by
  have h : 1 ≤ a.G.c e := a.minimum ▸ minCost_le a.G e
  unfold temp
  split <;> first | rfl | exact h

lemma cap_ge_one (a : JoinPriceInput) (e : E a.G) : 1 ≤ a.cap e := by
  have h : (1 : ℚ) ≤ ((a.G.m+1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos a.G.m
  exact le_min h (a.temp_ge_one e)

lemma roundCost_pos (a : JoinPriceInput) (e : E a.G) : 0 < a.roundCost e := by
  apply Nat.ceil_pos.mpr
  have hs : (0 : ℚ) < joinScale a.G.m := by unfold joinScale; positivity
  exact mul_pos hs (zero_lt_one.trans_le (a.cap_ge_one e))

lemma roundCost_bounded (a : JoinPriceInput) (e : E a.G) : a.roundCost e ≤ joinCap a.G.m := by
  apply Nat.ceil_le.mpr
  rw [joinCap,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)

@[expose] def roundedGraph (a : JoinPriceInput) : Graph :=
  a.G.reprice (fun e => (a.roundCost e : ℚ)) (fun _ => Nat.cast_nonneg _)

lemma roundCost_tree (a : JoinPriceInput) {B T : Edges a.G} {backup : E a.G → E a.G}
    (hB : B = a.B) (h : a.G.backups B T backup) (e : E a.G) (he : e ∈ T) :
    a.roundCost e = joinScale a.G.m := by
  subst B
  have ht : a.temp e = 1 := temporary_cost_one a.G a.minimum (h.2.1 he)
  rw [roundCost,cap,ht,min_eq_right (by exact_mod_cast Nat.succ_pos a.G.m),mul_one,Nat.ceil_natCast]

theorem roundCost_join_bound (a : JoinPriceInput) {B T J : Edges a.G} {backup : E a.G → E a.G}
    (hB : B = a.B) (h : a.G.backups B T backup)
    (hj : a.roundedGraph.minJoin univ (a.G.odd T) a.roundCost J) (D : Edges a.G) (hD : a.G.odd D = a.G.odd T) :
    (a.G.temporary a.B J : ℝ) ≤ a.G.temporary a.B D + 1/4 := by
  have hCard (U : Edges a.G) : U.card ≤ a.G.m := by simpa only [Fintype.card_fin] using card_le_univ U
  have hcT : a.G.joinWeight a.roundCost T = T.card*joinScale a.G.m := by
    unfold joinWeight
    rw [sum_congr rfl (a.roundCost_tree hB h),sum_const,nsmul_eq_mul]
    rfl
  have hT := hj.2.2 T (subset_univ _) rfl
  have hEq (U : Edges a.G) : a.roundedGraph.joinWeight a.roundCost U = a.G.joinWeight a.roundCost U := rfl
  rw [hEq,hEq,hcT] at hT
  have hBound := hT.trans (Nat.mul_le_mul_right _ (hCard T))
  have hCap (e : E a.G) (he : e ∈ J) : a.temp e ≤ ((a.G.m+1 : ℕ) : ℚ) := by
    by_contra! hLarge
    have hC : a.roundCost e = joinCap a.G.m := by
      rw [roundCost,cap,min_eq_left hLarge.le,joinCap,← Nat.cast_mul,Nat.ceil_natCast]
    have hSmall : a.roundCost e ≤ a.G.joinWeight a.roundCost J :=
      single_le_sum (fun _ _ => Nat.zero_le _) he
    rw [hC,joinCap,mul_comm (joinScale a.G.m)] at hSmall
    have hs : 0 < joinScale a.G.m := by unfold joinScale; positivity
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hs)) (hSmall.trans hBound)
  let s : ℚ := joinScale a.G.m
  have hs : 0 < s := by unfold s joinScale; positivity
  have hL : s*a.G.temporary a.B J ≤ (a.G.joinWeight a.roundCost J : ℚ) := by
    rw [temporary,mul_sum,joinWeight,Nat.cast_sum]
    exact sum_le_sum fun e he => by
      change s * a.temp e ≤ (a.roundCost e : ℚ)
      have hEq : a.cap e = a.temp e := min_eq_right (hCap e he)
      rw [← hEq]
      exact Nat.le_ceil _
  have hR : (a.G.joinWeight a.roundCost D : ℚ) ≤ s*a.G.temporary a.B D + D.card := by
    have hSum : (∑ _ ∈ D, (1 : ℚ)) = D.card := by simp
    rw [joinWeight,Nat.cast_sum,temporary,mul_sum,← hSum,← sum_add_distrib]
    apply sum_le_sum
    intro e _
    have hu := Nat.ceil_lt_add_one (mul_nonneg hs.le (zero_le_one.trans (a.cap_ge_one e)))
    have he := mul_le_mul_of_nonneg_left (min_le_right ((a.G.m+1 : ℕ) : ℚ) (a.temp e)) hs.le
    exact hu.le.trans (add_le_add_left he _)
  have hMin := hj.2.2 D (subset_univ _) hD
  rw [hEq,hEq] at hMin
  have hM : (a.G.joinWeight a.roundCost J : ℚ) ≤ a.G.joinWeight a.roundCost D := by exact_mod_cast hMin
  have hSmall : (D.card : ℚ) ≤ s*(1/4) := by
    have hh : (D.card : ℚ) ≤ a.G.m := by exact_mod_cast hCard D
    simp only [s,joinScale,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    linarith only [hh]
  have hp : a.G.temporary a.B J ≤ a.G.temporary a.B D + 1/4 := by
    apply le_of_mul_le_mul_left _ hs
    rw [mul_add]
    exact hL.trans (hM.trans (hR.trans (add_le_add_right hSmall _)))
  have hp' := Rat.cast_le (K := ℝ) |>.mpr hp
  push_cast at hp'
  exact hp'

private def edgeWidth : WordQuery word (fun a => List.replicate a.G.m true) :=
  (WordQuery.id word).left.pipe (JoinGraph.edgeWidth.reindex JoinPriceInput.graph)

private def plusWidth : WordQuery word (fun a => List.replicate (a.G.m+1) true) :=
  edgeWidth.unaryAdd (n := fun _ => 1) (WordQuery.const word [true])

private def scaleWidth : WordQuery word (fun a => List.replicate (joinScale a.G.m) true) :=
  plusWidth.mapOutput (Machine.unaryLengthAffine 4 0) fun a => by
    simpa only [joinScale,List.length_replicate,Nat.add_zero,Nat.mul_comm] using
      Machine.runs_unaryLengthAffine 4 0 (List.replicate (a.G.m+1) true)

private def roundedData (a : JoinPriceInput) : Word := frameWord (List.replicate (joinCap a.G.m+1) true)
  (frameWord (ratWord (joinScale a.G.m : ℚ)) (frameWord (ratWord ((a.G.m+1 : ℕ) : ℚ))
    (frameWord (setWord a.B) (vectorWord a.G.c))))

private def roundedJob (y : (a : JoinPriceInput) × E a.G) : Word :=
  frameWord (List.replicate y.2.val true) (roundedData y.1)

set_option maxHeartbeats 1200000 in
private def cappedPrice : WordQuery roundedJob (fun y => ratWord (y.1.cap y.2)) :=
  let f := WordQuery.id roundedJob
  let data := f.right.right.right.right
  let q : WordQuery roundedJob (fun y => ratWord (y.1.G.c y.2)) := f.left.ratAt data.right
  let one := WordQuery.const roundedJob (ratWord 1)
  let t : WordQuery roundedJob (fun y => ratWord (y.1.temp y.2)) :=
    ((f.left.maskBit data.left).choose one q).castOutput fun y => by by_cases h : y.2 ∈ y.1.B <;> simp [temp,h]
  let u : WordQuery roundedJob (fun y => ratWord ((y.1.G.m+1 : ℕ) : ℚ)) := f.right.right.right.left
  let lt : WordQuery roundedJob (fun y => [decide (y.1.temp y.2 < ((y.1.G.m+1 : ℕ) : ℚ))]) := t.lessRat u
  let small := lt.choose t u
  small.castOutput fun y => by
      by_cases h : y.1.temp y.2 < ((y.1.G.m+1 : ℕ) : ℚ)
      · simp only [h,decide_true,ite_true,cap,min_eq_right h.le]
      · simp only [h,decide_false,Bool.false_eq_true,ite_false,cap,min_eq_left (le_of_not_gt h)]

private def scalePrice : WordQuery roundedJob (fun y => ratWord (joinScale y.1.G.m : ℚ)) :=
  (WordQuery.id roundedJob).right.right.left

private def roundedEntry : WordQuery roundedJob (fun y => ratWord (y.1.roundCost y.2 : ℚ)) :=
  let f := WordQuery.id roundedJob
  let value := scalePrice.mulRat cappedPrice
  let ceil : WordQuery roundedJob (fun y => natWord (y.1.roundCost y.2)) :=
    (f.right.left.pair value).mapOutput Machine.boundedCeilRat fun y => by
      have hb : ⌈(joinScale y.1.G.m : ℚ)*y.1.cap y.2⌉₊ ≤ joinCap y.1.G.m := y.1.roundCost_bounded y.2
      exact Machine.runs_boundedCeilRat ((joinScale y.1.G.m : ℚ)*y.1.cap y.2) (joinCap y.1.G.m) (Nat.ceil_le.mp hb)
  WordQuery.ratNaturals (n := fun y : (a : JoinPriceInput) × E a.G => y.1.roundCost y.2) ceil

def roundedGraphQuery : WordQuery word (fun a => graphWord a.roundedGraph) :=
  let f := WordQuery.id word
  let prices := f.left.mapOutput Machine.graphPriceVector fun a => by
    simpa only [JoinGraph.word,List.append_nil] using Machine.runs_graphPriceVector a.G []
  let cap := (scaleWidth.pair plusWidth).mapOutput Machine.repeatWord fun a =>
    Machine.runs_multiplyUnary (joinScale a.G.m) (a.G.m+1)
  let data := (cap.unaryAdd (n := fun _ => 1) (WordQuery.const word [true])).pair
    (scaleWidth.natValue.ratNaturals.pair (plusWidth.natValue.ratNaturals.pair (f.right.pair prices)))
  let newPrices := (WordQuery.indexed (n := fun a : JoinPriceInput => a.G.m) (dataWord := roundedData)
    (entry := fun a e => ratWord (a.roundCost e : ℚ)) (edgeWidth.pair data) roundedEntry).castOutput
      (right := fun a => vectorWord (fun e => (a.roundCost e : ℚ))) fun _ => by
        simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]
  (f.left.pair newPrices).mapOutput Machine.repriceGraph fun a => by
    change Machine.repriceGraph.runs (frameWord (graphWord a.G) (vectorWord (fun e => (a.roundCost e : ℚ))))
      (graphWord (a.G.reprice (fun e => (a.roundCost e : ℚ)) (fun _ => Nat.cast_nonneg _)))
    exact Machine.runs_repriceGraph a.G _ (fun _ => Nat.cast_nonneg _)

end JoinPriceInput
end BoundedWeights
