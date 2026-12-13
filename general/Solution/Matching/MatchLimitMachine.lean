module

public import Solution.Matching.MatchProbe
import Solution.Machines.Composition
import Solution.Machines.UnaryArithmetic
import Solution.Optimization.DyadicMachine
import Solution.Optimization.RationalDenominators
import Solution.Optimization.RationalFloor
import Solution.Machines.GraphRows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Recover the exact maximal increase by bisection and rounding on the common grid. -/

public section
noncomputable section
open WeightedECSS.Flow
set_option autoImplicit false

namespace WeightedECSS

private theorem floor_grid_upper (x : ℚ) (hx : 0 ≤ x ∧ x < 2) (Q n : ℕ) (hQ : Q ≤ 2^n)
    (hi : integralAtScale Q x) :
    (⌊(Q : ℚ)*(DyadicInterval.search x (n+2)).upper⌋ : ℚ) = (Q : ℚ)*x := by
  let upper := (DyadicInterval.search x (n+2)).upper
  obtain ⟨z,hz⟩ := hi
  obtain ⟨hlo,hup⟩ := DyadicInterval.search_upper x hx (n+2)
  have hc : (Q : ℚ) ≤ (2 : ℚ)^n := by exact_mod_cast hQ
  have hp : (0 : ℚ) < (2 : ℚ)^n := by positivity
  have hQu : (Q : ℚ)*upper ≤ (Q : ℚ)*x + (1:ℚ)/2 := by
    have hu := mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg Q : (0:ℚ) ≤ Q)
    rw [mul_add,pow_add] at hu
    norm_num at hu
    have he : (Q : ℚ)*(2/((2:ℚ)^n*4)) ≤ (1:ℚ)/2 := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hc])
    exact hu.trans (add_le_add_right he _)
  have hQl : (Q : ℚ)*x ≤ (Q : ℚ)*upper := mul_le_mul_of_nonneg_left hlo.le (Nat.cast_nonneg _)
  have he : ⌊(Q : ℚ)*upper⌋ = z := by
    apply Int.floor_eq_iff.mpr
    rw [hz]
    exact ⟨hQl,hQu.trans_lt (by ring_nf; norm_num)⟩
  rw [he,hz]

private def slotCount : WordQuery MatchSlot.word (fun a => List.replicate a.G.m true) :=
  MatchSlot.graph.mapOutput Machine.edgeCount fun a => by
    simpa only [List.append_nil] using Machine.runs_edgeCount a.G []

private abbrev DenominatorSlot := (a : MatchSlot) × E a.G

private def denominatorSlotWord (a : DenominatorSlot) : Word :=
  frameWord (List.replicate a.2.val true) (vectorWord a.1.x)

private def denominatorSlot : WordQuery denominatorSlotWord (fun a => ratWord (a.1.x a.2)) :=
  let raw := WordQuery.id denominatorSlotWord
  raw.left.ratAt raw.right

private def scaleQuery : WordQuery MatchSlot.word (fun a => ratWord (capacityScale a.x : ℚ)) :=
  let terms := (slotCount.pair MatchSlot.cap).indexedFramed
    (dataWord := fun a => vectorWord a.x) (entry := fun a e => ratWord (a.x e)) denominatorSlot
  terms.mapOutput Machine.denominatorProduct fun a => by
    have h := Machine.runs_denominatorProduct (List.ofFn a.x)
    simp only [List.map_ofFn,Function.comp_def,List.prod_ofFn,capacityScale] at h ⊢
    exact h

private def prepareProbe : WordQuery MatchSlot.word (fun a =>
    frameWord (List.replicate ((vectorWord a.x).length+2) true) a.word) :=
  let width : WordQuery MatchSlot.word (fun a => List.replicate ((vectorWord a.x).length+2) true) :=
    MatchSlot.cap.mapOutput (Machine.unaryLengthAffine 1 2) fun a =>
      by simpa only [Nat.mul_one] using Machine.runs_unaryLengthAffine 1 2 (vectorWord a.x)
  width.pair (WordQuery.id MatchSlot.word)

def Machine.exactMatchLimit : Machine :=
  let hi := prepareProbe.machine.compose ((Machine.dyadicSearch Machine.matchProbe).compose Machine.keepFrameContext)
  let Q := scaleQuery.machine
  let prod := (Q.pairOutput hi).compose Machine.multiplyRat
  let integer := prod.compose Machine.floorRat
  (integer.pairOutput Q).compose Machine.divideRat

theorem Machine.runs_exactMatchLimit (a : MatchSlot) (hn : 0 < a.G.n)
    (hEnds : ∀ e, (a.G.ends e).1 ≠ (a.G.ends e).2) (hp : a.G.matchCapped a.x a.p)
    (hx : a.x a.e ≤ 1) (hGrid : ∀ e, integralAtScale (capacityScale a.x) (a.p e)) :
    Machine.exactMatchLimit.runs a.word (ratWord (a.G.matchLimit a.x a.p a.e)) := by
  let Q := capacityScale a.x
  let t := a.G.matchLimit a.x a.p a.e
  let k := (vectorWord a.x).length
  let upper := (DyadicInterval.search t (k+2)).upper
  have h0 := a.G.matchLimit_nonneg hp a.e
  have h1 := a.G.matchLimit_unit hp a.e hx
  have hQ : 0 < Q := Finset.prod_pos fun i _ => (a.x i).pos
  have hGrid' := a.G.matchLimit_grid Q a.x a.p (capacity_integral_at_scale a.x) hGrid a.e
  have hBound : Q ≤ 2^k := capacityScale_le_vectorWord a.x
  have hFloor := floor_grid_upper t ⟨h0,h1.trans_lt (by norm_num)⟩ Q k hBound hGrid'
  have hHi := Machine.runs_dyadicSearch Machine.matchProbe a.word t (k+2)
    (fun q => Machine.runs_matchProbe ⟨a,q,hn,hEnds,hp⟩)
  have hRaw := Machine.runs_compose _ _ _ _ _ (prepareProbe.runs a)
    (Machine.runs_compose _ _ _ _ _ hHi (Machine.runs_keepFrameContext (ratWord upper) a.word))
  have hProd := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ a.word _ _ (scaleQuery.runs a) hRaw)
    (Machine.runs_multiplyRat (Q : ℚ) upper)
  have hInt := Machine.runs_compose _ _ _ _ _ hProd (Machine.runs_floorRat ((Q : ℚ)*upper))
  rw [hFloor] at hInt
  have hNe : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hOut := Machine.runs_divideRat (t*(Q : ℚ)) (Q : ℚ) hNe
  rw [mul_div_cancel_right₀ _ hNe,mul_comm t] at hOut
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ a.word _ _ hInt (scaleQuery.runs a)) hOut

end WeightedECSS
