module

public import Solution.Optimization.ExactLP.Rounding.RootedCutLP
public import Solution.Optimization.ExactLP.Slack.BinaryLPAssignment
import all Solution.Optimization.ExactLP.Flow.DirectedCuts
import all Solution.Optimization.ExactLP.Rounding.RootedCutFlows
import all Solution.Optimization.ExactLP.Rounding.RootedCutLP
import all Solution.Optimization.ExactLP.Slack.BinaryLPAssignment
import Solution.Optimization.ExactLP.Imports

/-! # Integral optimum of the rooted cut flow LP

The exact LP solver fixes capacity coordinates before the auxiliary flows.
If the capacity point were fractional, a tight-cut direction would give two
nearby feasible points. Optimality fixes their costs, and one of them improves
the first capacity changed by the direction.
-/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private theorem rooted_cut_step_along_direction {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (p d : Fin m → ℚ)
    (hp : RootedCutFeasible tail head root demand enabled p)
    (hdBox : ∀ a, p a = 0 ∨ p a = 1 → d a = 0) (hd : ∃ a, d a ≠ 0)
    (hdCut : ∀ U : Finset (Fin n), U.Nonempty → root ∉ U → directedCutValue tail head p U = demand →
      directedCutValue tail head d U = 0) (s : ℚ) (hs : s ≠ 0) :
    ∃ t : ℚ, 0 < t ∧ RootedCutFeasible tail head root demand enabled (fun a => p a + (t * s) * d a) := by
  classical
  let I := (Fin m ⊕ Fin m) ⊕ {U : Finset (Fin n) // U.Nonempty ∧ root ∉ U}
  let cap (a : Fin m) : ℚ := if enabled a then 1 else 0
  let slack (x : Fin m → ℚ) : I → ℚ
    | .inl (.inl a) => x a
    | .inl (.inr a) => cap a - x a
    | .inr U => directedCutValue tail head x U.val - demand
  let direction : I → ℚ
    | .inl (.inl a) => s * d a
    | .inl (.inr a) => -(s * d a)
    | .inr U => s * directedCutValue tail head d U.val
  have hSlack (i : I) : 0 ≤ slack p i := by
    rcases i with (a | a) | ⟨U, hU, hRoot⟩
    · exact (hp.1 a).1
    · exact sub_nonneg.mpr (hp.1 a).2
    · exact sub_nonneg.mpr (hp.2 U hU hRoot)
  have hTight (i : I) (hi : slack p i = 0) : direction i = 0 := by
    rcases i with (a | a) | ⟨U, hU, hRoot⟩
    · change s * d a = 0
      rw [hdBox a (Or.inl hi), mul_zero]
    · have he : p a = cap a := (sub_eq_zero.mp hi).symm
      have hBinary : p a = 0 ∨ p a = 1 := by
        cases hb : enabled a with
        | false => exact Or.inl (by simpa [cap, hb] using he)
        | true => exact Or.inr (by simpa [cap, hb] using he)
      change -(s * d a) = 0
      rw [hdBox a hBinary, mul_zero, neg_zero]
    · change s * directedCutValue tail head d U = 0
      rw [hdCut U hU hRoot (sub_eq_zero.mp hi), mul_zero]
  obtain ⟨a, ha⟩ := hd
  have hNeg : ∃ i : I, direction i < 0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero hs ha) with h | h
    · exact ⟨.inl (.inl a), h⟩
    · exact ⟨.inl (.inr a), neg_neg_of_pos h⟩
  obtain ⟨t, ht, hStep, _⟩ := finite_slack_step (slack p) direction hSlack hTight hNeg
  let q (a : Fin m) := p a + (t * s) * d a
  have hLinear (i : I) : slack q i = slack p i + t * direction i := by
    rcases i with (a | a) | ⟨U, _, _⟩
    · change p a + (t * s) * d a = p a + t * (s * d a)
      ring
    · change cap a - (p a + (t * s) * d a) = cap a - p a + t * -(s * d a)
      ring
    · change directedCutValue tail head q U - demand =
        directedCutValue tail head p U - demand + t * (s * directedCutValue tail head d U)
      simp only [q, directedCutValue_add_scaled]
      ring
  have hq (i : I) : 0 ≤ slack q i := (hLinear i).symm ▸ hStep i
  exact ⟨t, ht, fun a => ⟨hq (.inl (.inl a)), sub_nonneg.mp (hq (.inl (.inr a)))⟩,
    fun U hU hRoot => sub_nonneg.mp (hq (.inr ⟨U, hU, hRoot⟩))⟩

private theorem rooted_cut_lex_minimum_integral {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price p : Fin m → ℚ)
    (hp : RootedCutFeasible tail head root demand enabled p)
    (hMin : ∀ q, RootedCutFeasible tail head root demand enabled q → (∑ a, price a * p a) ≤ ∑ a, price a * q a)
    (hLex : ∀ q, RootedCutFeasible tail head root demand enabled q →
      (∑ a, price a * p a) = (∑ a, price a * q a) →
      ∀ a : Fin m, (∀ b : Fin m, b.val < a.val → q b = p b) → q a ≤ p a) :
    ∀ a, p a = 0 ∨ p a = 1 := by
  classical
  by_contra! hNot
  obtain ⟨a, hZero, hOne⟩ := hNot
  have hBox (a : Fin m) : 0 ≤ p a ∧ p a ≤ 1 :=
    ⟨(hp.1 a).1, (hp.1 a).2.trans (by cases enabled a <;> norm_num)⟩
  have hFrac : ∃ a, 0 < p a ∧ p a < 1 :=
    ⟨a, lt_of_le_of_ne (hBox a).1 hZero.symm, lt_of_le_of_ne (hBox a).2 hOne⟩
  obtain ⟨d, hdBox, hd, hdCut⟩ := fractional_rooted_cut_direction tail head root demand p hBox hp.2 hFrac
  let support := univ.filter (fun a => d a ≠ 0)
  have hSupport : support.Nonempty := by
    obtain ⟨a, ha⟩ := hd
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  obtain ⟨first, hFirst, hEarly⟩ := exists_min_image support Fin.val hSupport
  have hNonzero : d first ≠ 0 := (mem_filter.mp hFirst).2
  let s : ℚ := if 0 < d first then 1 else -1
  have hPos : 0 < s * d first := by
    by_cases h : 0 < d first
    · simp [s, h]
    · simpa [s, h] using lt_of_le_of_ne (le_of_not_gt h) hNonzero
  have hs : s ≠ 0 := fun he => hPos.ne' (by rw [he, zero_mul])
  obtain ⟨t, ht, hStep⟩ := rooted_cut_step_along_direction tail head root demand enabled p d hp hdBox hd hdCut s hs
  obtain ⟨u, hu, hBack⟩ := rooted_cut_step_along_direction tail head root demand enabled p d hp hdBox hd hdCut (-s) (neg_ne_zero.mpr hs)
  let cost (q : Fin m → ℚ) := ∑ a, price a * q a
  have hLinear (v : ℚ) : cost (fun a => p a + v * d a) = cost p + v * cost d := by
    simp only [cost, mul_add, sum_add_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro a _
    ring
  have hForward := hMin _ hStep
  have hBackward := hMin _ hBack
  change cost p ≤ cost (fun a => p a + (t * s) * d a) at hForward
  change cost p ≤ cost (fun a => p a + (u * -s) * d a) at hBackward
  rw [hLinear, mul_assoc] at hForward hBackward
  have hCost : s * cost d = 0 := by
    have hf : 0 ≤ t * (s * cost d) := by linarith only [hForward]
    rw [neg_mul] at hBackward
    have hb : 0 ≤ u * -(s * cost d) := by linarith only [hBackward]
    have h₁ := nonneg_of_mul_nonneg_right hf ht
    have h₂ := nonneg_of_mul_nonneg_right hb hu
    linarith
  have hEq : cost p = cost (fun a => p a + (t * s) * d a) := by
    rw [hLinear, mul_assoc, hCost, mul_zero, add_zero]
  have hBefore (b : Fin m) (hb : b.val < first.val) : p b + (t * s) * d b = p b := by
    have hd0 : d b = 0 := by
      by_contra h
      exact (Nat.not_le_of_gt hb) (hEarly b (mem_filter.mpr ⟨mem_univ _, h⟩))
    rw [hd0, mul_zero, add_zero]
  have hBound := hLex _ hStep hEq first hBefore
  have hImproves := mul_pos ht hPos
  change p first + (t * s) * d first ≤ p first at hBound
  rw [mul_assoc] at hBound
  linarith

private theorem rooted_flow_capacity_rank {n m : ℕ} (a : Fin m) :
    ((rootedFlowVariableAt n m).symm (0, a)).val = a.val := by
  change a.val + m * (0 : Fin (n + 1)).val = a.val
  simp

private theorem rooted_flow_capacity_at {n m : ℕ} (p : Fin m → ℚ) (f : Fin n → Fin m → ℚ) (a : Fin m) :
    assignmentAt (rootedFlowVector (rootedFlowAssignment p f)) a.val = p a := by
  let i := (rootedFlowVariableAt n m).symm (0, a)
  have hRank : i.val = a.val := rooted_flow_capacity_rank (n := n) a
  have hi : i.val < (rootedFlowVector (rootedFlowAssignment p f)).length := by
    simpa only [rootedFlowVector, List.length_ofFn] using i.isLt
  rw [← hRank, assignment_at_getElem _ _ hi, rooted_flow_lp_assignment_at p f i]
  have hKey : rootedFlowVariableAt n m i = (0, a) := (rootedFlowVariableAt n m).apply_symm_apply _
  rw [hKey]
  rfl

/-- On the encoded flow LP, the bounded optimizer computes a minimum-cost
rooted cut point whose arc coordinates are all zero or one. -/
private theorem rooted_flow_optimizer_computes {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ)
    (hf : ∃ p, RootedCutFeasible tail head root demand enabled p) :
    let lp := rootedFlowLP tail head root demand enabled price
    ∃ (p : Fin m → ℚ) (f : Fin n → Fin m → ℚ), RootedCutFeasible tail head root demand enabled p ∧
      (∀ a, p a = 0 ∨ p a = 1) ∧
      (∀ q, RootedCutFeasible tail head root demand enabled q → (∑ a, price a * p a) ≤ ∑ a, price a * q a) ∧
      binaryBoundedLPOptimizer.computes (listedLPWord lp) ((rootedFlowVector (rootedFlowAssignment p f)).flatMap ratWord) := by
  let lp := rootedFlowLP tail head root demand enabled price
  have hLift (p : Fin m → ℚ) (hp : RootedCutFeasible tail head root demand enabled p) :
      ∃ f : Fin n → Fin m → ℚ, ListedLPFeasible lp (rootedFlowVector (rootedFlowAssignment p f)) := by
    obtain ⟨f, hf⟩ := (rooted_flow_feasible_projection tail head root demand enabled p).mp hp
    exact ⟨f, (rooted_flow_lp_feasible_iff tail head root demand enabled price p f).mpr hf⟩
  obtain ⟨start, hStart⟩ := hf
  obtain ⟨g, hg⟩ := hLift start hStart
  obtain ⟨values, hOpt, hLex, hRun⟩ := binary_bounded_lp_optimizer_lex_computes lp
    (rooted_flow_lp_rectangular tail head root demand enabled price)
    (rooted_flow_lp_bounded tail head root demand enabled price) ⟨_, hg⟩
  obtain ⟨p, f, rfl, hFlow⟩ := rooted_flow_lp_vectorize tail head root demand enabled price values hOpt.1
  have hp := (rooted_flow_feasible_projection tail head root demand enabled p).mpr ⟨f, hFlow⟩
  have hCost (q : Fin m → ℚ) (hq : RootedCutFeasible tail head root demand enabled q) :
      (∑ a, price a * p a) ≤ ∑ a, price a * q a := by
    obtain ⟨g, hg⟩ := hLift q hq
    have h := hOpt.2 _ hg
    change listedDot (rootedFlowLP tail head root demand enabled price).1 _ ≤
      listedDot (rootedFlowLP tail head root demand enabled price).1 _ at h
    simpa only [rooted_flow_lp_objective, neg_le_neg_iff] using h
  refine ⟨p, f, hp, rooted_cut_lex_minimum_integral tail head root demand enabled price p hp hCost ?_, hCost, hRun⟩
  intro q hq hSame a hEarlier
  obtain ⟨g, hg⟩ := hLift q hq
  have hSameDot : listedDot lp.1 (rootedFlowVector (rootedFlowAssignment p f)) =
      listedDot lp.1 (rootedFlowVector (rootedFlowAssignment q g)) := by
    simp only [lp, rooted_flow_lp_objective, hSame]
  have hOther : ListedLPOptimal lp (rootedFlowVector (rootedFlowAssignment q g)) :=
    ⟨hg, fun v hv => (hOpt.2 v hv).trans_eq hSameDot⟩
  let i := (rootedFlowVariableAt n m).symm (0, a)
  have hi : i.val < lp.1.length := by
    simpa only [lp, rootedFlowLP, rootedFlowVector, List.length_ofFn] using i.isLt
  have hRank : i.val = a.val := rooted_flow_capacity_rank (n := n) a
  have hAgree (j : ℕ) (hj : j < i.val) :
      assignmentAt (rootedFlowVector (rootedFlowAssignment q g)) j =
        assignmentAt (rootedFlowVector (rootedFlowAssignment p f)) j := by
    let b : Fin m := ⟨j, hj.trans (hRank ▸ a.isLt)⟩
    calc
      _ = q b := rooted_flow_capacity_at q g b
      _ = p b := hEarlier b (hRank ▸ hj)
      _ = _ := (rooted_flow_capacity_at p f b).symm
  have hBound := hLex _ hOther ⟨i.val, hi⟩ hAgree
  change assignmentAt _ i.val ≤ assignmentAt _ i.val at hBound
  rw [hRank, rooted_flow_capacity_at q g a, rooted_flow_capacity_at p f a] at hBound
  exact hBound

end BoundedWeights.ExactLP
