module

public import Solution.Optimization.ExactLP.Rounding.RootedCutFlows
public import Solution.Optimization.ExactLP.Slack.BoundedLPVertices
import all Solution.Optimization.ExactLP.Flow.Residual
import all Solution.Optimization.ExactLP.Rounding.RootedCutFlows
import all Solution.Optimization.ExactLP.Slack.BoundedLPVertices
import Solution.Optimization.ExactLP.Imports

/-! # A bounded rational LP for weighted rooted cuts -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open scoped Matrix

private abbrev RootedFlowVariable (n m : ℕ) := Fin (n + 1) × Fin m

private def rootedFlowVariableAt (n m : ℕ) : Fin ((n + 1) * m) ≃ RootedFlowVariable n m :=
  finProdFinEquiv.symm

private inductive RootedFlowRow (n m : ℕ)
  | nonneg (key : RootedFlowVariable n m)
  | arcUpper (a : Fin m)
  | flowUpper (t : Fin n) (a : Fin m)
  | balance (t v : Fin n) (negative : Bool)
  | value (t : Fin n)

private def rootedFlowRows (n m : ℕ) : List (RootedFlowRow n m) :=
  List.ofFn (fun i => .nonneg (rootedFlowVariableAt n m i)) ++
    List.ofFn (fun a => .arcUpper a) ++
    (List.finRange n).flatMap (fun t => List.ofFn (fun a => .flowUpper t a)) ++
    (List.finRange n).flatMap (fun t => (List.finRange n).flatMap (fun v => [.balance t v false, .balance t v true])) ++
    List.ofFn (fun t => .value t)

private theorem mem_rooted_flow_rows {n m : ℕ} (row : RootedFlowRow n m) :
    row ∈ rootedFlowRows n m := by
  cases row with
  | nonneg key =>
    simp only [rootedFlowRows, List.mem_append, List.mem_ofFn]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨(rootedFlowVariableAt n m).symm key, by simp⟩)))
  | arcUpper a => simp [rootedFlowRows]
  | flowUpper t a => simp [rootedFlowRows]
  | balance t v sign => cases sign <;> simp [rootedFlowRows]
  | value t => simp [rootedFlowRows]

private def rootedFlowUnit {n m : ℕ} (key col : RootedFlowVariable n m) : ℚ := if col = key then 1 else 0

private def rootedFlowDivergenceCoeff {n m : ℕ} (tail head : Fin m → Fin n)
    (t v : Fin n) (col : RootedFlowVariable n m) : ℚ :=
  if col.1 = t.succ then (if v = tail col.2 then 1 else 0) - (if v = head col.2 then 1 else 0) else 0

private def rootedFlowRowCoeff {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (row : RootedFlowRow n m) (col : RootedFlowVariable n m) : ℚ :=
  match row with
  | .nonneg key => rootedFlowUnit key col
  | .arcUpper a => -rootedFlowUnit (0, a) col
  | .flowUpper t a => rootedFlowUnit (0, a) col - rootedFlowUnit (t.succ, a) col
  | .balance t v negative =>
    if t = root ∨ v = root ∨ v = t then 0
    else if negative then -rootedFlowDivergenceCoeff tail head t v col else rootedFlowDivergenceCoeff tail head t v col
  | .value t =>
    if t = root then 0 else rootedFlowDivergenceCoeff tail head t root col

private def rootedFlowRowRhs {n m : ℕ} (root : Fin n) (demand : ℤ) (enabled : Fin m → Bool) :
    RootedFlowRow n m → ℚ
  | .nonneg _ => 0
  | .arcUpper a => if enabled a then -1 else 0
  | .flowUpper _ _ => 0
  | .balance _ _ _ => 0
  | .value t => if t = root then 0 else demand

private def rootedFlowAssignment {n m : ℕ} (p : Fin m → ℚ) (f : Fin n → Fin m → ℚ) :
    RootedFlowVariable n m → ℚ :=
  fun key => Fin.cases (motive := fun _ => Fin m → ℚ) p f key.1 key.2

private def rootedFlowVector {n m : ℕ} (x : RootedFlowVariable n m → ℚ) : List ℚ :=
  List.ofFn (x ∘ rootedFlowVariableAt n m)

private def rootedFlowLP {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n) (demand : ℤ)
    (enabled : Fin m → Bool) (price : Fin m → ℚ) : ListedRationalLP :=
  (rootedFlowVector (fun key : RootedFlowVariable n m => if key.1 = 0 then -price key.2 else 0),
    (rootedFlowRows n m).map (fun row =>
      (rootedFlowRowRhs root demand enabled row, rootedFlowVector (rootedFlowRowCoeff tail head root row))))

private theorem rooted_flow_dot {n m : ℕ} (a x : RootedFlowVariable n m → ℚ) :
    listedDot (rootedFlowVector a) (rootedFlowVector x) = ∑ key, a key * x key := by
  rw [rootedFlowVector, rootedFlowVector, listed_dot_of_fn]
  exact Fintype.sum_equiv (rootedFlowVariableAt n m) _ _ (fun _ => rfl)

private theorem rooted_flow_unit_dot {n m : ℕ} (x : RootedFlowVariable n m → ℚ)
    (key : RootedFlowVariable n m) :
    (∑ col, rootedFlowUnit key col * x col) = x key := by
  simp [rootedFlowUnit, ite_mul]

private theorem rooted_flow_group_dot {n m : ℕ} (x : RootedFlowVariable n m → ℚ)
    (t : Fin (n + 1)) (a : Fin m → ℚ) :
    (∑ col, (if col.1 = t then a col.2 else 0) * x col) = ∑ e, a e * x (t, e) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ s : Fin (n + 1), if s = t then ∑ e, a e * x (t, e) else 0 := by
      apply sum_congr rfl
      intro s _
      by_cases hs : s = t
      · subst s
        simp
      · simp [hs]
    _ = _ := by simp

private theorem rooted_flow_divergence_dot {n m : ℕ} (tail head : Fin m → Fin n) (t v : Fin n)
    (x : RootedFlowVariable n m → ℚ) :
    (∑ col, rootedFlowDivergenceCoeff tail head t v col * x col) =
      flowDivergence tail head (fun a => x (t.succ, a)) v := by
  simp only [rootedFlowDivergenceCoeff]
  rw [rooted_flow_group_dot x t.succ (fun a => (if v = tail a then 1 else 0) - (if v = head a then 1 else 0))]
  simp only [flowDivergence, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]

private theorem rooted_flow_lp_rectangular {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ) :
    ListedLPRectangular (rootedFlowLP tail head root demand enabled price) := by
  intro row hr
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
  simp only [rootedFlowLP, rootedFlowVector, List.length_ofFn]

private theorem rooted_flow_lp_feasible_iff {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ)
    (p : Fin m → ℚ) (f : Fin n → Fin m → ℚ) :
    ListedLPFeasible (rootedFlowLP tail head root demand enabled price) (rootedFlowVector (rootedFlowAssignment p f)) ↔
      RootedFlowFeasible tail head root demand enabled p f := by
  let x := rootedFlowAssignment p f
  have hAll : ListedLPFeasible (rootedFlowLP tail head root demand enabled price) (rootedFlowVector x) ↔
      ∀ row : RootedFlowRow n m, rootedFlowRowRhs root demand enabled row ≤
        ∑ key, rootedFlowRowCoeff tail head root row key * x key := by
    constructor
    · intro hf row
      have h := hf.2 _ (List.mem_map_of_mem (mem_rooted_flow_rows row))
      simpa only [rooted_flow_dot] using h
    · refine fun h => ⟨by simp [rootedFlowLP, rootedFlowVector], fun row hr => ?_⟩
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
      simpa only [rooted_flow_dot] using h r
  change ListedLPFeasible _ (rootedFlowVector x) ↔ _
  rw [hAll]
  have hNonneg (key : RootedFlowVariable n m) :
      (∑ col, rootedFlowRowCoeff tail head root (.nonneg key) col * x col) = x key :=
    rooted_flow_unit_dot x key
  have hArcUpper (a : Fin m) :
      (∑ col, rootedFlowRowCoeff tail head root (.arcUpper a) col * x col) = -p a := by
    simp only [rootedFlowRowCoeff, neg_mul, sum_neg_distrib, rooted_flow_unit_dot,
      x, rootedFlowAssignment, Fin.cases_zero]
  have hFlowUpper (t : Fin n) (a : Fin m) :
      (∑ col, rootedFlowRowCoeff tail head root (.flowUpper t a) col * x col) = p a - f t a := by
    simp only [rootedFlowRowCoeff, sub_mul, sum_sub_distrib, rooted_flow_unit_dot,
      x, rootedFlowAssignment, Fin.cases_zero, Fin.cases_succ]
  have hBalance (t v : Fin n) (b : Bool) (ht : t ≠ root) (hr : v ≠ root) (hv : v ≠ t) :
      (∑ col, rootedFlowRowCoeff tail head root (.balance t v b) col * x col) =
        if b then -flowDivergence tail head (f t) v else flowDivergence tail head (f t) v := by
    cases b <;> simp only [rootedFlowRowCoeff, ht, hr, hv, or_false, ite_false, ite_true, neg_mul, sum_neg_distrib,
      rooted_flow_divergence_dot, x, rootedFlowAssignment, Fin.cases_succ, Bool.false_eq_true]
  have hValue (t : Fin n) (ht : t ≠ root) :
      (∑ col, rootedFlowRowCoeff tail head root (.value t) col * x col) =
        flowDivergence tail head (f t) root := by
    simp only [rootedFlowRowCoeff, ht, ite_false, rooted_flow_divergence_dot, x, rootedFlowAssignment, Fin.cases_succ]
  constructor
  · intro h
    refine ⟨fun a => ⟨?_, ?_⟩, fun t a => ⟨?_, ?_⟩, ?_, ?_⟩
    · have ha := h (.nonneg (0, a))
      rw [rootedFlowRowRhs, hNonneg] at ha
      exact ha
    · have ha := h (.arcUpper a)
      rw [hArcUpper] at ha
      cases hb : enabled a <;> simp only [rootedFlowRowRhs, hb, Bool.false_eq_true, ite_false, ite_true] at ha ⊢ <;> linarith
    · have ha := h (.nonneg (t.succ, a))
      rw [rootedFlowRowRhs, hNonneg] at ha
      exact ha
    · have ha := h (.flowUpper t a)
      rwa [rootedFlowRowRhs, hFlowUpper, sub_nonneg] at ha
    · intro t v ht hr hv
      have hPos := h (.balance t v false)
      have hNeg := h (.balance t v true)
      rw [rootedFlowRowRhs, hBalance t v false ht hr hv] at hPos
      rw [rootedFlowRowRhs, hBalance t v true ht hr hv] at hNeg
      simp only [Bool.false_eq_true, ite_false] at hPos
      simp only [ite_true] at hNeg
      linarith
    · intro t ht
      simpa only [rootedFlowRowRhs, ht, ite_false, hValue t ht] using h (.value t)
  · rintro ⟨hArc, hFlow, hCons, hDemand⟩ row
    cases row with
    | nonneg key =>
      rw [hNonneg]
      obtain ⟨t, a⟩ := key
      refine Fin.cases ?_ (fun t => ?_) t
      · exact (hArc a).1
      · exact (hFlow t a).1
    | arcUpper a =>
      rw [hArcUpper]
      have ha := (hArc a).2
      cases hb : enabled a <;> simp only [rootedFlowRowRhs, hb, Bool.false_eq_true, ite_false, ite_true] at ha ⊢ <;> linarith
    | flowUpper t a =>
      rw [rootedFlowRowRhs, hFlowUpper, sub_nonneg]
      exact (hFlow t a).2
    | balance t v b =>
      by_cases h : t = root ∨ v = root ∨ v = t
      · simp [rootedFlowRowRhs, rootedFlowRowCoeff, h]
      · push Not at h
        rw [hBalance t v b h.1 h.2.1 h.2.2, hCons t v h.1 h.2.1 h.2.2]
        cases b <;> simp [rootedFlowRowRhs]
    | value t =>
      by_cases ht : t = root
      · simp [rootedFlowRowRhs, rootedFlowRowCoeff, ht]
      · simpa only [rootedFlowRowRhs, ht, ite_false, hValue t ht] using hDemand t ht

private theorem rooted_flow_lp_vectorize {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ)
    (values : List ℚ) (hv : ListedLPFeasible (rootedFlowLP tail head root demand enabled price) values) :
    ∃ p f, values = rootedFlowVector (rootedFlowAssignment p f) ∧
      RootedFlowFeasible tail head root demand enabled p f := by
  have hLen : values.length = (n + 1) * m := by
    simpa only [rootedFlowLP, rootedFlowVector, List.length_ofFn] using hv.1
  let x (key : RootedFlowVariable n m) := values[((rootedFlowVariableAt n m).symm key).val]'(hLen.symm ▸
    ((rootedFlowVariableAt n m).symm key).isLt)
  let p (a : Fin m) := x (0, a)
  let f (t : Fin n) (a : Fin m) := x (t.succ, a)
  have hAssignment : rootedFlowAssignment p f = x := by
    funext key
    obtain ⟨t, a⟩ := key
    refine Fin.cases ?_ (fun t => ?_) t <;> rfl
  have hVector : rootedFlowVector x = values := by
    apply List.ext_getElem
    · simpa only [rootedFlowVector, List.length_ofFn] using hLen.symm
    · intro i hi hj
      simp only [rootedFlowVector, List.getElem_ofFn, Function.comp_apply, x, Equiv.symm_apply_apply]
  have hValues : values = rootedFlowVector (rootedFlowAssignment p f) := by rw [hAssignment, hVector]
  exact ⟨p, f, hValues, (rooted_flow_lp_feasible_iff tail head root demand enabled price p f).mp (hValues ▸ hv)⟩

private theorem rooted_flow_lp_bounded {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price : Fin m → ℚ) :
    ListedLPBounded (rootedFlowLP tail head root demand enabled price) := by
  refine ⟨1, fun values hv q hq => ?_⟩
  obtain ⟨p, f, rfl, hFeasible⟩ := rooted_flow_lp_vectorize tail head root demand enabled price values hv
  have hp (a : Fin m) : p a ≤ 1 := (hFeasible.1 a).2.trans (by cases enabled a <;> norm_num)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  change |rootedFlowAssignment p f (rootedFlowVariableAt n m i)| ≤ 1
  obtain ⟨t, a⟩ := rootedFlowVariableAt n m i
  refine Fin.cases (motive := fun t => |rootedFlowAssignment p f (t, a)| ≤ 1) ?_ (fun t => ?_) t
  · simpa only [rootedFlowAssignment, Fin.cases_zero, abs_of_nonneg (hFeasible.1 a).1] using hp a
  · simpa only [rootedFlowAssignment, Fin.cases_succ, abs_of_nonneg (hFeasible.2.1 t a).1] using
      (hFeasible.2.1 t a).2.trans (hp a)

private theorem rooted_flow_lp_objective {n m : ℕ} (tail head : Fin m → Fin n) (root : Fin n)
    (demand : ℤ) (enabled : Fin m → Bool) (price p : Fin m → ℚ) (f : Fin n → Fin m → ℚ) :
    listedDot (rootedFlowLP tail head root demand enabled price).1 (rootedFlowVector (rootedFlowAssignment p f)) =
      -∑ a, price a * p a := by
  change listedDot (rootedFlowVector _) (rootedFlowVector (rootedFlowAssignment p f)) = _
  rw [rooted_flow_dot, rooted_flow_group_dot (rootedFlowAssignment p f) 0 (fun a => -price a)]
  simp only [rootedFlowAssignment, Fin.cases_zero, neg_mul, sum_neg_distrib]

private theorem rooted_flow_lp_assignment_at {n m : ℕ} (p : Fin m → ℚ) (f : Fin n → Fin m → ℚ)
    (i : Fin ((n + 1) * m)) :
    (rootedFlowVector (rootedFlowAssignment p f))[i.val]'(by simpa only [rootedFlowVector, List.length_ofFn] using i.isLt) =
      rootedFlowAssignment p f (rootedFlowVariableAt n m i) := by
  simp only [rootedFlowVector, List.getElem_ofFn, Function.comp_apply]

end BoundedWeights.ExactLP
