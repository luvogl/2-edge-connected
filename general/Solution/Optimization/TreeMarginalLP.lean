module

public import Solution.Optimization.TreeMarginalVertices
public import Solution.Optimization.LinearProgram
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A listed rational LP for node and edge marginals of a forest. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace WeightedECSS.TreeConstraints

variable {V E S : Type} [Fintype V] [Fintype E] [Fintype S]

abbrev Equation := V ⊕ ((E × S) ⊕ (E × S))

@[expose] def equationRhs (i : Equation (V := V) (E := E) (S := S)) : ℚ :=
  match i with | .inl _ => 1 | _ => 0

@[expose] def equationCoef (T : TreeConstraints V E S) :
    Equation (V := V) (E := E) (S := S) → Coord (V := V) (E := E) (S := S) → ℚ
  | .inl v, .inl (u,_) => if u = v then 1 else 0
  | .inl _, .inr _ => 0
  | .inr (.inl (e,s)), .inl (v,t) => if v = T.parent e ∧ t = s then -1 else 0
  | .inr (.inr (e,s)), .inl (v,t) => if v = T.child e ∧ t = s then -1 else 0
  | .inr (.inl (e,s)), .inr (f,t,_) => if f = e ∧ t = s then 1 else 0
  | .inr (.inr (e,s)), .inr (f,_,t) => if f = e ∧ t = s then 1 else 0

private lemma sum_indicator {A : Type} [Fintype A] (a : A) (f : A → ℚ)
    [d : ∀ x, Decidable (x = a)] : (∑ x, if x = a then f x else 0) = f a := by
  rw [sum_eq_single a (fun x _ h => ite_eq_right h) (by simp), ite_eq_left rfl]

private lemma sum_nested_indicator {A B : Type} [Fintype A] [Fintype B]
    (a : A) (p : B → Prop) (f : A → B → ℚ) [∀ x, Decidable (x = a)] [∀ y, Decidable (p y)] :
    (∑ x, ∑ y, if x = a then if p y then f x y else 0 else 0) = ∑ y, if p y then f a y else 0 := by
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_indicator a (fun x => if p y then f x y else 0)

lemma equationCoef_total (T : TreeConstraints V E S) (p : Coord (V := V) (E := E) (S := S) → ℚ) (v : V) :
    (∑ c, T.equationCoef (.inl v) c * p c) = ∑ s, node p v s := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,equationCoef,zero_mul,sum_const_zero,add_zero,
    ite_mul,one_mul,node]
  rw [sum_comm]
  simp only [sum_indicator]

lemma equationCoef_left (T : TreeConstraints V E S) (p : Coord (V := V) (E := E) (S := S) → ℚ) (e : E) (s : S) :
    (∑ c, T.equationCoef (.inr (.inl (e,s))) c * p c) =
      (∑ t, edge p e s t) - node p (T.parent e) s := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,equationCoef,ite_mul,one_mul,neg_one_mul,zero_mul,
    node,edge]
  simp only [ite_and,sub_eq_add_neg]
  rw [show (∑ x, ∑ y, if x = T.parent e then if y = s then -p (.inl (x,y)) else 0 else 0) =
      -p (.inl (T.parent e,s)) by rw [sum_nested_indicator,sum_indicator]]
  rw [show (∑ x, ∑ y, ∑ z, if x = e then if y = s then p (.inr (x,y,z)) else 0 else 0) =
      ∑ z, p (.inr (e,s,z)) by
    simp_rw [sum_comm (f := fun y z : S => if _ = e then if y = s then p (.inr (_,y,z)) else 0 else 0)]
    rw [sum_comm]
    exact sum_congr rfl (fun z _ => (sum_nested_indicator e (· = s) (fun x y => p (.inr (x,y,z)))).trans
      (sum_indicator s _))]
  exact add_comm _ _

lemma equationCoef_right (T : TreeConstraints V E S) (p : Coord (V := V) (E := E) (S := S) → ℚ) (e : E) (s : S) :
    (∑ c, T.equationCoef (.inr (.inr (e,s))) c * p c) =
      (∑ t, edge p e t s) - node p (T.child e) s := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,equationCoef,ite_mul,one_mul,neg_one_mul,zero_mul,
    node,edge]
  simp only [ite_and,sub_eq_add_neg]
  rw [show (∑ x, ∑ y, if x = T.child e then if y = s then -p (.inl (x,y)) else 0 else 0) =
      -p (.inl (T.child e,s)) by rw [sum_nested_indicator,sum_indicator]]
  rw [show (∑ x, ∑ y, ∑ z, if x = e then if z = s then p (.inr (x,y,z)) else 0 else 0) =
      ∑ y, p (.inr (e,y,s)) by
    rw [sum_comm]
    exact sum_congr rfl (fun y _ => (sum_nested_indicator e (· = s) (fun x z => p (.inr (x,y,z)))).trans
      (sum_indicator s _))]
  exact add_comm _ _

lemma equation_iff (T : TreeConstraints V E S) (p : Coord (V := V) (E := E) (S := S) → ℚ) :
    (∀ i, ∑ c, T.equationCoef i c * p c = equationRhs i) ↔
      (∀ v, ∑ s, node p v s = 1) ∧
        (∀ e s, ∑ t, edge p e s t = node p (T.parent e) s) ∧
        (∀ e t, ∑ s, edge p e s t = node p (T.child e) t) := by
  constructor
  · intro h
    exact ⟨fun v => (T.equationCoef_total p v).symm.trans (h (.inl v)),
      fun e s => sub_eq_zero.mp ((T.equationCoef_left p e s).symm.trans (h (.inr (.inl (e,s))))),
      fun e s => sub_eq_zero.mp ((T.equationCoef_right p e s).symm.trans (h (.inr (.inr (e,s)))))⟩
  · rintro ⟨hTot,hL,hR⟩ i
    rcases i with v | ⟨e,s⟩ | ⟨e,t⟩
    · rw [T.equationCoef_total,hTot]
      rfl
    · rw [T.equationCoef_left,hL,sub_self]
      rfl
    · rw [T.equationCoef_right,hR,sub_self]
      rfl

omit [Fintype V] [Fintype E] in
lemma scaled_entry_le {T : TreeConstraints V E S} {p : Coord (V := V) (E := E) (S := S) → ℚ}
    (h : T.scaled 1 p) (c : Coord (V := V) (E := E) (S := S)) : p c ≤ 1 := by
  have hn (v : V) (s : S) : node p v s ≤ 1 := by
    exact (single_le_sum (f := node p v) (fun k _ => h.nonneg _) (mem_univ s)).trans_eq (h.total v)
  rcases c with ⟨v,s⟩ | ⟨e,s,t⟩
  · exact hn v s
  · exact (single_le_sum (f := edge p e s) (fun k _ => h.nonneg _) (mem_univ t)).trans
      ((h.left e s).trans_le (hn (T.parent e) s))

@[expose] def coordRows (T : TreeConstraints V E S) {n : ℕ} (order : Fin n ≃ Coord (V := V) (E := E) (S := S))
    (c : Coord (V := V) (E := E) (S := S)) : List (ℚ × List ℚ) :=
  [(0,List.ofFn fun j => if order j = c then 1 else 0),
    (if T.enabled c then -1 else 0,List.ofFn fun j => if order j = c then -1 else 0)]

@[expose] def equationRows (T : TreeConstraints V E S) {n : ℕ} (order : Fin n ≃ Coord (V := V) (E := E) (S := S))
    (d : Equation (V := V) (E := E) (S := S)) : List (ℚ × List ℚ) :=
  [(equationRhs d,List.ofFn fun j => T.equationCoef d (order j)),
    (-equationRhs d,List.ofFn fun j => -T.equationCoef d (order j))]

@[expose] def marginalLP (T : TreeConstraints V E S) {n m : ℕ}
    (order : Fin n ≃ Coord (V := V) (E := E) (S := S)) (eqOrder : Fin m ≃ Equation (V := V) (E := E) (S := S))
    (cost : Coord (V := V) (E := E) (S := S) → ℚ) : RationalLP :=
  (List.ofFn (cost ∘ order),(List.ofFn order).flatMap (T.coordRows order) ++ (List.ofFn eqOrder).flatMap (T.equationRows order))

lemma dot_with_order {n : ℕ} (order : Fin n ≃ Coord (V := V) (E := E) (S := S))
    (a p : Coord (V := V) (E := E) (S := S) → ℚ) :
    lpDot (List.ofFn fun j => a (order j)) (List.ofFn (p ∘ order)) = ∑ c, a c*p c := by
  rw [lpDot_ofFn]
  exact Fintype.sum_equiv order _ _ (fun _ => rfl)

lemma marginalLP_feasible (T : TreeConstraints V E S) {n m : ℕ}
    (order : Fin n ≃ Coord (V := V) (E := E) (S := S)) (eqOrder : Fin m ≃ Equation (V := V) (E := E) (S := S))
    (cost p : Coord (V := V) (E := E) (S := S) → ℚ) :
    (T.marginalLP order eqOrder cost).feasible (List.ofFn (p ∘ order)) ↔ T.scaled 1 p := by
  have hIndex (c : Coord (V := V) (E := E) (S := S)) (sign : ℚ) :
      lpDot (List.ofFn fun i => if order i = c then sign else 0) (List.ofFn (p ∘ order)) = sign*p c := by
    rw [dot_with_order order (fun d => if d = c then sign else 0)]
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  have hReverse (d : Equation (V := V) (E := E) (S := S)) :
      lpDot (List.ofFn fun j => -T.equationCoef d (order j)) (List.ofFn (p ∘ order)) =
        -(∑ c, T.equationCoef d c * p c) := by
    rw [dot_with_order order (fun c => -T.equationCoef d c)]
    simp only [neg_mul,sum_neg_distrib]
  constructor
  · intro h
    have hCoord (c : Coord (V := V) (E := E) (S := S)) (row : ℚ × List ℚ) (hr : row ∈ T.coordRows order c) :
        row.1 ≤ lpDot row.2 (List.ofFn (p ∘ order)) :=
      h.2 row (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c,List.mem_ofFn.mpr (order.surjective c),hr⟩))
    have hEquation (d : Equation (V := V) (E := E) (S := S)) (row : ℚ × List ℚ)
        (hr : row ∈ T.equationRows order d) : row.1 ≤ lpDot row.2 (List.ofFn (p ∘ order)) :=
      h.2 row (List.mem_append_right _ (List.mem_flatMap.mpr ⟨d,List.mem_ofFn.mpr (eqOrder.surjective d),hr⟩))
    have hNonneg (c : Coord (V := V) (E := E) (S := S)) : 0 ≤ p c := by
      have hc := hCoord c (0,List.ofFn fun j => if order j = c then 1 else 0) (by simp [coordRows])
      simpa only [hIndex,one_mul] using hc
    have hDisabled (c : Coord (V := V) (E := E) (S := S)) (hNo : ¬ T.enabled c) : p c = 0 := by
      have hc := hCoord c (0,List.ofFn fun j => if order j = c then -1 else 0) (by simp [coordRows,hNo])
      apply le_antisymm ?_ (hNonneg c)
      simpa only [hIndex,neg_one_mul,neg_nonneg] using hc
    have hEq := (T.equation_iff p).mp (fun i => by
      apply le_antisymm
      · have hh := hEquation i (-equationRhs i,List.ofFn fun j => -T.equationCoef i (order j)) (by simp [equationRows])
        simpa only [hReverse,neg_le_neg_iff] using hh
      · have hh := hEquation i (equationRhs i,List.ofFn fun j => T.equationCoef i (order j)) (by simp [equationRows])
        simpa only [dot_with_order order (T.equationCoef i)] using hh)
    exact ⟨hNonneg,hDisabled,hEq.1,hEq.2.1,hEq.2.2⟩
  · intro h
    have hEq := (T.equation_iff p).mpr ⟨h.total,h.left,h.right⟩
    refine ⟨by simp [marginalLP],?_⟩
    intro row hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hr
      simp only [coordRows,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl
      · simpa only [hIndex,one_mul] using h.nonneg c
      · by_cases he : T.enabled c
        · simpa only [he,ite_true,hIndex,neg_one_mul,neg_le_neg_iff] using scaled_entry_le h c
        · simp only [ite_eq_right he,hIndex,h.disabled c he,mul_zero,le_rfl]
    · obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp hr
      simp only [equationRows,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | rfl
      · simp only [dot_with_order order (T.equationCoef d),hEq d,le_rfl]
      · simp only [hReverse,hEq d,le_rfl]

end WeightedECSS.TreeConstraints
