module

public import Model
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Locally consistent distributions on a rooted forest contain a compatible assignment. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace WeightedECSS

structure TreeConstraints (V E S : Type) where
  parent : E → V
  child : E → V
  rank : V → ℕ
  child_injective : Function.Injective child
  rank_increases : ∀ e, rank (parent e) < rank (child e)
  allowed : V → S → Prop
  compatible : E → S → S → Prop

namespace TreeConstraints

variable {V E S : Type} [Fintype V] [Fintype E] [Fintype S]

abbrev Coord := (V × S) ⊕ (E × S × S)

@[expose] def assignment (T : TreeConstraints V E S) (a : V → S) : Prop :=
  (∀ v, T.allowed v (a v)) ∧ ∀ e, T.compatible e (a (T.parent e)) (a (T.child e))

@[expose] def node (p : Coord (V := V) (E := E) (S := S) → ℚ) (v : V) (s : S) : ℚ := p (.inl (v,s))
@[expose] def edge (p : Coord (V := V) (E := E) (S := S) → ℚ) (e : E) (s t : S) : ℚ := p (.inr (e,s,t))

@[expose] def enabled (T : TreeConstraints V E S) : Coord (V := V) (E := E) (S := S) → Prop
  | .inl (v,s) => T.allowed v s
  | .inr (e,s,t) => T.compatible e s t

structure scaled (T : TreeConstraints V E S) (mass : ℚ) (p : Coord (V := V) (E := E) (S := S) → ℚ) : Prop where
  nonneg : ∀ c, 0 ≤ p c
  disabled : ∀ c, ¬ T.enabled c → p c = 0
  total : ∀ v, ∑ s, node p v s = mass
  left : ∀ e s, ∑ t, edge p e s t = node p (T.parent e) s
  right : ∀ e t, ∑ s, edge p e s t = node p (T.child e) t

omit [Fintype V] [Fintype E] in
lemma any_node_pos {T : TreeConstraints V E S} {w : ℚ} {p : Coord (V := V) (E := E) (S := S) → ℚ}
    (hw : 0 < w) (hp : T.scaled w p) (v : V) : ∃ s, 0 < node p v s := by
  by_contra! hn
  have h := sum_nonpos (s := univ) (fun (s : S) _ => hn s)
  rw [hp.total v] at h
  exact hw.not_ge h

omit [Fintype V] [Fintype E] in
lemma edge_target_pos {T : TreeConstraints V E S} {w : ℚ} {p : Coord (V := V) (E := E) (S := S) → ℚ}
    (hp : T.scaled w p) {e : E} {s t : S} (h : 0 < edge p e s t) :
    0 < node p (T.child e) t := by
  have hle : edge p e s t ≤ ∑ k, edge p e k t :=
    single_le_sum (f := fun k => edge p e k t) (fun k _ => hp.nonneg _) (mem_univ s)
  exact h.trans_le (hle.trans_eq (hp.right e t))

omit [Fintype V] [Fintype E] in
lemma any_edge_extension {T : TreeConstraints V E S} {w : ℚ} {p : Coord (V := V) (E := E) (S := S) → ℚ}
    (hp : T.scaled w p) (e : E) (s : S) (h : 0 < node p (T.parent e) s) :
    ∃ t, 0 < edge p e s t := by
  by_contra! hn
  have hle := sum_nonpos (s := univ) (fun (t : S) _ => hn t)
  rw [hp.left e s] at hle
  exact h.not_ge hle

omit [Fintype V] [Fintype E] in
private def pickNodeStep (T : TreeConstraints V E S) {w : ℚ} {p : Coord (V := V) (E := E) (S := S) → ℚ}
    (hw : 0 < w) (hp : T.scaled w p) (v : V)
    (earlier : ∀ u, T.rank u < T.rank v → {s // 0 < node p u s}) : {s // 0 < node p v s} :=
  if h : ∃ e, T.child e = v then
    let e := h.choose
    let he := h.choose_spec
    let a := earlier (T.parent e) (he ▸ T.rank_increases e)
    let ht := any_edge_extension hp e a.val a.property
    ⟨ht.choose, he ▸ edge_target_pos hp ht.choose_spec⟩
  else
    let hAny := any_node_pos hw hp v
    ⟨hAny.choose,hAny.choose_spec⟩

omit [Fintype V] in
/-- Choose a compatible assignment with positive weight at each used node and edge coordinate. -/
theorem positive_assignment (T : TreeConstraints V E S) {w : ℚ} {p : Coord (V := V) (E := E) (S := S) → ℚ}
    (hw : 0 < w) (hp : T.scaled w p) :
    ∃ a : V → S, T.assignment a ∧ (∀ v, 0 < node p v (a v)) ∧
      ∀ e, 0 < edge p e (a (T.parent e)) (a (T.child e)) := by
  let pick := (measure T.rank).wf.fix (pickNodeStep T hw hp)
  let a := fun v => (pick v).val
  have hNodes (v : V) : 0 < node p v (a v) := (pick v).property
  have hEdges (e : E) : 0 < edge p e (a (T.parent e)) (a (T.child e)) := by
    let v := T.child e
    have h : ∃ f, T.child f = v := ⟨e,rfl⟩
    have he : h.choose = e := T.child_injective h.choose_spec
    have hPick : pick v = pickNodeStep T hw hp v (fun u _ => pick u) := by
      unfold pick
      exact WellFounded.fix_eq ..
    let ht := any_edge_extension hp e (a (T.parent e)) (hNodes _)
    have hValue : a v = ht.choose := by
      change (pick v).val = _
      rw [hPick]
      simp only [pickNodeStep,dite_eq_left h]
      congr 1
      funext t
      exact congrArg (fun f => 0 < edge p f (a (T.parent f)) t) he
    change 0 < edge p e (a (T.parent e)) (a v)
    rw [hValue]
    exact ht.choose_spec
  refine ⟨a,⟨?_,?_⟩,hNodes,hEdges⟩
  · intro v
    by_contra hn
    exact (hNodes v).ne' (hp.disabled (.inl (v,a v)) hn)
  · intro e
    by_contra hn
    exact (hEdges e).ne' (hp.disabled (.inr (e,a (T.parent e),a (T.child e))) hn)

@[expose] def atom (T : TreeConstraints V E S) (a : V → S) : Coord (V := V) (E := E) (S := S) → ℚ
  | .inl (v,s) => if s = a v then 1 else 0
  | .inr (e,s,t) => if s = a (T.parent e) ∧ t = a (T.child e) then 1 else 0

omit [Fintype V] [Fintype E] in
lemma atom_scaled (T : TreeConstraints V E S) (a : V → S) (ha : T.assignment a) : T.scaled 1 (T.atom a) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro (⟨v,s⟩ | ⟨e,s,t⟩) <;> simp [atom,apply_ite]
  · rintro (⟨v,s⟩ | ⟨e,s,t⟩) h
    · have hs : s ≠ a v := fun he => h (he.symm ▸ ha.1 v)
      simp [atom,hs]
    · have hs : ¬ (s = a (T.parent e) ∧ t = a (T.child e)) := by
        rintro ⟨rfl,rfl⟩
        exact h (ha.2 e)
      simp [atom,hs]
  · intro v
    simp only [atom,node,sum_ite_eq',mem_univ,ite_true]
  · intro e s
    by_cases h : s = a (T.parent e) <;> simp [atom,node,edge,h]
  · intro e t
    by_cases h : t = a (T.child e) <;> simp [atom,node,edge,h]

end TreeConstraints
end WeightedECSS
