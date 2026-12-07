module

public import Model

/-! Counting events under uniform sampling through a surjective additive map. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

private def additiveFiberEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) {u v : B} (a : A) (ha : f a = v-u) :
    {x // f x = u} ≃ {x // f x = v} where
  toFun x := ⟨x.val + a,by rw [map_add,x.property,ha]; abel⟩
  invFun x := ⟨x.val - a,by rw [map_sub,x.property,ha]; abel⟩
  left_inv x := Subtype.ext (add_sub_cancel_right _ _)
  right_inv x := Subtype.ext (sub_add_cancel _ _)

theorem card_uniform_fiber_preimage {A B : Type} [Fintype A] [Fintype B] [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) (p : B → Prop) [DecidablePred p] :
    ((univ : Finset A).filter (fun a => p (f a))).card * Fintype.card B =
      ((univ : Finset B).filter p).card * Fintype.card A := by
  classical
  let fiber (b : B) := (univ : Finset A).filter (fun a => f a = b)
  have hconst (u v : B) : (fiber u).card = (fiber v).card := by
    obtain ⟨a,ha⟩ := hf (v-u)
    simpa only [Fintype.card_subtype] using Fintype.card_congr (additiveFiberEquiv f a ha)
  let d := (fiber 0).card
  have hsum (s : Finset B) : ((univ : Finset A).filter (fun a => f a ∈ s)).card = s.card*d := by
    rw [← sum_card_fiberwise_eq_card_filter]
    change (∑ b ∈ s, (fiber b).card) = _
    simp [hconst _ 0, d]
  have hAll : Fintype.card A = Fintype.card B * d := by simpa using hsum univ
  have hEvent := hsum ((univ : Finset B).filter p)
  simp only [mem_filter,mem_univ,true_and] at hEvent
  rw [hEvent,hAll]
  ac_rfl

end BoundedWeights
