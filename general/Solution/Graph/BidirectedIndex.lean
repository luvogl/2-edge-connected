module

public import Model
import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic

/-! The two orientations of each physical label, indexed in mask order. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

@[expose] def Graph.bidirectedArc (G : Graph) : Fin (G.m+G.m) ≃ Arc G :=
  finSumFinEquiv.symm.trans
    { toFun := Sum.elim (fun e => (e,false)) (fun e => (e,true))
      invFun := fun a => if a.2 then .inr a.1 else .inl a.1
      left_inv := by intro a; cases a <;> rfl
      right_inv := by rintro ⟨e,b⟩; cases b <;> rfl }

@[simp] lemma Graph.bidirectedArc_castAdd (G : Graph) (e : E G) :
    G.bidirectedArc (e.castAdd G.m) = (e,false) := by simp [Graph.bidirectedArc]

@[simp] lemma Graph.bidirectedArc_natAdd (G : Graph) (e : E G) :
    G.bidirectedArc (e.natAdd G.m) = (e,true) := by
  simp only [Graph.bidirectedArc,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,Equiv.coe_fn_mk,Sum.elim_inr]

lemma Graph.ofFn_bidirectedArc {α : Type} (G : Graph) (f : Arc G → α) :
    List.ofFn (f ∘ G.bidirectedArc) = (List.ofFn fun e => f (e,false)) ++ (List.ofFn fun e => f (e,true)) := by
  rw [← List.ofFn_fin_append]
  congr 1
  funext a
  refine Fin.addCases ?_ ?_ a
  · intro e
    simp only [Function.comp_apply,Graph.bidirectedArc_castAdd,Fin.append_left]
  · intro e
    simp only [Function.comp_apply,Graph.bidirectedArc_natAdd,Fin.append_right]

end WeightedECSS
