module

public import Solution.Graph.RobustEncoding
public import Solution.Graph.RobustConnectivity
import Mathlib.Data.Finset.Sort

/-! Number robust free components by their least original vertex labels. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

@[expose] def representative (v : V G) : V G :=
  (robustClass G G.free v).min' ⟨v,mem_robustClass.mpr (robust_refl G G.free v)⟩

lemma robust_representative (v : V G) : G.robust G.free v (G.representative v) :=
  mem_robustClass.mp (min'_mem _ _)

lemma representative_eq_iff (u v : V G) :
    G.representative u = G.representative v ↔ G.robust G.free u v := by
  constructor
  · intro h
    exact robust_trans G (robust_representative G u) (robust_symm G (h.symm ▸ robust_representative G v))
  · intro h
    have he : robustClass G G.free u = robustClass G G.free v := by
      ext x
      simp only [mem_robustClass]
      exact ⟨robust_trans G (robust_symm G h),robust_trans G h⟩
    exact le_antisymm (min'_le _ _ (he.symm ▸ min'_mem _ _)) (min'_le _ _ (he ▸ min'_mem _ _))

lemma representative_fixed (v : V G) : G.representative (G.representative v) = G.representative v :=
  (representative_eq_iff G _ _).mpr (robust_symm G (robust_representative G v))

@[expose] def representatives : Shore G := univ.filter fun v => G.representative v = v

lemma representative_mem (v : V G) : G.representative v ∈ G.representatives :=
  mem_filter.mpr ⟨mem_univ _,representative_fixed G v⟩

@[expose] def quotientVertex (v : V G) : Fin G.representatives.card :=
  (G.representatives.orderIsoOfFin rfl).symm ⟨G.representative v,representative_mem G v⟩

lemma quotientVertex_eq_iff (u v : V G) :
    G.quotientVertex u = G.quotientVertex v ↔ G.robust G.free u v := by
  rw [← G.representative_eq_iff]
  exact ⟨fun h => congrArg Subtype.val ((G.representatives.orderIsoOfFin rfl).symm.injective h),
    fun h => congrArg (G.representatives.orderIsoOfFin rfl).symm (Subtype.ext h)⟩

lemma quotientVertex_surjective : Function.Surjective G.quotientVertex := by
  intro i
  let v := G.representatives.orderIsoOfFin rfl i
  have h : G.representative v.val = v.val := (mem_filter.mp v.property).2
  exact ⟨v.val, (congrArg (G.representatives.orderIsoOfFin rfl).symm (Subtype.ext h)).trans
    ((G.representatives.orderIsoOfFin rfl).symm_apply_apply i)⟩

lemma quotientVertex_val (v : V G) :
    (G.quotientVertex v).val = (G.representatives.sort).idxOf (G.representative v) :=
  Finset.orderIsoOfFin_symm_apply _ _ _

end BoundedWeights.Graph
