module

public import Solution.Machines.PartitionNumbering
public import Solution.Paths.Ports
public import Solution.Graph.Connectivity
import Solution.Graph.ComponentEncoding
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader

/-! Number ordinary free components by their least vertex labels. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def Graph.freePartition (G : Graph) : FinPartition G.n where
  part := G.component G.free
  self_mem v := (mem_component_iff G G.free v v).mpr (joined_refl G G.free v)
  part_eq h := (component_eq_iff G G.free _ _).mpr
    (joined_symm G ((mem_component_iff G G.free _ _).mp h))

private def Graph.componentMinimum (G : Graph) (C : FreeComponent G) : V G :=
  C.val.min' (by
    obtain ⟨u,hu⟩ := (G.mem_components_iff G.free C.val).mp C.property
    exact ⟨u,hu ▸ G.freePartition.self_mem u⟩)

private lemma Graph.componentMinimum_comp (G : Graph) (u : V G) :
    G.componentMinimum (G.comp u) = G.freePartition.representative u := rfl

private lemma Graph.componentMinimum_fixed (G : Graph) (C : FreeComponent G) :
    G.freePartition.representative (G.componentMinimum C) = G.componentMinimum C := by
  obtain ⟨u,hu⟩ := (G.mem_components_iff G.free C.val).mp C.property
  have hC : G.comp u = C := Subtype.ext hu
  rw [← hC,G.componentMinimum_comp]
  exact (G.freePartition.representative_eq_of_mem (G.freePartition.representative_mem_part u)).symm

private def Graph.componentRepresentatives (G : Graph) : FreeComponent G ≃ G.freePartition.representatives where
  toFun C := ⟨G.componentMinimum C,mem_filter.mpr ⟨mem_univ _,G.componentMinimum_fixed C⟩⟩
  invFun r := G.comp r.val
  left_inv C := (vertex_mem_freeComponent G (G.componentMinimum C) C).mp (min'_mem _ _)
  right_inv r := Subtype.ext ((G.componentMinimum_comp r.val).trans (mem_filter.mp r.property).2)

lemma Graph.freePartition_count (G : Graph) : G.freePartition.representatives.card = G.k := by
  simpa only [Fintype.card_coe,Graph.k] using (Fintype.card_congr G.componentRepresentatives).symm

def Graph.componentRanks (G : Graph) : FreeComponent G ≃ Fin G.k :=
  G.componentRepresentatives.trans (G.freePartition.representatives.orderIsoOfFin G.freePartition_count).symm.toEquiv

lemma Graph.componentRanks_apply (G : Graph) (u : V G) :
    (G.componentRanks (G.comp u)).val = (G.freePartition.rank u).val := by
  change ((G.freePartition.representatives.orderIsoOfFin G.freePartition_count).symm
    (G.componentRepresentatives (G.comp u))).val = _
  rw [orderIsoOfFin_symm_apply,FinPartition.rank_val]
  exact congrArg (G.freePartition.representatives.sort.idxOf) (G.componentMinimum_comp u)

noncomputable def Machine.readFreePartition : Machine :=
  Machine.takeUnaryPrefix.pairOutput Machine.freeComponentMasks

theorem Machine.runs_readFreePartition (G : Graph) (tail : Word) :
    Machine.readFreePartition.runs (graphWord G ++ tail) (partitionInput G.freePartition) := by
  have hn : Machine.takeUnaryPrefix.runs (graphWord G ++ tail) (List.replicate G.n true) := by
    simp only [graphWord,List.append_assoc,List.singleton_append]
    exact Machine.runs_takeUnaryPrefix _ _
  exact Machine.runs_pairOutput _ _ _ _ _ hn (Machine.runs_freeComponentMasks G tail)

end BoundedWeights
