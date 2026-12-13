module

public import Solution.Graph.ComponentEncoding
import Solution.Graph.Connectivity
import Solution.Machines.PartitionNumbering
import Solution.Machines.GraphHeader
import Solution.Machines.FrameOperations
import Solution.Machines.Composition
import Mathlib.Tactic

/-! Count the distinct components of a marked edge set by its least
vertex representatives. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS
open Graph

private def componentPartition (G : Graph) (A : Edges G) : FinPartition G.n where
  part := G.component A
  self_mem v := (G.mem_component_iff A v v).mpr (G.joined_refl A v)
  part_eq {u v} hv := ((G.component_eq_iff A u v).mpr ((G.mem_component_iff A u v).mp hv)).symm

private theorem componentPartition_card (G : Graph) (A : Edges G) :
    (componentPartition G A).representatives.card = (G.components A).card := by
  classical
  let P := componentPartition G A
  have himg : P.representatives.image P.part = G.components A := by
    ext B
    constructor
    · intro h
      obtain ⟨v,_,rfl⟩ := mem_image.mp h
      exact (G.mem_components_iff _ _).mpr ⟨v,rfl⟩
    · intro h
      obtain ⟨v,rfl⟩ := (G.mem_components_iff _ _).mp h
      exact mem_image.mpr ⟨P.representative v,P.representative_mem v,
        P.part_eq (P.representative_mem_part v)⟩
  have hinj : Set.InjOn P.part (↑P.representatives : Set (V G)) := by
    intro u hu v hv he
    have hvU : v ∈ P.part u := he.symm ▸ P.self_mem v
    have heq := P.representative_eq_of_mem hvU
    have hu' : P.representative u = u := (mem_filter.mp hu).2
    have hv' : P.representative v = v := (mem_filter.mp hv).2
    rwa [hu',hv'] at heq
  change P.representatives.card = _
  rw [← himg,Finset.card_image_of_injOn hinj]

noncomputable def Machine.markedComponentCount : Machine :=
  (Machine.takeUnaryPrefix.pairOutput Machine.markedComponentMasks).compose
    (Machine.partitionCount.compose Machine.takeUnaryPrefix)

theorem Machine.runs_markedComponentCount (G : Graph) (A : Edges G) :
    Machine.markedComponentCount.runs (graphWord G ++ setWord A) (List.replicate (G.components A).card true) := by
  have hn : Machine.takeUnaryPrefix.runs (graphWord G ++ setWord A) (List.replicate G.n true) := by
    simp only [graphWord,List.append_assoc,List.singleton_append]
    exact Machine.runs_takeUnaryPrefix G.n _
  have hp := Machine.runs_pairOutput _ _ _ _ _ hn (Machine.runs_markedComponentMasks G A)
  have hf : (Machine.takeUnaryPrefix.pairOutput Machine.markedComponentMasks).runs
      (graphWord G ++ setWord A) (partitionInput (componentPartition G A)) := by
    simpa only [partitionInput,partitionRows,componentPartition] using hp
  have hc := Machine.runs_partitionCount (componentPartition G A)
  rw [componentPartition_card] at hc
  have hu := Machine.runs_takeUnaryPrefix (G.components A).card []
  exact Machine.runs_compose _ _ _ _ _ hf (Machine.runs_compose _ _ _ _ _ hc hu)

end WeightedECSS
