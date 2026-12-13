module

public import Model
public import Solution.ThinSets.Cover
import Solution.ThinSets.ComponentThinness
import Solution.ThinSets.DependencyLevels
import Solution.ThinSets.Ratio
import Solution.ThinSets.ResiduePartition

/-! Partition the dependency forest by removing one residue class of up-links. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

open Graph

/-- thm:decomposition -/
theorem decomposition (G : Graph) (K : ℚ) (hK : 0 < K) (hK' : K ≤ 1/100) (T : Edges G) (r : V G)
    (U W : Finset (Edges G)) (ht : G.treeFor T) (hu : G.reference T r U)
    (hw : ∀ P ∈ W, G.shadow T P) (hc : G.covers T W) :
    ∃ blocks : Finset (Finset (Edges G)), blocks.biUnion id = W ∧
      (∀ C ∈ blocks, C.Nonempty ∧ G.thin T (thinness K) C) ∧
      (∀ C ∈ blocks, ∀ D ∈ blocks, C ≠ D → Disjoint C D) ∧
      G.familyPrice T (U \ blocks.biUnion (G.drop U)) ≤ alpha K * G.familyPrice T U := by
  obtain ⟨D⟩ := exists_dependency_covers G ht.1 hu hw hc
  have hb : 0 < thinness K := thinness_pos hK hK'
  let label (u : Edges G) : Fin (thinness K) := ⟨D.labelLevel u % thinness K,Nat.mod_lt _ hb⟩
  let keep (i : Fin (thinness K)) (u : Edges G) := D.labelLevel u % thinness K ≠ i.val
  let parts (i : Fin (thinness K)) := D.componentFamily ht.1 hu (keep i)
  apply decomposition_of_residue_partitions G K hK hK' T U W label parts
  intro i
  obtain ⟨hunion,hn,hdisj,hcover⟩ := D.components_partition_and_cover ht.1 hu (keep i)
  exact ⟨hunion,fun C hC => ⟨hn C hC,D.residue_components_thin ht.1 hu hw hb i hC⟩,hdisj,
    fun u hu hneq => hcover u hu (fun h => hneq (Fin.ext h))⟩

end WeightedECSS
