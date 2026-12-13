module

public import Solution.Ascending.LeavesAndSplitting
public import Solution.Graph.DenseComponents
import Solution.Graph.Connectivity
import Solution.Graph.RobustConnectivity
import Mathlib.Tactic

/-! The exposed bridge forest on working blocks at the start of a band. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

@[expose] def workingForest (i : ℕ) (A : Edges G) : Edges G := G.exposedBridges a.x A (a.reserve i A)

@[expose] def workingInterior (i : ℕ) (A : Edges G) : Edges G := A \ a.workingForest i A

@[reducible, expose] def workingGraph (i : ℕ) (A : Edges G) (hG : 0 < G.n) : Graph :=
  G.denseComponents (a.workingInterior i A) hG

@[expose] def workingVertex (i : ℕ) (A : Edges G) (hG : 0 < G.n) (v : V G) : V (a.workingGraph i A hG) :=
  G.denseComponent (a.workingInterior i A) hG v

@[expose] def workingShore (i : ℕ) (A : Edges G) (hG : 0 < G.n) (S : Shore G) : Shore (a.workingGraph i A hG) :=
  S.image (a.workingVertex i A hG)

theorem workingForest_subset (i : ℕ) (A : Edges G) : a.workingForest i A ⊆ A := filter_subset _ _

theorem workingInterior_union (i : ℕ) (A : Edges G) : a.workingInterior i A ∪ a.workingForest i A = A :=
  sdiff_union_of_subset (a.workingForest_subset i A)

theorem workingGraph_forest (i : ℕ) (A : Edges G) (hG : 0 < G.n) :
    (a.workingGraph i A hG).forest (a.workingForest i A) := by
  apply (G.denseComponents_forest_iff _ _ _).mpr
  intro e he hj
  have heA := a.workingForest_subset i A he
  have hB := (mem_filter.mp he).2.1
  apply hB.2
  apply G.joined_mono _ hj
  intro f hf
  rcases mem_union.mp hf with h | h
  · exact mem_erase.mpr ⟨fun hse => (mem_sdiff.mp h).2 (hse.symm ▸ he), (mem_sdiff.mp h).1⟩
  · exact mem_erase.mpr ⟨(mem_erase.mp h).1,a.workingForest_subset i A (mem_erase.mp h).2⟩

theorem workingGraph_joined (i : ℕ) (A : Edges G) (hG : 0 < G.n) (Y : Edges G) (u v : V G) :
    (a.workingGraph i A hG).joined (a.workingForest i A ∪ Y) (a.workingVertex i A hG u) (a.workingVertex i A hG v) ↔
      G.joined (A ∪ Y) u v := by
  unfold workingGraph workingVertex
  rw [G.denseComponents_joined,← union_assoc,a.workingInterior_union]

theorem workingGraph_components (i : ℕ) (A : Edges G) (hG : 0 < G.n) :
    (a.workingGraph i A hG).components (a.workingForest i A) = (G.components A).image (a.workingShore i A hG) := by
  unfold workingGraph
  rw [G.denseComponents_components,a.workingInterior_union]
  rfl

theorem workingShore_injOn (i : ℕ) (A : Edges G) (hG : 0 < G.n) :
    Set.InjOn (a.workingShore i A hG) ↑(G.components A) := by
  change Set.InjOn (fun S : Shore G => S.image (G.denseComponent (a.workingInterior i A) hG)) ↑(G.components A)
  simpa only [a.workingInterior_union] using
    G.denseComponent_image_injOn (a.workingInterior i A) hG (a.workingForest i A)

theorem component_flat {A P : Edges G} (hP : P ⊆ A) {S : Shore G} (hS : S ∈ G.components A) :
    G.cut P S = ∅ := by
  obtain ⟨u,rfl⟩ := (G.mem_components_iff _ _).mp hS
  apply (G.cut_eq_empty_iff _ _).mpr
  intro e he
  have h := G.joined_of_mem (hP he)
  simp only [mem_component_iff]
  exact ⟨fun h' => G.joined_trans h' h,fun h' => G.joined_trans h' (G.joined_symm h)⟩

theorem workingShore_flat {i : ℕ} {A : Edges G} {S : Shore G} (hG : 0 < G.n)
    (hS : S ∈ G.components A) :
    G.denseLift (a.workingInterior i A) hG (a.workingShore i A hG S) = S :=
  G.denseLift_image _ _ _ (component_flat sdiff_subset hS)

theorem workingGraph_cut {i : ℕ} {A : Edges G} {S : Shore G} (hG : 0 < G.n) (P : Edges G)
    (hS : G.cut (a.workingInterior i A) S = ∅) :
    (a.workingGraph i A hG).cut P (a.workingShore i A hG S) = G.cut P S := by
  unfold workingGraph workingShore workingVertex
  rw [G.denseLift_cut,G.denseLift_image _ _ _ hS]

theorem workingGraph_block_degree {i : ℕ} {A R : Edges G} (hG : 0 < G.n) (u : V G) :
    (a.workingGraph i A hG).degree (a.workingForest i A \ R) (a.workingVertex i A hG u) =
      (G.cut (A \ R) (G.component (a.workingInterior i A) u)).card := by
  unfold workingGraph workingVertex
  rw [G.denseComponents_degree]
  congr 1
  have hFlat := component_flat (subset_refl (a.workingInterior i A))
    ((G.mem_components_iff _ _).mpr ⟨u,rfl⟩)
  ext e
  simp only [mem_cut_iff,mem_sdiff]
  refine ⟨fun ⟨⟨he,hr⟩,hc⟩ => ⟨⟨a.workingForest_subset i A he,hr⟩,hc⟩,
    fun ⟨⟨he,hr⟩,hc⟩ => ⟨⟨?_,hr⟩,hc⟩⟩
  by_contra hn
  have h : e ∈ G.cut (a.workingInterior i A) (G.component (a.workingInterior i A) u) :=
    (G.mem_cut_iff _ _ _).mpr ⟨mem_sdiff.mpr ⟨he,hn⟩,hc⟩
  rw [hFlat] at h
  exact notMem_empty e h

theorem workingGraph_external {i : ℕ} {A : Edges G} {C : Shore G} (hG : 0 < G.n) (hpre : a.prefixOK i A) :
    (a.workingGraph i A hG).betweenChildren (a.workingForest i A) (a.external i C) := by
  intro e he hj
  obtain ⟨_,v,hv,hcross⟩ := mem_filter.mp he
  have hcomp : v ∈ G.components A := hpre.2.2.symm ▸ (mem_filter.mp hv).1
  have hconn := (a.workingGraph_joined i A hG ∅ (G.ends e).1 (G.ends e).2).mp (by rw [union_empty]; exact hj)
  have hcut := component_flat (subset_refl A) hcomp
  rw [union_empty] at hconn
  exact ((G.mem_cut_iff _ _ _).mp hcross).2 ((G.joined_iff _ _ _).mp hconn v hcut)

end WeightedECSS.Graph.Climb
