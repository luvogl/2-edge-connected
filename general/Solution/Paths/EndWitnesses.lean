module

public import Solution.Paths.OpenConnectors
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.ForestPaths
import Solution.Graph.PathComponents
import Solution.Graph.PathEnds
import Solution.Graph.PathOrder
import Mathlib.Tactic

/-! Choose the exterior attachment nearest to each extreme of an open chain. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def chainEnds (P J : Edges G) : Shore G :=
  univ.filter fun q => G.degree (P ∪ J) q = 1 ∧ G.component (P ∪ J) q ∈ G.usedOpenPieces P J

@[expose] def endAttachments (F R J X : Edges G) (q : V G) : Edges G :=
  G.internal X (G.component ((F \ R) ∪ J) q) ∩ G.cut X (G.component F q)

@[expose] def chainAttachment (F : Edges G) (q : V G) (e : E G) : V G :=
  if (G.ends e).1 ∈ G.component F q then (G.ends e).1 else (G.ends e).2

@[expose] def attachmentRank (F : Edges G) (q : V G) (e : E G) : ℕ :=
  (G.path F q (G.chainAttachment F q e)).card

structure EndWitnesses (F R J X W : Edges G) : Prop where
  subset : W ⊆ X
  bound : W.card ≤ 2 * (G.openPieces (F \ R) J).card
  extreme : ∀ q ∈ G.chainEnds (F \ R) J, ∀ e ∈ G.endAttachments F R J X q,
    ∃ f ∈ W, f ∈ G.endAttachments F R J X q ∧ G.attachmentRank F q f ≤ G.attachmentRank F q e

theorem endAttachments_subset (F R J X : Edges G) (q : V G) : G.endAttachments F R J X q ⊆ X :=
  inter_subset_left.trans (filter_subset _ _)

theorem chain_ends_count {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U) :
    (G.chainEnds (F \ R) J).card ≤ 2 * (G.openPieces (F \ R) J).card := by
  let P := F \ R
  let T := P ∪ J
  let I := G.usedOpenPieces P J
  let L (C : Shore G) := C.filter fun q => G.degree T q = 1
  have hL : ∀ C ∈ I, (L C).card = 2 := by
    intro C hC
    obtain ⟨hOpen,hUsed⟩ := mem_filter.mp hC
    obtain ⟨hComp,hForest⟩ := mem_filter.mp hOpen
    have hW : G.paths (G.internal T C) := ⟨hForest,fun u =>
      (G.degree_mono (filter_subset _ _) u).trans (h.2.2.2.2.2.2.2 u)⟩
    have hCn : C ∈ G.components (G.internal T C) := by
      rw [← G.componentEdges_eq_internal hComp]
      exact G.component_of_componentEdges hComp
    have hI : G.componentEdges (G.internal T C) C = G.internal T C := by
      ext e
      rw [G.mem_componentEdges]
      exact ⟨And.left,fun he => ⟨he,(mem_filter.mp he).2.1⟩⟩
    have hN : (G.componentEdges (G.internal T C) C).Nonempty := by
      rw [hI]
      exact hUsed.mono (filter_subset_filter _ subset_union_right)
    have hCard := G.component_degree_one_count hW hCn hN
    have hEq : L C = C.filter (fun q => G.degree (G.internal T C) q = 1) := by
      ext q
      simp only [L,mem_filter]
      apply and_congr_right
      intro hq
      rw [← G.componentEdges_eq_internal hComp,G.degree_componentEdges hComp,ite_eq_left hq]
    rw [hEq]
    exact hCard
  have hsub : G.chainEnds P J ⊆ I.biUnion L := by
    intro q hq
    obtain ⟨hd,hC⟩ := (mem_filter.mp hq).2
    exact mem_biUnion.mpr ⟨_,hC,mem_filter.mpr ⟨(G.mem_component_iff _ _ _).mpr (G.joined_refl _ _),hd⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ C ∈ I, (L C).card := card_biUnion_le
    _ = 2*I.card := by rw [sum_const_nat hL,Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 2 (card_filter_le _ _)

theorem endWitnesses_of_choices {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    (W : V G → Edges G)
    (hs : ∀ q ∈ G.chainEnds (F \ R) J, W q ⊆ G.endAttachments F R J X q ∧ (W q).card ≤ 1 ∧
      ∀ e ∈ G.endAttachments F R J X q, ∃ f ∈ W q, G.attachmentRank F q f ≤ G.attachmentRank F q e) :
    G.EndWitnesses F R J X ((G.chainEnds (F \ R) J).biUnion W) := by
  let L := G.chainEnds (F \ R) J
  refine ⟨biUnion_subset.mpr fun q hq => (hs q hq).1.trans (G.endAttachments_subset _ _ _ _ _),?_,?_⟩
  · calc
      _ ≤ ∑ q ∈ L, (W q).card := card_biUnion_le
      _ ≤ ∑ _ ∈ L, 1 := sum_le_sum fun q hq => (hs q hq).2.1
      _ = L.card := by rw [sum_const_nat (fun _ _ => rfl),mul_one]
      _ ≤ _ := G.chain_ends_count h
  · intro q hq e he
    obtain ⟨f,hf,hr⟩ := (hs q hq).2.2 e he
    exact ⟨f,mem_biUnion.mpr ⟨q,hq,hf⟩,(hs q hq).1 hf,hr⟩

theorem attachment_sides {F R J X : Edges G} {q : V G} {e : E G} (he : e ∈ G.endAttachments F R J X q) :
    G.chainAttachment F q e ∈ G.component F q ∧
    ((G.chainAttachment F q e = (G.ends e).1 ∧ (G.ends e).2 ∉ G.component F q) ∨
      (G.chainAttachment F q e = (G.ends e).2 ∧ (G.ends e).1 ∉ G.component F q)) := by
  have hC := ((G.mem_cut_iff _ _ _).mp (mem_inter.mp he).2).2
  by_cases hu : (G.ends e).1 ∈ G.component F q
  · exact ⟨by simpa only [chainAttachment,ite_eq_left hu] using hu,
      Or.inl ⟨ite_eq_left hu,fun hv => hC (iff_of_true hu hv)⟩⟩
  · have hv : (G.ends e).2 ∈ G.component F q := by by_contra hn; exact hC (iff_of_false hu hn)
    exact ⟨by simpa only [chainAttachment,ite_eq_right hu] using hv,Or.inr ⟨ite_eq_right hu,hu⟩⟩

theorem attachment_path_mono {F R J X : Edges G} {q : V G} {e f : E G}
    (hForest : G.forest F) (hPath : ∀ u ∈ G.component F q, G.degree F u ≤ 2) (hq : G.degree F q = 1)
    (he : e ∈ G.endAttachments F R J X q) (hf : f ∈ G.endAttachments F R J X q)
    (hRank : G.attachmentRank F q f ≤ G.attachmentRank F q e) :
    G.path F q (G.chainAttachment F q f) ⊆ G.path F q (G.chainAttachment F q e) := by
  let D := G.component F q
  let Z := G.componentEdges F D
  let u := G.chainAttachment F q f
  let v := G.chainAttachment F q e
  have hD : D ∈ G.components F := (G.mem_components_iff _ _).mpr ⟨q,rfl⟩
  have hqD : q ∈ D := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hu : u ∈ D := (G.attachment_sides hf).1
  have hv : v ∈ D := (G.attachment_sides he).1
  have hZ := G.componentEdges_paths hForest hD hPath
  have hDZ := G.component_of_componentEdges hD
  have hZeq : G.componentEdges Z D = Z := by
    ext a
    rw [G.mem_componentEdges]
    exact ⟨And.left,fun ha => ⟨ha,(G.mem_componentEdges.mp ha).2⟩⟩
  have hq' : G.degree Z q = 1 := by rw [G.degree_componentEdges hD,ite_eq_left hqD,hq]
  have hNZ : Z.Nonempty := by
    have hqPos : 0 < G.degree Z q := by rw [hq']; exact Nat.one_pos
    have hh : (G.cut Z {q}).Nonempty := card_pos.mp hqPos
    exact hh.mono fun a ha => (G.mem_cut_iff _ _ _).mp ha |>.1
  obtain ⟨o,hFirst,hRankEq⟩ := G.component_order_at_endpoint hZ hDZ (hZeq.symm ▸ hNZ) hqD hq'
  have hEq (z : V G) (hz : z ∈ D) : G.path Z q z = G.path F q z :=
    G.path_eq_of_forest_extension hZ.1 hForest (fun _ ha => (G.mem_componentEdges.mp ha).1) (G.joined_componentEdges_of_mem hD hqD hz)
  have hr0 : o.rank q = 0 := hFirst ▸ o.first_rank
  have hruv : o.rank u ≤ o.rank v := by
    rw [hRankEq]
    change (G.path Z q u).card ≤ (G.path Z q v).card
    rw [hEq u hu,hEq v hv]
    exact hRank
  change G.path F q u ⊆ G.path F q v
  rw [← hEq u hu,← hEq v hv]
  intro a ha
  obtain ⟨haC,haL,haR⟩ := (o.mem_path_iff q hqD u hu (hr0.symm ▸ Nat.zero_le _) a).mp ha
  exact (o.mem_path_iff q hqD v hv (hr0.symm ▸ Nat.zero_le _) a).mpr ⟨haC,haL,haR.trans hruv⟩

end WeightedECSS.Graph
