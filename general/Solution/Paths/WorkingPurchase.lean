module

public import Solution.Paths.BetweenPurchase
public import Solution.Paths.PieceGuarantees
import Solution.Graph.Connectivity
import Solution.Graph.RobustConnectivity
import Solution.Paths.PruneConditions
import Mathlib.Tactic

/-! Restore the split forest edges and transfer the certificates for the working graph. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem betweenPurchase_subset {F X R J : Edges G} {U : Finset (Shore G)}
    (h : G.provisional F X R J U) : G.betweenPurchase (F \ R) J X ⊆ X := by
  have hs := G.interPieceLinks_spec (X := X) h.2.2.2.2.2.2.2 (fun _ hf => G.provisional_loopless h hf)
  exact union_subset (inter_subset_right.trans (G.provisional_connectors_subset h)) (hs.1.trans (filter_subset _ _))

theorem protected_of_betweenPurchase {F X R J : Edges G} {U : Finset (Shore G)} {K : Edges G}
    (h : G.provisional F X R J U) (hW : G.betweenPurchase (F \ R) J X ⊆ K) {e : E G}
    (he : e ∈ G.betweenPieces (F \ R) J X) (heK : e ∉ K) :
    G.protectedLabel ((F \ R) ∪ J ∪ K) e := by
  let P := F \ R
  let T := P ∪ J
  let Z := G.closedPathEdges P J
  let Y := G.interPieceLinks P J X
  have heY : e ∉ Y := fun heY => heK (hW (mem_union_right _ heY))
  have hs := G.interPieceLinks_spec (X := X) h.2.2.2.2.2.2.2 (fun _ hf => G.provisional_loopless h hf)
  refine G.robust_mono ?_ (hs.2.2 e (mem_sdiff.mpr ⟨he,heY⟩))
  intro f hf
  rcases mem_union.mp hf with hZ | hA
  · have hT : f ∈ Z ∪ G.openPathEdges P J := mem_union_left _ hZ
    rw [G.closed_open_cover] at hT
    exact mem_union_left _ hT
  · rcases mem_union.mp hA with hA | hY
    · have hT : f ∈ Z ∪ G.openPathEdges P J := mem_union_right _ hA
      rw [G.closed_open_cover] at hT
      exact mem_union_left _ hT
    · exact mem_union_right _ (hW (mem_union_right _ hY))

theorem closed_edges_installed {F R J X K : Edges G}
    (hW : G.betweenPurchase (F \ R) J X ⊆ K) : G.closedPathEdges (F \ R) J ⊆ F ∪ K := by
  intro f hZ
  let P := F \ R
  let Z := G.closedPathEdges P J
  have hT : f ∈ Z ∪ G.openPathEdges P J := mem_union_left _ hZ
  rw [G.closed_open_cover] at hT
  rcases mem_union.mp hT with hP | hJ
  · exact mem_union_left _ (mem_sdiff.mp hP).1
  · exact mem_union_right _ (hW (mem_union_left _ (mem_inter.mpr ⟨hZ,hJ⟩)))

theorem working_purchase_spec {F X R J : Edges G} {U : Finset (Shore G)} {K : Edges G}
    (h : G.provisional F X R J U) (hW : G.betweenPurchase (F \ R) J X ⊆ K) (hK : K ⊆ X)
    (hlocal : ∀ C ∈ G.usedOpenPieces (F \ R) J, ∀ e ∈ G.internal J C \ K, G.protectedLabel (F ∪ K) e) :
    G.chainPurchase F X R J K := by
  let P := F \ R
  let T := P ∪ J
  have hZ := G.closed_edges_installed (R := R) hW
  have hJ : ∀ e ∈ J \ K, G.protectedLabel (F ∪ K) e := by
    intro e he
    obtain ⟨heJ,heK⟩ := mem_sdiff.mp he
    let C := G.component T (G.ends e).1
    have hc : C ∈ G.components T := (G.mem_components_iff _ _).mpr ⟨_,rfl⟩
    have hl : (G.ends e).1 ∈ C := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
    have hr : (G.ends e).2 ∈ C := (G.mem_component_iff _ _ _).mpr (G.joined_of_mem (mem_union_right P heJ))
    have hj : e ∈ G.internal J C := mem_filter.mpr ⟨heJ,hl,hr⟩
    by_cases hO : C ∈ G.openPieces P J
    · exact hlocal C (mem_filter.mpr ⟨hO,⟨e,hj⟩⟩) e (mem_sdiff.mpr ⟨hj,heK⟩)
    · have hC : C ∈ G.closedPieces P J := mem_sdiff.mpr ⟨hc,hO⟩
      have hZe : e ∈ G.closedPathEdges P J :=
        mem_biUnion.mpr ⟨C,hC,mem_filter.mpr ⟨mem_union_right _ heJ,hl,hr⟩⟩
      exact (heK (hW (mem_union_left _ (mem_inter.mpr ⟨hZe,heJ⟩)))).elim
  have hreplace : ∀ e ∈ T ∪ K, e ∈ F ∪ K ∨ G.protectedLabel (F ∪ K) e := by
    intro e he
    rcases mem_union.mp he with ht | hk
    · rcases mem_union.mp ht with hp | hj
      · exact Or.inl (mem_union_left _ (mem_sdiff.mp hp).1)
      · by_cases hk : e ∈ K
        · exact Or.inl (mem_union_right _ hk)
        · exact Or.inr (hJ e (mem_sdiff.mpr ⟨hj,hk⟩))
    · exact Or.inl (mem_union_right _ hk)
  have hbetween : ∀ e ∈ X \ K, ¬ G.joined T (G.ends e).1 (G.ends e).2 → G.protectedLabel (F ∪ K) e :=
    fun e he hj => G.protected_from_replaced hreplace
      (G.protected_of_betweenPurchase h hW (mem_filter.mpr ⟨(mem_sdiff.mp he).1,hj⟩) (mem_sdiff.mp he).2)
  refine ⟨hK,hJ,?_,?_⟩
  · intro e he
    by_cases hj : G.joined T (G.ends e).1 (G.ends e).2
    · exact G.joined_from_replaced hreplace (G.joined_mono subset_union_left hj)
    · exact ((G.robust_iff_erase _ _ _).mp (hbetween e he hj)).1
  · intro e he
    obtain ⟨heX,heNo⟩ := mem_filter.mp he
    have hj : G.joined T (G.ends e).1 (G.ends e).2 := by_contra (fun hn => heNo (hbetween e heX hn))
    let C := G.component T (G.ends e).1
    have hl : (G.ends e).1 ∈ C := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
    have hr : (G.ends e).2 ∈ C := (G.mem_component_iff _ _ _).mpr hj
    have hC : C ∈ G.openPieces P J := by
      by_contra hC
      have hc : C ∈ G.closedPieces P J := mem_sdiff.mpr ⟨(G.mem_components_iff _ _).mpr ⟨_,rfl⟩,hC⟩
      exact heNo (G.robust_mono hZ (G.working_closed_piece_protected h.2.2.2.2.2.2.2
        (fun _ hf => G.provisional_loopless h hf) hc hl hr))
    exact ⟨C,hC,mem_filter.mpr ⟨(mem_sdiff.mp heX).1,hl,hr⟩⟩

theorem working_cut_subset {F X R J K : Edges G} {S : Shore G}
    (h : G.chainPurchase F X R J K) (hs : (G.cut (F ∪ K) S).card = 1) :
    G.cut ((F \ R) ∪ J) S ⊆ G.cut (F ∪ K) S := by
  intro e he
  obtain ⟨he,hcross⟩ := (G.mem_cut_iff _ _ _).mp he
  have hMem : e ∈ F ∪ K := by
    rcases mem_union.mp he with hp | hj
    · exact mem_union_left _ (mem_sdiff.mp hp).1
    · by_cases hk : e ∈ K
      · exact mem_union_right _ hk
      · have hb := G.cut_card_of_protected (h.2.1 e (mem_sdiff.mpr ⟨hj,hk⟩))
          ((G.mem_cut_iff univ S e).mpr ⟨mem_univ _,hcross⟩)
        omega
  exact (G.mem_cut_iff _ _ _).mpr ⟨hMem,hcross⟩

end WeightedECSS.Graph
