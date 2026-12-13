module

public import Solution.Paths.PieceAccounting
import Solution.Ascending.Hierarchy
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.DegreeTwoComponents
import Solution.Graph.CutSums
import Solution.Graph.PathEnds
import Solution.Paths.OpenChain
import Mathlib.Tactic

/-! Count open pieces and identify the physical labels of two-cycles. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem sum_internal_card_components (A : Edges G) :
    (∑ D ∈ G.components A, (G.internal A D).card) = A.card := by
  have hEmpty : A \ G.crossingLabels A = A := by
    ext e
    rw [mem_sdiff,G.mem_crossingLabels]
    exact ⟨And.left,fun he => ⟨he,not_not_intro (G.joined_of_mem he)⟩⟩
  have h := G.sum_internal_components A A (fun _ => 1)
  rw [hEmpty] at h
  simp only [mass,sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

theorem openPieces_count {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U) :
    (G.openPieces (F \ R) J).card + J.card = (G.components F).card + R.card := by
  let T := (F \ R) ∪ J
  have hedge : T.card = (F \ R).card + J.card := card_union_of_disjoint (disjoint_left.mpr fun e he hj =>
    h.2.1 e (mem_filter.mp (h.2.2.2.2.2.2.1 hj)).1 (G.joined_of_mem (mem_sdiff.mp he).1))
  have hF := G.forest_card F h.1
  have hR := card_sdiff_add_card_eq_card h.2.2.1
  have hpart : ∀ C ∈ G.components T, (G.internal T C).card + (if C ∈ G.openPieces (F \ R) J then 1 else 0) = C.card := by
    intro C hC
    by_cases hOpen : C ∈ G.openPieces (F \ R) J
    · rw [ite_eq_left hOpen]
      exact G.open_piece_forest_card hC (mem_filter.mp hOpen).2
    · rw [ite_eq_right hOpen,add_zero]
      have h := G.degreeTwo_component hC h.2.2.2.2.2.2.2 (fun _ hf => G.provisional_loopless h hf)
      exact (h.resolve_left fun h => hOpen (mem_filter.mpr ⟨hC,h.1⟩)).1
  have hSum := sum_congr rfl hpart
  rw [sum_add_distrib,G.sum_internal_card_components,← sum_filter] at hSum
  have ho : (G.components T).filter (· ∈ G.openPieces (F \ R) J) = G.openPieces (F \ R) J :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
  rw [ho] at hSum
  change T.card + (∑ _ ∈ G.openPieces (F \ R) J, 1) = ∑ C ∈ G.components T, C.card at hSum
  rw [sum_const_nat (fun _ _ => rfl),mul_one] at hSum
  have hCover : (G.components T).biUnion id = univ := eq_univ_of_forall fun v =>
    mem_biUnion.mpr ⟨G.component T v,(G.mem_components_iff _ _).mpr ⟨v,rfl⟩,
      (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)⟩
  have hDis : (↑(G.components T) : Set (Shore G)).PairwiseDisjoint id :=
    fun D hD E hE he => G.components_disjoint T D hD E hE he
  have hSizes : ∑ C ∈ G.components T, C.card = G.n := by
    change ∑ C ∈ G.components T, (id C).card = G.n
    rw [← card_biUnion hDis,hCover,card_univ,Fintype.card_fin]
  omega

@[expose] def twoCycleLabels (P J : Edges G) : Edges G :=
  ((G.closedPieces P J).filter fun C => (G.internal J C).card = 2).biUnion (G.internal J)

theorem twoCycleLabels_subset (P J : Edges G) : G.twoCycleLabels P J ⊆ J :=
  biUnion_subset.mpr fun _ _ => filter_subset _ _

theorem twoCycleLabels_count (P J : Edges G) : (G.twoCycleLabels P J).card = G.twoCycleCount P J := by
  let pieces := (G.closedPieces P J).filter fun C => (G.internal J C).card = 2
  have hd : (↑pieces : Set (Shore G)).PairwiseDisjoint (G.internal J) := by
    intro C hC D hD hne
    exact disjoint_left.mpr fun e he hf => disjoint_left.mp
      (G.components_disjoint (P ∪ J) C (mem_sdiff.mp (mem_filter.mp hC).1).1 D (mem_sdiff.mp (mem_filter.mp hD).1).1 hne)
      (mem_filter.mp he).2.1 (mem_filter.mp hf).2.1
  unfold twoCycleCount twoCycleLabels
  change (pieces.biUnion (G.internal J)).card = 2*pieces.card
  rw [card_biUnion hd,show (∑ C ∈ pieces, (G.internal J C).card) = (∑ _ ∈ pieces, 2) from
    sum_congr rfl fun _ hC => (mem_filter.mp hC).2]
  simp [mul_comm]

theorem twoCycle_complementary {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U) :
    G.twoCycleLabels (F \ R) J ⊆ G.complementaryLabels F X U := by
  intro e he
  obtain ⟨C,hC,heC⟩ := mem_biUnion.mp he
  obtain ⟨hClosed,hTwo⟩ := mem_filter.mp hC
  have hComp := (mem_sdiff.mp hClosed).1
  obtain ⟨f,g,hfg,hPair⟩ := card_eq_two.mp hTwo
  have hJ : G.internal J C ⊆ J := filter_subset _ _
  have hfJ := hJ (hPair ▸ mem_insert_self f {g})
  have hgJ := hJ (hPair ▸ mem_insert_of_mem (mem_singleton_self g))
  have hXJ := (h.2.2.2.2.2.2.1 : J ⊆ G.internal X (U.biUnion id)).trans (filter_subset _ _)
  have hReg := G.used_piece_region h hComp ⟨e,heC⟩
  have hPart := (G.used_piece_partition h hComp ⟨e,heC⟩).1
  have hCount : (G.pieceChildren F C).card = 2 := (G.closed_piece_connector_count h hClosed).2.symm.trans hTwo
  obtain ⟨V,W,hVW,hChildren⟩ := card_eq_two.mp hCount
  have hV : V ∈ G.components F := (mem_filter.mp (hChildren ▸ mem_insert_self V {W})).1
  have hW : W ∈ G.components F := (mem_filter.mp (hChildren ▸ mem_insert_of_mem (mem_singleton_self W))).1
  have hloc (e' : E G) (he' : e' ∈ G.internal J C) :
      ((G.ends e').1 ∈ V ∧ (G.ends e').2 ∈ W) ∨ ((G.ends e').1 ∈ W ∧ (G.ends e').2 ∈ V) := by
    have hends := (mem_filter.mp he').2
    have ha := hends.1
    have hb := hends.2
    rw [← hPart,hChildren,biUnion_insert,singleton_biUnion,mem_union,id_eq,id_eq] at ha hb
    have hne := h.2.1 e' (hXJ (hJ he'))
    rcases ha with hl | hl <;> rcases hb with hr | hr
    · exact (hne (G.joined_in_component hV hl hr)).elim
    · exact Or.inl ⟨hl,hr⟩
    · exact Or.inr ⟨hl,hr⟩
    · exact (hne (G.joined_in_component hW hl hr)).elim
  have hSame : G.sameLocalBank F f g := by
    rcases hloc f (hPair ▸ mem_insert_self f {g}) with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
      rcases hloc g (hPair ▸ mem_insert_of_mem (mem_singleton_self g)) with ⟨hc,hd⟩ | ⟨hc,hd⟩
    · exact G.sameLocalBank_of_end_connections (Or.inl ⟨G.joined_in_component hV ha hc,G.joined_in_component hW hb hd⟩)
    · exact G.sameLocalBank_of_end_connections (Or.inr ⟨G.joined_in_component hV ha hd,G.joined_in_component hW hb hc⟩)
    · exact G.sameLocalBank_of_end_connections (Or.inr ⟨G.joined_in_component hW ha hd,G.joined_in_component hV hb hc⟩)
    · exact G.sameLocalBank_of_end_connections (Or.inl ⟨G.joined_in_component hW ha hc,G.joined_in_component hV hb hd⟩)
  have hOpp : G.oppositeChoices F f g := by
    refine ⟨hfg,hSame,fun v hv => ?_⟩
    obtain ⟨k,hk,hv'⟩ := G.incident_of_positive_degree hv
    have hkC : k ∈ G.internal J C := hPair ▸ hk
    have hVC : v ∈ C := by
      rcases hv' with h | h
      · exact h ▸ (mem_filter.mp hkC).2.1
      · exact h ▸ (mem_filter.mp hkC).2.2
    have hdeg := G.degree_on_used_piece h hComp ⟨e,heC⟩ hVC
    have hh := h.2.2.2.2.2.2.2 v
    have hsub : {f,g} ⊆ J := by rw [← hPair]; exact hJ
    have hdegUnion : G.degree (F ∪ {f,g}) v ≤ G.degree ((F \ R) ∪ J) v := by
      have hc : G.cut F {v} = G.cut (F \ R) {v} := by
        apply eq_of_superset_of_card_ge (G.cut_mono sdiff_subset _)
        exact hdeg.ge.trans (G.degree_mono (filter_subset _ _) v)
      unfold degree
      rw [G.cut_union,G.cut_union,hc]
      exact card_le_card (union_subset_union Subset.rfl (G.cut_mono hsub _))
    exact hdegUnion.trans hh
  refine mem_filter.mpr ⟨h.2.2.2.2.2.2.1 (hJ heC),f,hXJ hfJ,g,hXJ hgJ,?_,hOpp⟩
  have he' : e ∈ ({f,g} : Edges G) := hPair.symm ▸ heC
  rcases mem_insert.mp he' with rfl | he'
  · exact fun _ _ => Iff.rfl
  · obtain rfl := mem_singleton.mp he'
    exact fun D hD => (hSame D hD).symm

end WeightedECSS.Graph
