module

public import Solution.Paths.OpenDeferrals
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.CutSums
import Solution.Graph.PathEnds
import Solution.Paths.PieceSets
import Solution.Banks.BankEndpoints
import Mathlib.Tactic

/-! Retain provisional connectors only in open pieces after restoring the old forest. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def openConnectors (P J : Edges G) : Edges G := (G.openPieces P J).biUnion (G.internal J)

theorem openConnectors_subset (P J : Edges G) : G.openConnectors P J ⊆ J :=
  biUnion_subset.mpr fun _ _ => filter_subset _ _

theorem openConnectors_eq_sdiff (P J : Edges G) : G.openConnectors P J = J \ G.closedPathEdges P J := by
  ext e
  constructor
  · intro he
    obtain ⟨C,hC,he⟩ := mem_biUnion.mp he
    refine mem_sdiff.mpr ⟨(mem_filter.mp he).1,fun hf => ?_⟩
    obtain ⟨D,hD,hf⟩ := mem_biUnion.mp hf
    have hne : C ≠ D := fun heq => (mem_sdiff.mp hD).2 (heq ▸ hC)
    exact disjoint_left.mp (G.components_disjoint (P ∪ J) C (mem_filter.mp hC).1 D (mem_sdiff.mp hD).1 hne)
      (mem_filter.mp he).2.1 (mem_filter.mp hf).2.1
  · intro he
    have hu : e ∈ G.closedPathEdges P J ∪ G.openPathEdges P J := (G.closed_open_cover P J).symm ▸
      mem_union_right P (mem_sdiff.mp he).1
    obtain ⟨C,hC,hI⟩ := mem_biUnion.mp ((mem_union.mp hu).resolve_left (mem_sdiff.mp he).2)
    exact mem_biUnion.mpr ⟨C,hC,mem_filter.mpr ⟨(mem_sdiff.mp he).1,(mem_filter.mp hI).2⟩⟩

theorem joined_restrict_flat {A : Edges G} {C : Shore G} (hC : G.cut A C = ∅)
    {u v : V G} (hu : u ∈ C) (hv : v ∈ C) : G.joined (G.internal A C) u v ↔ G.joined A u v := by
  refine ⟨G.joined_mono (filter_subset _ _),fun h => (G.joined_iff _ _ _).mpr fun S hs => ?_⟩
  have hCut : G.cut A (S ∩ C) = ∅ := by
    rw [G.cut_eq_empty_iff] at hs ⊢
    intro e he
    have hside := (G.cut_eq_empty_iff _ _).mp hC e he
    by_cases h : (G.ends e).1 ∈ C
    · have h' := hside.mp h
      simpa only [mem_inter,h,h',and_true] using hs e (mem_filter.mpr ⟨he,h,h'⟩)
    · have h' : (G.ends e).2 ∉ C := fun hf => h (hside.mpr hf)
      simp [h,h']
  simpa only [mem_inter,hu,hv,and_true] using (G.joined_iff _ _ _).mp h _ hCut

theorem openConnector_piece {F X R J : Edges G} {U : Finset (Shore G)} (_ : G.provisional F X R J U)
    {e : E G} (he : e ∈ G.openConnectors (F \ R) J) :
    ∃ C ∈ G.usedOpenPieces (F \ R) J, e ∈ G.internal J C := by
  obtain ⟨C,hC,he⟩ := mem_biUnion.mp he
  exact ⟨C,mem_filter.mpr ⟨hC,e,he⟩,he⟩

theorem used_open_piece_flat {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    {C : Shore G} (hC : C ∈ G.usedOpenPieces (F \ R) J) : G.cut (F ∪ G.openConnectors (F \ R) J) C = ∅ := by
  obtain ⟨hOpen,hUsed⟩ := mem_filter.mp hC
  have hComp := (mem_filter.mp hOpen).1
  have hRegion := G.used_piece_region h hComp hUsed
  apply (G.cut_eq_empty_iff _ _).mpr
  intro e he
  rcases mem_union.mp he with hF | hK
  · have hin : (G.ends e).1 ∈ C → e ∈ F \ R := fun hu => mem_sdiff.mpr ⟨hF,G.eligible_edges_unsplit h hF (hRegion hu)⟩
    refine ⟨fun hu => (G.componentEnds hComp (mem_union_left _ (hin hu))).mp hu,fun hv => ?_⟩
    have hU := G.used_piece_child h hComp hRegion hv
    exact (mem_filter.mp hU).2 ((G.mem_component_iff _ _ _).mpr (G.joined_symm (G.joined_of_mem hF)))
  · exact G.componentEnds hComp (mem_union_right _ (G.openConnectors_subset _ _ hK))

theorem forest_restore_open {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U) :
    G.forest (F ∪ G.openConnectors (F \ R) J) := by
  let T := (F \ R) ∪ J
  let K := G.openConnectors (F \ R) J
  let B := F ∪ K
  intro e he
  refine ⟨he,fun hj => ?_⟩
  by_cases used : ∃ C ∈ G.usedOpenPieces (F \ R) J, (G.ends e).1 ∈ C
  · obtain ⟨C,hC,heC⟩ := used
    have hOpen := (mem_filter.mp hC).1
    have hFor := (mem_filter.mp hOpen).2
    have hFlat := G.used_open_piece_flat h hC
    have hfEnds := (G.cut_eq_empty_iff _ _).mp hFlat e he
    have hErase : G.cut (B.erase e) C = ∅ := subset_empty.mp ((G.cut_mono (erase_subset _ _) _).trans_eq hFlat)
    have hI : G.internal B C ⊆ G.internal T C := by
      rw [G.internal_union,← (G.used_piece_partition h (mem_filter.mp hOpen).1 (mem_filter.mp hC).2).2.2]
      exact G.internal_union (F \ R) J C ▸ union_subset_union Subset.rfl (filter_subset_filter _ (G.openConnectors_subset _ _))
    have heT := hI (mem_filter.mpr ⟨he,heC,hfEnds.mp heC⟩)
    have hJoin := (G.joined_restrict_flat hErase heC (hfEnds.mp heC)).mpr hj
    exact (hFor e heT).2 (G.joined_mono (fun f hf => by
      obtain ⟨hfB,hfC,hfD⟩ := mem_filter.mp hf
      exact mem_erase.mpr ⟨(mem_erase.mp hfB).1,hI (mem_filter.mpr ⟨(mem_erase.mp hfB).2,hfC,hfD⟩)⟩) hJoin)
  · have heF : e ∈ F := (mem_union.mp he).resolve_right (fun hk => by
      obtain ⟨C,hC,hI⟩ := G.openConnector_piece h hk
      exact used ⟨C,hC,(mem_filter.mp hI).2.1⟩)
    let D := G.component F (G.ends e).1
    have hD : D ∈ G.components F := (G.mem_components_iff _ _).mpr ⟨_,rfl⟩
    have hK0 (f : E G) (hf : f ∈ K) : (G.ends f).1 ∉ D ∧ (G.ends f).2 ∉ D := by
      obtain ⟨C,hC,hI⟩ := G.openConnector_piece h hf
      have hComp := (mem_filter.mp (mem_filter.mp hC).1).1
      have hReg := G.used_piece_region h hComp (mem_filter.mp hC).2
      have hup {v : V G} (hv : v ∈ C) (hV : v ∈ D) : False := by
        have hSub := (mem_filter.mp (G.used_piece_child h hComp hReg hv)).2
        rw [G.component_eq_of_mem hD hV] at hSub
        exact used ⟨C,hC,hSub ((G.mem_component_iff _ _ _).mpr (G.joined_refl _ _))⟩
      exact ⟨hup (mem_filter.mp hI).2.1,hup (mem_filter.mp hI).2.2⟩
    have hFlat : G.cut (B.erase e) D = ∅ := by
      apply (G.cut_eq_empty_iff _ _).mpr
      intro f hf
      rcases mem_union.mp (mem_erase.mp hf).2 with hfF | hfK
      · exact G.componentEnds hD hfF
      · exact iff_of_false (hK0 _ hfK).1 (hK0 _ hfK).2
    have hI : G.internal (B.erase e) D ⊆ F.erase e := by
      intro f hf
      obtain ⟨hfB,hfD,_⟩ := mem_filter.mp hf
      obtain ⟨hn,hfB⟩ := mem_erase.mp hfB
      exact mem_erase.mpr ⟨hn,(mem_union.mp hfB).resolve_right (fun h => (hK0 _ h).1 hfD)⟩
    have hEnds : (G.ends e).1 ∈ D ∧ (G.ends e).2 ∈ D :=
      ⟨(G.mem_component_iff _ _ _).mpr (G.joined_refl _ _),(G.mem_component_iff _ _ _).mpr (G.joined_of_mem heF)⟩
    exact (h.1 e heF).2 (G.joined_mono hI ((G.joined_restrict_flat hFlat hEnds.1 hEnds.2).mpr hj))

theorem local_deferrals_join_open {F X R J H : Edges G} (h : G.chainPurchase F X R J H)
    {e : E G} (he : e ∈ G.localDeferrals F X H) :
    G.joined (F ∪ G.openConnectors (F \ R) J) (G.ends e).1 (G.ends e).2 := by
  obtain ⟨C,hC,heC⟩ := h.2.2.2 e he
  obtain ⟨_,hu,hv⟩ := mem_filter.mp heC
  have hSub : G.internal ((F \ R) ∪ J) C ⊆ F ∪ G.openConnectors (F \ R) J := by
    rw [G.internal_union]
    exact union_subset (((filter_subset _ _).trans sdiff_subset).trans subset_union_left)
      ((subset_biUnion_of_mem (G.internal J) hC).trans subset_union_right)
  exact G.joined_mono hSub (G.working_piece_joined (mem_filter.mp hC).1 hu hv)

theorem same_bank_open_connector {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    {C : Shore G} (hC : C ∈ G.openPieces (F \ R) J) {e j : E G} (he : e ∈ G.internal X C) (hj : j ∈ J)
    (hBank : G.sameLocalBank F e j) : j ∈ G.openConnectors (F \ R) J := by
  have hUsed := G.open_piece_used_of_label h hC he
  have hComp := (mem_filter.mp hC).1
  have hReg := G.used_piece_region h hComp (mem_filter.mp hUsed).2
  have hCovers {u : V G} (hu : u ∈ C) : G.component F u ⊆ C :=
    (mem_filter.mp (G.used_piece_child h hComp hReg hu)).2
  have hjX := (mem_filter.mp (h.2.2.2.2.2.2.1 hj)).1
  have hB := (G.sameLocalBank_iff_endpoints (h.2.1 _ (mem_filter.mp he).1) (h.2.1 _ hjX)).mp hBank
  have hl := hCovers (mem_filter.mp he).2.1
  have hr := hCovers (mem_filter.mp he).2.2
  change G.bankEndpoint F e false ⊆ C at hl
  change G.bankEndpoint F e true ⊆ C at hr
  refine mem_biUnion.mpr ⟨C,hC,mem_filter.mpr ⟨hj,?_⟩⟩
  have hL : (G.ends j).1 ∈ G.bankEndpoint F j false := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hR : (G.ends j).2 ∈ G.bankEndpoint F j true := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  rcases hB with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨hl ((h₁.symm ▸ hL)),hr ((h₂.symm ▸ hR))⟩
  · exact ⟨hr ((h₂.symm ▸ hL)),hl ((h₁.symm ▸ hR))⟩

theorem localDeferrals_antitone {F X H K : Edges G} (h : H ⊆ K) :
    G.localDeferrals F X K ⊆ G.localDeferrals F X H := by
  intro e he
  obtain ⟨he',hp⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp he').1,fun he => (mem_sdiff.mp he').2 (h he)⟩,
    fun ht => hp (G.robust_mono (union_subset_union Subset.rfl h) ht)⟩

theorem chainPurchase_mono {F X R J H K : Edges G} (h : G.chainPurchase F X R J H) (hHK : H ⊆ K)
    (hK : K ⊆ X) : G.chainPurchase F X R J K := by
  have hNK : F ∪ H ⊆ F ∪ K := union_subset_union Subset.rfl hHK
  have hSet (S : Edges G) : S \ K ⊆ S \ H := sdiff_subset_sdiff_right _ hHK
  exact ⟨hK,fun j hj => G.robust_mono hNK (h.2.1 j (hSet J hj)),
    fun e he => G.joined_mono hNK (h.2.2.1 e (hSet X he)),fun e he => h.2.2.2 e (G.localDeferrals_antitone hHK he)⟩

theorem used_piece_child_connectors {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    {C D : Shore G} (hC : C ∈ G.components ((F \ R) ∪ J)) (hUsed : (G.internal J C).Nonempty)
    (hD : D ∈ G.pieceChildren F C) : (G.cut J D).Nonempty := by
  by_contra hn
  obtain ⟨hComp,hSub⟩ := mem_filter.mp hD
  obtain ⟨u,hu⟩ := G.components_nonempty _ hComp
  have hF : G.cut F D = ∅ := by
    obtain ⟨q,rfl⟩ := (G.mem_components_iff _ _).mp hComp
    exact G.cut_component F q
  have hP := subset_empty.mp ((G.cut_mono (sdiff_subset (s := F) (t := R)) _).trans_eq hF)
  have hCut : G.cut ((F \ R) ∪ J) D = ∅ := by rw [G.cut_union,hP,not_nonempty_iff_eq_empty.mp hn,union_empty]
  have hSame : C ⊆ D := fun v hv =>
    ((G.joined_iff _ _ _).mp (G.joined_in_component hC (hSub hu) hv) D hCut).mp hu
  obtain ⟨e,he⟩ := hUsed
  have hE := mem_filter.mp he
  exact h.2.1 e (mem_filter.mp (h.2.2.2.2.2.2.1 hE.1)).1
    (G.joined_in_component hComp (hSame hE.2.1) (hSame hE.2.2))

theorem used_piece_child_cut_eq {F X R J : Edges G} {U : Finset (Shore G)} (_ : G.provisional F X R J U)
    {C D : Shore G} (hC : C ∈ G.usedOpenPieces (F \ R) J) (hD : D ∈ G.pieceChildren F C) :
    G.cut (G.openConnectors (F \ R) J) D = G.cut J D := by
  apply Subset.antisymm (G.cut_mono (G.openConnectors_subset _ _) _)
  intro j hj
  obtain ⟨hjJ,hjCross⟩ := (G.mem_cut_iff _ _ _).mp hj
  have hD' := (mem_filter.mp hD).2
  have hOpen := (mem_filter.mp hC).1
  have hComp := (mem_filter.mp hOpen).1
  have he : j ∈ (F \ R) ∪ J := mem_union_right _ hjJ
  have hEnds := G.componentEnds hComp he
  have hSub : (G.ends j).1 ∈ C ∧ (G.ends j).2 ∈ C := by
    by_cases hL : (G.ends j).1 ∈ D
    · exact ⟨hD' hL,hEnds.mp (hD' hL)⟩
    · have hR : (G.ends j).2 ∈ D := by by_contra hn; exact hjCross (iff_of_false hL hn)
      exact ⟨hEnds.mpr (hD' hR),hD' hR⟩
  exact (G.mem_cut_iff _ _ _).mpr ⟨mem_biUnion.mpr ⟨C,hOpen,mem_filter.mpr ⟨hjJ,hSub⟩⟩,hjCross⟩

end WeightedECSS.Graph
