module

public import Solution.Paths.LocalChainPurchase
public import Solution.Paths.PieceAccounting
public import Solution.Graph.ShoreEncoding
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.ForestPaths
import Mathlib.Tactic

/-! The restriction to an open piece preserves its physical labels and its unsplit children. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem internal_supported (A : Edges G) (C : Shore G) : G.internal A C ⊆ G.internal univ C :=
  filter_subset_filter _ (subset_univ _)

theorem provisional_connectors_subset {F X R J : Edges G} {U : Finset (Shore G)}
    (h : G.provisional F X R J U) : J ⊆ X :=
  fun _ hf => (mem_filter.mp (h.2.2.2.2.2.2.1 hf)).1

theorem provisional_disjoint {F X R J : Edges G} {U : Finset (Shore G)}
    (h : G.provisional F X R J U) : Disjoint F J :=
  disjoint_left.mpr fun f hf hj => h.2.1 f (G.provisional_connectors_subset h hj) (G.joined_of_mem hf)

theorem open_piece_inputs {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    {C : Shore G} (hC : C ∈ G.usedOpenPieces (F \ R) J) (hn : 0 < C.card) :
    let N := G.shoreGraph C hn
    let P := G.internal (F \ R) C
    let K := G.internal J C
    N.tree (P ∪ K) ∧ N.paths (P ∪ K) ∧ Disjoint P K ∧ (N.components P).card = (G.pieceChildren F C).card := by
  let N := G.shoreGraph C hn
  let P := G.internal (F \ R) C
  let K := G.internal J C
  let W := G.internal ((F \ R) ∪ J) C
  obtain ⟨ho,hu⟩ := mem_filter.mp hC
  obtain ⟨hc,hf⟩ := mem_filter.mp ho
  have heq : W = P ∪ K := G.internal_union _ _ _
  have hp := G.used_piece_sizes h hc hu
  have hP : G.paths W ∧ K.card+1 = (G.pieceChildren F C).card := by
    rcases hp with hp | hb
    · exact hp
    · have hsize := G.open_piece_forest_card hc hf
      have hb' : (G.internal J C).card = (G.pieceChildren F C).card := hb.2.1
      have hin := G.used_piece_old_count h hc hu
      have hd : Disjoint P K := (G.provisional_disjoint h).mono
        (fun _ f => (mem_sdiff.mp (mem_filter.mp f).1).1) (filter_subset _ _)
      have hs : W.card = P.card+K.card := by rw [heq,card_union_of_disjoint hd]
      change P.card + (G.pieceChildren F C).card = C.card at hin
      change W.card + 1 = C.card at hsize
      change K.card = (G.pieceChildren F C).card at hb'
      omega
  have hd : Disjoint P K := (G.provisional_disjoint h).mono
    (fun _ f => (mem_sdiff.mp (mem_filter.mp f).1).1) (filter_subset _ _)
  have ht := G.shoreGraph_tree C hn (G.internal_supported _ _) hf
    (fun _ ha _ hb => G.working_piece_joined hc ha hb)
  have hpaths := G.shoreGraph_paths C hn (G.internal_supported _ _) hP.1
  change N.tree W at ht
  change N.paths W at hpaths
  rw [heq] at ht hpaths
  have hk := N.connectorCount ht hd hn
  have hm : 0 < (N.components P).card := card_pos.mpr
    ⟨N.component P ⟨0,hn⟩,(N.mem_components_iff _ _).mpr ⟨⟨0,hn⟩,rfl⟩⟩
  have heq : (N.components P).card = K.card+1 := by omega
  exact ⟨ht,hpaths,hd,heq.trans hP.2⟩

theorem degree_on_used_piece {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    {C : Shore G} (hC : C ∈ G.components ((F \ R) ∪ J)) (huse : (G.internal J C).Nonempty)
    {v : V G} (hv : v ∈ C) : G.degree (G.internal (F \ R) C) v = G.degree F v := by
  rw [(G.used_piece_partition h hC huse).2.2, degree,degree]
  congr 1
  apply Subset.antisymm (G.cut_mono (filter_subset _ _) _)
  intro f hf
  obtain ⟨hfF,hcross⟩ := (G.mem_cut_iff F {v} f).mp hf
  have hsub := (mem_filter.mp (G.used_piece_child h hC (G.used_piece_region h hC huse) hv)).2
  have hu : (G.ends f).1 = v ∨ (G.ends f).2 = v := by
    simpa only [mem_singleton] using (show (G.ends f).1 ∈ ({v} : Shore G) ∨ (G.ends f).2 ∈ ({v} : Shore G) from by tauto)
  have hF := G.joined_of_mem hfF
  have hEnds : (G.ends f).1 ∈ G.component F v ∧ (G.ends f).2 ∈ G.component F v := by
    simp only [G.mem_component_iff]
    rcases hu with hu | hu
    · exact ⟨hu.symm ▸ G.joined_refl F v,hu ▸ hF⟩
    · exact ⟨hu ▸ G.joined_symm hF,hu.symm ▸ G.joined_refl F v⟩
  exact (G.mem_cut_iff (G.internal F C) {v} f).mpr ⟨mem_filter.mpr ⟨hfF,hsub hEnds.1,hsub hEnds.2⟩,hcross⟩

theorem short_in_open_piece_consecutive {F X R J : Edges G} {U : Finset (Shore G)}
    (h : G.provisional F X R J U) {C : Shore G} (ho : C ∈ G.openPieces (F \ R) J)
    {e : E G} (he : e ∈ G.internal X C)
    (hs : (G.route (G.internal ((F \ R) ∪ J) C) e ∩ G.internal J C).card < 2) :
    G.consecutive F J e := by
  let T := G.internal ((F \ R) ∪ J) C
  have hsub : T ⊆ F ∪ J := fun _ f => (mem_union.mp (mem_filter.mp f).1).elim
    (fun hf => mem_union_left _ (mem_sdiff.mp hf).1) (mem_union_right _)
  have heq : G.route T e ∩ G.internal J C = G.route T e ∩ J := by
    ext f
    constructor
    · intro hf
      obtain ⟨hp,hj⟩ := mem_inter.mp hf
      exact mem_inter.mpr ⟨hp,(mem_filter.mp hj).1⟩
    · intro hf
      obtain ⟨hp,hj⟩ := mem_inter.mp hf
      exact mem_inter.mpr ⟨hp,mem_filter.mpr ⟨hj,(mem_filter.mp (G.path_subset _ _ _ hp)).2⟩⟩
  change (G.route T e ∩ G.internal J C).card < 2 at hs
  rw [heq] at hs
  have hj := G.working_piece_joined (mem_filter.mp ho).1 (mem_filter.mp he).2.1 (mem_filter.mp he).2.2
  exact G.consecutive_of_short_route (mem_filter.mp ho).2 hsub hj (h.2.1 e (mem_filter.mp he).1) hs

theorem open_piece_used_of_label {F X R J : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    {C : Shore G} (ho : C ∈ G.openPieces (F \ R) J) {e : E G} (he : e ∈ G.internal X C) :
    C ∈ G.usedOpenPieces (F \ R) J := by
  refine mem_filter.mpr ⟨ho,?_⟩
  by_contra hn
  have hJ : G.internal J C = ∅ := not_nonempty_iff_eq_empty.mp hn
  obtain ⟨heX,hu,hv⟩ := mem_filter.mp he
  have hj := G.working_piece_joined (mem_filter.mp ho).1 hu hv
  rw [G.internal_union,hJ,union_empty] at hj
  exact h.2.1 e heX (G.joined_mono (fun _ f => (mem_sdiff.mp (mem_filter.mp f).1).1) hj)

end WeightedECSS.Graph
