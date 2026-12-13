module

public import Solution.Paths.WorkingPurchase
import Solution.Graph.Connectivity
import Solution.Graph.CutSums
import Solution.Graph.RobustConnectivity
import Mathlib.Tactic

/-! A surviving bridge can only defer nonterminal long labels below the scan threshold. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem ordinary_open_deferrals {F X R J K : Edges G} {U : Finset (Shore G)}
    (h : G.provisional F X R J U) (hp : G.chainPurchase F X R J K)
    (hL : ∀ C ∈ G.usedOpenPieces (F \ R) J, ∀ e ∈ G.pieceLong (F \ R) J X C, G.protectedLabel (F ∪ K) e) :
    ∀ e ∈ G.localDeferrals F X K, G.consecutive F J e := by
  intro e he
  obtain ⟨C,hC,heX⟩ := hp.2.2.2 e he
  have hc := G.open_piece_used_of_label h hC heX
  have hno := (mem_filter.mp he).2
  have hshort : (G.route (G.internal ((F \ R) ∪ J) C) e ∩ G.internal J C).card < 2 := by
    by_contra! hlong
    exact hno (hL C hc e (mem_filter.mpr ⟨heX,hlong⟩))
  exact G.short_in_open_piece_consecutive h hC heX hshort

private theorem induced_cut_nonempty {F X R J : Edges G} {C S : Shore G}
    (hC : C ∈ G.openPieces (F \ R) J) {e : E G} (he : e ∈ G.internal X C)
    (hs : ¬ ((G.ends e).1 ∈ S ↔ (G.ends e).2 ∈ S)) :
    (G.cut (G.internal ((F \ R) ∪ J) C) S).Nonempty := by
  obtain ⟨_,hu,hv⟩ := mem_filter.mp he
  have hJ := G.working_piece_joined (mem_filter.mp hC).1 hu hv
  by_contra hempty
  exact hs ((G.joined_iff _ _ _).mp hJ S (not_nonempty_iff_eq_empty.mp hempty))

theorem saving_open_deferrals {F X R J K : Edges G} {U : Finset (Shore G)} {g : Guide G}
    (h : G.provisional F X R J U) (hy : ∀ e ∈ X, 0 ≤ realPoint g e) (hp : G.chainPurchase F X R J K)
    (H A B : Shore G → Edges G)
    (hP : ∀ C ∈ G.usedOpenPieces (F \ R) J, PieceGuarantees G g F (F \ R) J X C (H C) (A C) (B C))
    (hA : ∀ C ∈ G.usedOpenPieces (F \ R) J, A C ⊆ K) (hB : ∀ C ∈ G.usedOpenPieces (F \ R) J, B C ⊆ K) :
    ∀ S, (G.cut (F ∪ K) S).card = 1 →
      let D := G.openCrossings F X J K S
      D.Nonempty → (G.cut ((F \ R) ∪ J) S).card = 1 ∧ G.mass (realPoint g) D < tinyT := by
  intro S hs D hD
  let T := (F \ R) ∪ J
  obtain ⟨f,hf⟩ := card_eq_one.mp hs
  have hcut : G.cut T S ⊆ {f} := hf ▸ G.working_cut_subset hp hs
  have hlabels (e : E G) (he : e ∈ D) :
      ∃ C ∈ G.usedOpenPieces (F \ R) J, e ∈ G.cut (G.pieceNonterminal F (F \ R) J X C) S ∧
        G.cut (G.internal T C) S = {f} := by
    obtain ⟨heCut,heNo⟩ := mem_filter.mp he
    obtain ⟨heDef,heCross⟩ := (G.mem_cut_iff _ _ _).mp heCut
    obtain ⟨C,hC,heX⟩ := hp.2.2.2 e heDef
    have hc := G.open_piece_used_of_label h hC heX
    have hpos : 2 ≤ (G.route (G.internal T C) e ∩ G.internal J C).card := by
      by_contra! hshort
      exact heNo (G.short_in_open_piece_consecutive h hC heX hshort)
    have hlong : e ∈ G.pieceLong (F \ R) J X C := mem_filter.mpr ⟨heX,hpos⟩
    have hNT : ¬ G.localTerminals F e := by
      intro ht
      have hb := (hP C hc).saving_protected e (mem_union_left _ (mem_filter.mpr ⟨hlong,ht⟩))
      exact (mem_filter.mp heDef).2 (G.robust_mono
        (union_subset (fun _ hf => mem_union_left _ (mem_sdiff.mp (mem_filter.mp hf).1).1)
          (fun _ hf => mem_union_right _ (hA C hc hf))) hb)
    have hfC : G.cut (G.internal T C) S = {f} := by
      have hsub := (G.cut_mono (filter_subset _ _) S : G.cut (G.internal T C) S ⊆ G.cut T S).trans hcut
      obtain ⟨a,ha⟩ := G.induced_cut_nonempty hC heX heCross
      have hea := mem_singleton.mp (hsub ha)
      exact Subset.antisymm hsub (singleton_subset_iff.mpr (hea ▸ ha))
    exact ⟨C,hc,(G.mem_cut_iff _ _ _).mpr ⟨mem_filter.mpr ⟨hlong,hNT⟩,heCross⟩,hfC⟩
  obtain ⟨e,he⟩ := hD
  obtain ⟨C,hC,_,hfC⟩ := hlabels e he
  have hfT : G.cut T S = {f} := by
    apply Subset.antisymm hcut
    rw [← hfC]
    exact G.cut_mono (filter_subset _ _) _
  refine ⟨by rw [hfT,card_singleton],?_⟩
  have hsub : D ⊆ G.cut (G.pieceNonterminal F (F \ R) J X C) S := by
    intro a ha
    obtain ⟨C',hC',ha,hfC'⟩ := hlabels a ha
    have hC'' := (mem_filter.mp (mem_filter.mp hC').1).1
    have hComp := (mem_filter.mp (mem_filter.mp hC).1).1
    have hMem (W : Shore G) (heq : G.cut (G.internal T W) S = {f}) : (G.ends f).1 ∈ W :=
      (mem_filter.mp ((G.mem_cut_iff _ _ _).mp (heq ▸ mem_singleton_self f)).1).2.1
    have hEq : C' = C := by
      by_contra hn
      exact disjoint_left.mp (G.components_disjoint T C' hC'' C hComp hn) (hMem C' hfC') (hMem C hfC)
    exact hEq ▸ ha
  have hmass : G.mass (realPoint g) D ≤ G.mass (realPoint g) (G.cut (G.pieceNonterminal F (F \ R) J X C) S) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun e he _ => hy e
      (mem_filter.mp (mem_filter.mp (mem_filter.mp ((G.mem_cut_iff _ _ _).mp he).1).1).1).1)
  by_contra! hlarge
  obtain ⟨a,ha,hne⟩ := (hP C hC).heavy_cover S f hfC (hlarge.trans hmass)
  have he := (G.mem_cut_iff _ _ _).mp ha
  have ha : a ∈ G.cut (F ∪ K) S := (G.mem_cut_iff _ _ _).mpr ⟨mem_union_right _ (hB C hC he.1),he.2⟩
  exact hne (mem_singleton.mp (hf ▸ ha))

end WeightedECSS.Graph
