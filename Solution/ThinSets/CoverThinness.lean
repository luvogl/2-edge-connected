module

public import Model
public import Solution.ThinSets.DependencyCovers
import Solution.Graph.AncestorPaths
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.RootedSegments
import Solution.ThinSets.DependencyOverlap

/-! A minimal covering family contains at most two shadows through a vertex. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.DependencyCovers

open Graph
variable {G : Graph} {T : Edges G} {r : V G} {U W : Finset (Edges G)} (D : DependencyCovers G T r U W)

private lemma projected_cover_interval (hT : G.tree T) {u P : Edges G} (hu : u ∈ U) (hP : P ∈ D.cover u)
    {w p : V G} (hw : G.onPath T P w) (hp : G.path T r p = G.path T r w ∩ G.path T r (D.head u)) :
    ∃ z, G.rootDepth T r (D.apex P) ≤ G.rootDepth T r p ∧ G.rootDepth T r p ≤ G.rootDepth T r z ∧
      ∀ e ∈ G.path T r (D.head u), e ∈ P ↔
        G.rootDepth T r (D.apex P) < G.rootEdgeDepth T r e ∧ G.rootEdgeDepth T r e ≤ G.rootDepth T r z := by
  obtain ⟨a,b,heq,hapex⟩ := D.apex_spec P (D.cover_subset u hu hP)
  have he : D.privateEdge u P ∈ G.path T a b :=
    Eq.mp (congrArg (fun A : Edges G => D.privateEdge u P ∈ A) heq) (D.private_spec u hu P hP).2.1
  obtain ⟨z,hz,hzr,hform⟩ := shadow_intersection_root_path G hT r a b (D.apex P) (D.head u) hapex
    ⟨_,mem_inter.mpr ⟨he,privateEdge_on_root_path D hT hu hP⟩⟩
  have hapr := hz.trans hzr
  have hPshape := onPath_iff_lca_ancestor G hT r a b (D.apex P) w (heq ▸ hw.1) hapex
  have ⟨hapw,hwb⟩ := hPshape.mp (heq ▸ hw)
  have happ : G.path T r (D.apex P) ⊆ G.path T r p := hp.symm ▸ subset_inter hapw hapr
  have hpw : G.path T r p ⊆ G.path T r w := hp.symm ▸ inter_subset_left
  have hpr : G.path T r p ⊆ G.path T r (D.head u) := hp.symm ▸ inter_subset_right
  have hsubFirst : G.path T (D.apex P) p ⊆ G.path T a b := by
    have hsplit := (path_lca_split G hT r a b (D.apex P) hapex).1
    have hau : G.path T r (D.apex P) ⊆ G.path T r a := hapex.symm ▸ inter_subset_left
    have hav : G.path T r (D.apex P) ⊆ G.path T r b := hapex.symm ▸ inter_subset_right
    rw [path_eq_sdiff_of_root_subset G hT r (D.apex P) p happ,hsplit,
      path_eq_sdiff_of_root_subset G hT r (D.apex P) a hau,
      path_eq_sdiff_of_root_subset G hT r (D.apex P) b hav]
    rcases hwb with h | h
    · exact (sdiff_subset_sdiff (hpw.trans h) Subset.rfl).trans subset_union_left
    · exact (sdiff_subset_sdiff (hpw.trans h) Subset.rfl).trans subset_union_right
  have hsubSecond : G.path T (D.apex P) p ⊆ G.path T r (D.head u) := by
    rw [path_eq_sdiff_of_root_subset G hT r _ _ happ]
    exact sdiff_subset.trans hpr
  have hSub : G.path T (D.apex P) p ⊆ G.path T (D.apex P) z :=
    hform ▸ subset_inter hsubFirst hsubSecond
  rw [path_eq_sdiff_of_root_subset G hT r _ _ happ,path_eq_sdiff_of_root_subset G hT r _ _ hz] at hSub
  have hpz : G.path T r p ⊆ G.path T r z := fun e he => by
    by_cases ha : e ∈ G.path T r (D.apex P)
    · exact hz ha
    · exact (mem_sdiff.mp (hSub (mem_sdiff.mpr ⟨he,ha⟩))).1
  refine ⟨z,card_le_card happ,card_le_card hpz,fun e he => ?_⟩
  have hInt : e ∈ G.path T a b ↔ e ∈ G.path T a b ∩ G.path T r (D.head u) :=
    ⟨fun h => mem_inter.mpr ⟨h,he⟩,fun h => (mem_inter.mp h).1⟩
  rw [hform] at hInt
  exact (Iff.of_eq (congrArg (fun S : Edges G => e ∈ S) heq)).trans
    (hInt.trans (root_interval_edges G hT r (D.apex P) z (D.head u) hz hzr he))

private lemma three_ordered_shadows_impossible (hT : G.tree T) {u P Q R : Edges G} (hu : u ∈ U)
    (hP : P ∈ D.cover u) (hQ : Q ∈ D.cover u) (hR : R ∈ D.cover u)
    (hPQ : G.rootDepth T r (D.apex P) < G.rootDepth T r (D.apex Q))
    (hQR : G.rootDepth T r (D.apex Q) < G.rootDepth T r (D.apex R))
    {w : V G} (hPw : G.onPath T P w) (_hQw : G.onPath T Q w) (hRw : G.onPath T R w) : False := by
  obtain ⟨p,hp⟩ := common_root_path G hT r w (D.head u)
  obtain ⟨a,_,hpa,hIntP⟩ := projected_cover_interval D hT hu hP hPw hp
  obtain ⟨c,hRc,_,hIntR⟩ := projected_cover_interval D hT hu hR hRw hp
  have hPQne : P ≠ Q := fun h => (ne_of_lt hPQ) (congrArg (fun P => G.rootDepth T r (D.apex P)) h)
  have hQRne : Q ≠ R := fun h => (ne_of_lt hQR) (congrArg (fun P => G.rootDepth T r (D.apex P)) h)
  have h₁ := (privateEdge_order D hT hu hP hQ hPQne).mpr hPQ
  have h₂ := (privateEdge_order D hT hu hQ hR hQRne).mpr hQR
  have heP := (private_spec D u hu P hP).2.1
  have heR := (private_spec D u hu R hR).2.1
  have hLow := ((hIntP _ (privateEdge_on_root_path D hT hu hP)).mp heP).1
  have hHigh := ((hIntR _ (privateEdge_on_root_path D hT hu hR)).mp heR).2
  have hr := privateEdge_on_root_path D hT hu hQ
  have hn := (private_spec D u hu Q hQ).2.2
  by_cases hq : G.rootEdgeDepth T r (D.privateEdge u Q) ≤ G.rootDepth T r p
  · exact hn P hP hPQne ((hIntP _ hr).mpr ⟨hLow.trans h₁,hq.trans hpa⟩)
  · exact hn R hR (Ne.symm hQRne) ((hIntR _ hr).mpr ⟨hRc.trans_lt (lt_of_not_ge hq),h₂.le.trans hHigh⟩)

theorem cover_two_thin (hT : G.tree T) {u : Edges G} (hu : u ∈ U) (hW : ∀ P ∈ W, G.shadow T P) :
    G.thin T 2 (D.cover u) := by
  classical
  refine ⟨fun P hP => hW P (D.cover_subset u hu hP),fun w => ?_⟩
  by_contra hn
  obtain ⟨P,hP,Q,hQ,R,hR,hPQ,hPR,hQR⟩ := two_lt_card.mp (lt_of_not_ge hn)
  obtain ⟨hP,hPw⟩ := mem_filter.mp hP
  obtain ⟨hQ,hQw⟩ := mem_filter.mp hQ
  obtain ⟨hR,hRw⟩ := mem_filter.mp hR
  let d (L : Edges G) := G.rootDepth T r (D.apex L)
  have hnePQ : d P ≠ d Q := fun h => hPQ (apex_depth_injective D hT hu hP hQ h)
  have hnePR : d P ≠ d R := fun h => hPR (apex_depth_injective D hT hu hP hR h)
  have hneQR : d Q ≠ d R := fun h => hQR (apex_depth_injective D hT hu hQ hR h)
  have H (a b c : Edges G) (ha : a ∈ D.cover u) (hb : b ∈ D.cover u) (hc : c ∈ D.cover u)
      (hab : d a < d b) (hbc : d b < d c) (hwa : G.onPath T a w) (hwb : G.onPath T b w) (hwc : G.onPath T c w) :
      False := three_ordered_shadows_impossible D hT hu ha hb hc hab hbc hwa hwb hwc
  by_cases hpq : d P < d Q <;> by_cases hpr : d P < d R <;> by_cases hqr : d Q < d R
  all_goals first
    | omega
    | exact H P Q R hP hQ hR (by omega) (by omega) hPw hQw hRw
    | exact H P R Q hP hR hQ (by omega) (by omega) hPw hRw hQw
    | exact H Q P R hQ hP hR (by omega) (by omega) hQw hPw hRw
    | exact H Q R P hQ hR hP (by omega) (by omega) hQw hRw hPw
    | exact H R P Q hR hP hQ (by omega) (by omega) hRw hPw hQw
    | exact H R Q P hR hQ hP (by omega) (by omega) hRw hQw hPw

end BoundedWeights.DependencyCovers
