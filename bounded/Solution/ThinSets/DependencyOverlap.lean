module

public import Model
public import Solution.ThinSets.DependencyCovers
import Solution.Graph.AncestorPaths
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.RootedSegments
import Solution.ThinSets.DependencyOrder

/-! A dependency arc cannot skip a shadow that contains its destination apex. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.DependencyCovers

open Graph
variable {G : Graph} {T : Edges G} {r : V G} {U W : Finset (Edges G)} (D : DependencyCovers G T r U W)

lemma apex_on_cover_ray (hT : G.tree T) {u P : Edges G} (hu : u ∈ U) (hP : P ∈ D.cover u) :
    G.path T r (D.apex P) ⊆ G.path T r (D.head u) := by
  obtain ⟨a,b,heq,hA⟩ := D.apex_spec P (D.cover_subset u hu hP)
  have he : D.privateEdge u P ∈ G.path T a b :=
    Eq.mp (congrArg (fun A : Edges G => D.privateEdge u P ∈ A) heq) (D.private_spec u hu P hP).2.1
  obtain ⟨z,hz,hzr,_⟩ := shadow_intersection_root_path G hT r a b (D.apex P) (D.head u) hA
    ⟨D.privateEdge u P,mem_inter.mpr ⟨he,privateEdge_on_root_path D hT hu hP⟩⟩
  exact hz.trans hzr

private lemma edge_on_upward_cover (hT : G.tree T) {u : Edges G} (hu : u ∈ U)
    {e : E G} (he : e ∈ u) :
    e ∈ G.path T r (D.head u) ∧ G.rootDepth T r (D.top u) < G.rootEdgeDepth T r e := by
  have heq := (D.upward_path u hu).1.trans
    (path_eq_sdiff_of_root_subset G hT r _ _ (D.upward_path u hu).2)
  have h := mem_sdiff.mp (heq ▸ he)
  exact ⟨h.1,lt_of_not_ge (fun hl => h.2 ((root_edge_membership_of_depth G hT r (D.top u) (D.head u)
    (D.upward_path u hu).2 h.1).mpr hl))⟩

private lemma depth_private_edge_le_successor (hT : G.tree T) {u P Q : Edges G} (hu : u ∈ U)
    (hP : P ∈ D.cover u) (hQ : Q ∈ D.cover u)
    (hPQ : G.rootDepth T r (D.apex P) < G.rootDepth T r (D.apex Q))
    {e : E G} (heu : e ∈ u) (heP : e ∈ P) (heQ : e ∉ Q) :
    G.rootEdgeDepth T r e ≤ G.rootDepth T r (D.apex Q) := by
  have hn : P ≠ Q := fun h => (ne_of_lt hPQ) (congrArg (fun P => G.rootDepth T r (D.apex P)) h)
  have hf := D.private_spec u hu Q hQ
  have hap := D.apex_spec P (D.cover_subset u hu hP)
  have haq := D.apex_spec Q (D.cover_subset u hu hQ)
  have her := (edge_on_upward_cover D hT hu heu).1
  have hfr := (edge_on_upward_cover D hT hu hf.1).1
  have hne : G.rootEdgeDepth T r e ≠ G.rootEdgeDepth T r (D.privateEdge u Q) :=
    fun h => heQ ((root_edge_depth_injective G hT r (D.head u) her hfr h).symm ▸ hf.2.1)
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨hsub,hqr,hel,_⟩ := dependency_apex_order G hT r (D.head u) hap haq heP heQ her hf.2.1 hfr h
    exact ((root_interval_edges G hT r (D.apex P) (D.apex Q) (D.head u) hsub hqr her).mp hel).2
  · have h' := (dependency_apex_order G hT r (D.head u) haq hap hf.2.1
      (hf.2.2 P hP hn) hfr heP her h).2.2.2
    exact (not_lt_of_gt hPQ h').elim

/-- A different shadow with an incoming arc cannot overlap the apex skipped by another arc. -/
theorem arc_cannot_skip_overlapping_apex (hT : G.tree T) (hU : G.reference T r U)
    {u v P Q R S : Edges G} (h : D.arc u P Q) (hR : D.arc v S R) (hRQ : R ≠ Q)
    (hPR : G.rootDepth T r (D.apex P) < G.rootDepth T r (D.apex R))
    (hRdepth : G.rootDepth T r (D.apex R) ≤ G.rootDepth T r (D.apex Q))
    (hOverlap : G.onPath T R (D.apex Q)) : False := by
  classical
  obtain ⟨a,b,hpath,hapex⟩ := D.apex_spec R (D.cover_subset v hR.1 hR.2.2.1)
  have hpathn : (G.path T a b).Nonempty := hpath ▸ hOverlap.1
  have hGeo := (onPath_iff_lca_ancestor G hT r a b (D.apex R) (D.apex Q) hpathn hapex).mp (hpath ▸ hOverlap)
  have ⟨_,hqr,_⟩ := arc_private_edge D hT h
  have hrr := hGeo.1.trans hqr
  have htr := (D.upward_path u h.1).2
  by_cases hrt : G.path T r (D.apex R) ⊆ G.path T r (D.top u)
  · have hDepthP_first : ∀ L ∈ D.cover u, G.rootDepth T r (D.apex P) ≤ G.rootDepth T r (D.apex L) := by
      intro L hL
      by_contra hn
      have hLP := lt_of_not_ge hn
      have hp := D.private_spec u h.1 L hL
      have hne : L ≠ P := fun he => (ne_of_lt hLP) (congrArg (fun Z => G.rootDepth T r (D.apex Z)) he)
      have hle := depth_private_edge_le_successor D hT h.1 hL h.2.1 hLP hp.1 hp.2.1 (hp.2.2 P h.2.1 (Ne.symm hne))
      have hlt := (edge_on_upward_cover D hT h.1 hp.1).2
      exact not_lt_of_ge (card_le_card hrt) ((hlt.trans_le hle).trans hPR)
    have hothers (Z : Edges G) (hZ : Z ∈ (D.cover u).erase P) :
        G.path T r (D.apex R) ⊆ G.path T r (D.apex Z) := by
      have ⟨hne,hZ⟩ := mem_erase.mp hZ
      have hlt : G.rootDepth T r (D.apex P) < G.rootDepth T r (D.apex Z) :=
        lt_of_le_of_ne (hDepthP_first Z hZ) (fun he => hne (apex_depth_injective D hT h.1 h.2.1 hZ he).symm)
      have hle : G.rootDepth T r (D.apex Q) ≤ G.rootDepth T r (D.apex Z) :=
        le_of_not_gt (fun hl => h.2.2.2.2 Z hZ ⟨hlt,hl⟩)
      exact root_subset_of_depth_le G hT r _ _ (D.head u) hrr (apex_on_cover_ray D hT h.1 hZ) (hRdepth.trans hle)
    have htq : G.path T r (D.top u) ⊆ G.path T r (D.apex Q) := by
      have he := D.private_spec u h.1 P h.2.1
      have hPneQ : P ≠ Q := fun he => (ne_of_lt h.2.2.2.1) (congrArg (fun Z => G.rootDepth T r (D.apex Z)) he)
      have hd := depth_private_edge_le_successor D hT h.1 h.2.1 h.2.2.1 h.2.2.2.1
        he.1 he.2.1 (he.2.2 Q h.2.2.1 (Ne.symm hPneQ))
      have hTop := (edge_on_upward_cover D hT h.1 he.1).2
      exact root_subset_of_depth_le G hT r _ _ (D.head u) htr hqr (hTop.le.trans hd)
    have hTopIn : G.onPath T R (D.top u) := hpath.symm ▸
      (onPath_iff_lca_ancestor G hT r a b (D.apex R) (D.top u) hpathn hapex).mpr
        ⟨hrt,hGeo.2.elim (fun h => Or.inl (htq.trans h)) (fun h => Or.inr (htq.trans h))⟩
    have hSegment : G.path T (D.top u) (D.apex Q) ⊆ R := by
      have ht := onPath_joined G hT.1 (hT.2 a b) (hpath ▸ hTopIn)
      have hq := onPath_joined G hT.1 (hT.2 a b) (hpath ▸ hOverlap)
      exact hpath.symm ▸ path_subset_of_joined G (path_subset G T a b) (joined_trans G (joined_symm G ht) hq)
    let F := insert R ((D.cover u).erase P)
    have hF : F ⊆ W := insert_subset (D.cover_subset v hR.1 hR.2.2.1)
      ((erase_subset _ _).trans (D.cover_subset u h.1))
    have hFabove (Z : Edges G) (hZ : Z ∈ F) : G.path T r (D.apex R) ⊆ G.path T r (D.apex Z) := by
      rcases mem_insert.mp hZ with h | h
      · exact h.symm ▸ Subset.rfl
      · exact hothers Z h
    have hCov : u ⊆ F.biUnion id := by
      intro e heu
      by_cases hkept : ∃ Z ∈ (D.cover u).erase P, e ∈ Z
      · obtain ⟨Z,hZ,heZ⟩ := hkept
        exact mem_biUnion.mpr ⟨Z,mem_insert_of_mem hZ,heZ⟩
      obtain ⟨Z,hZ,heZ⟩ := mem_biUnion.mp (D.cover_path u h.1 heu)
      have hZP : Z = P := by
        by_contra hn
        exact hkept ⟨Z,mem_erase.mpr ⟨hn,hZ⟩,heZ⟩
      subst Z
      have hQneP : Q ≠ P := fun he => (ne_of_gt h.2.2.2.1) (congrArg (fun Z => G.rootDepth T r (D.apex Z)) he)
      have heQ : e ∉ Q := fun he => hkept ⟨Q,mem_erase.mpr ⟨hQneP,h.2.2.1⟩,he⟩
      have hDepth := depth_private_edge_le_successor D hT h.1 h.2.1 h.2.2.1 h.2.2.2.1 heu heZ heQ
      have ⟨her,hLow⟩ := edge_on_upward_cover D hT h.1 heu
      have hOn := (root_interval_edges G hT r (D.top u) (D.apex Q) (D.head u) htq hqr her).mpr ⟨hLow,hDepth⟩
      exact mem_biUnion.mpr ⟨R,mem_insert_self _ _,hSegment hOn⟩
    have hThresh := D.threshold_maximal u h.1 (D.apex R) hrt ⟨F,hF,hFabove,hCov⟩
    have hBack : G.rootDepth T r (D.threshold u) ≤ G.rootDepth T r (D.apex P) :=
      card_le_card (D.cover_below_threshold u h.1 P h.2.1)
    exact not_le_of_gt hPR (hThresh.trans hBack)
  · have hTop : G.rootDepth T r (D.top u) < G.rootDepth T r (D.apex R) := by
      have htr' := (rooted_paths_comparable G hT r (D.apex R) (D.top u) (D.head u) hrr htr).resolve_left hrt
      exact lt_of_le_of_ne (card_le_card htr') (fun heq =>
        hrt (root_subset_of_depth_le G hT r _ _ (D.head u) hrr htr heq.ge))
    have hne : r ≠ D.apex R := by
      intro he
      have hz : G.rootDepth T r (D.apex R) = 0 := by rw [← he]; simp [rootDepth,path_self G]
      exact (Nat.not_lt_zero _) (hPR.trans_eq hz)
    obtain ⟨e,he,heDepth⟩ := exists_last_root_edge G hT r (D.apex R) hne
    have heU : e ∈ u := by
      have her := hrr he
      have hep := (root_interval_edges G hT r (D.top u) (D.head u) (D.head u) htr Subset.rfl her).mpr
        ⟨heDepth ▸ hTop,(root_edge_membership_of_depth G hT r (D.head u) (D.head u) Subset.rfl her).mp her⟩
      exact (D.upward_path u h.1).1.symm ▸ hep
    have heV := arc_entering_edge D hT hR e he heDepth
    have hue : u = v := by
      by_contra hn
      exact disjoint_left.mp (hU.2.2 u h.1 v hR.1 hn) heU heV
    subst v
    have hlt := lt_of_le_of_ne hRdepth (fun heq => hRQ (apex_depth_injective D hT h.1 hR.2.2.1 h.2.2.1 heq))
    exact h.2.2.2.2 R hR.2.2.1 ⟨hPR,hlt⟩

end BoundedWeights.DependencyCovers
