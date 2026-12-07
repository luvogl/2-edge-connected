module

public import Model
public import Solution.Graph.RootedIntervals
import Solution.Graph.RootedSegments

/-! Order the shadows of a minimal cover by their uniquely covered edges. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

/-- The relative order of private edges forces a strict order of shadow apices. -/
theorem dependency_apex_order {T : Edges G} (hT : G.tree T) (r b : V G)
    {P Q : Edges G} {a c : V G} (hP : ∃ u v, P = G.path T u v ∧
      G.path T r a = G.path T r u ∩ G.path T r v)
    (hQ : ∃ u v, Q = G.path T u v ∧ G.path T r c = G.path T r u ∩ G.path T r v)
    {e f : E G} (he : e ∈ P) (heQ : e ∉ Q) (her : e ∈ G.path T r b)
    (hf : f ∈ Q) (hfr : f ∈ G.path T r b) (horder : G.rootEdgeDepth T r e < G.rootEdgeDepth T r f) :
    G.path T r a ⊆ G.path T r c ∧ G.path T r c ⊆ G.path T r b ∧
      e ∈ G.path T a c ∧ G.rootDepth T r a < G.rootDepth T r c := by
  obtain ⟨u,v,rfl,ha⟩ := hP
  obtain ⟨x,y,rfl,hc⟩ := hQ
  obtain ⟨s,has,hsb,hs⟩ := shadow_intersection_root_path G hT r u v a b ha ⟨e,mem_inter.mpr ⟨he,her⟩⟩
  obtain ⟨t,hct,htb,ht⟩ := shadow_intersection_root_path G hT r x y c b hc ⟨f,mem_inter.mpr ⟨hf,hfr⟩⟩
  have heLeg : e ∈ G.path T a s := hs ▸ mem_inter.mpr ⟨he,her⟩
  have hfLeg : f ∈ G.path T c t := ht ▸ mem_inter.mpr ⟨hf,hfr⟩
  have heDepth := ((root_interval_edges G hT r a s b has hsb her).mp heLeg).1
  have hfDepth := ((root_interval_edges G hT r c t b hct htb hfr).mp hfLeg).2
  have hey : G.rootEdgeDepth T r e ≤ G.rootDepth T r c := by
    by_contra hn
    have hel := (root_interval_edges G hT r c t b hct htb her).mpr
      ⟨lt_of_not_ge hn,horder.le.trans hfDepth⟩
    exact heQ (mem_inter.mp (ht.symm ▸ hel)).1
  have hac := root_subset_of_depth_le G hT r a c b (has.trans hsb) (hct.trans htb) (heDepth.le.trans hey)
  exact ⟨hac,hct.trans htb,(root_interval_edges G hT r a c b hac (hct.trans htb) her).mpr ⟨heDepth,hey⟩,
    heDepth.trans_le hey⟩

/-- Any consecutive pair of shadows in the private-edge order enters on an edge of the covered up-link. -/
lemma dependency_arc_enters_up_link {T : Edges G} (hT : G.tree T) (r top b c : V G)
    (hup : G.path T r top ⊆ G.path T r b) (hcb : G.path T r c ⊆ G.path T r b) {e : E G}
    (he : e ∈ G.path T top b) (hec : G.rootEdgeDepth T r e ≤ G.rootDepth T r c) :
    ∀ f ∈ G.path T r c, G.rootEdgeDepth T r f = G.rootDepth T r c → f ∈ G.path T top b := by
  intro f hf hfDepth
  have heB := (mem_sdiff.mp ((path_eq_sdiff_of_root_subset G hT r top b hup) ▸ he)).1
  have heL := ((root_interval_edges G hT r top b b hup Subset.rfl heB).mp he).1
  have hfB := hcb hf
  have hfMax := (root_edge_membership_of_depth G hT r b b Subset.rfl hfB).mp hfB
  exact (root_interval_edges G hT r top b b hup Subset.rfl hfB).mpr ⟨hfDepth ▸ heL.trans_le hec,hfMax⟩

end BoundedWeights
