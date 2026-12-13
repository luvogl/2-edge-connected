module

public import Solution.Banks.WalkMasks
public import Solution.Banks.PrunedBounds
import Solution.Banks.PathParity
import Solution.Graph.ForestPaths
import Solution.Graph.SpanningForest
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic

/-! Removing one seam from a selected cycle leaves a path through every cycle vertex. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Bank Finset
open scoped Sym2
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem simpleMask_walkLabels {A : Edges G} {u v : V G} (p : (G.simpleMask A).Walk u v) :
    G.simpleMask (G.walkLabels p) = p.toSubgraph.spanningCoe := by
  ext a b
  rw [SimpleGraph.Subgraph.spanningCoe_adj,SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
  constructor
  · rintro ⟨_,e,he,hEnds⟩
    exact hEnds ▸ (mem_filter.mp he).2
  · intro h
    obtain ⟨e,he,hEnds⟩ := G.walk_edge_has_label p h
    have hh := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr h
    exact ⟨(p.toSubgraph.adj_sub hh).ne,e,mem_filter.mpr ⟨he,hEnds.symm ▸ h⟩,hEnds⟩

theorem walkLabels_joined {A : Edges G} {u v : V G} (p : (G.simpleMask A).Walk u v)
    {a b : V G} (ha : a ∈ p.support) (hb : b ∈ p.support) :
    G.joined (G.walkLabels p) a b := by
  apply (G.simpleMask_joined _ _ _).mp
  rw [G.simpleMask_walkLabels]
  have hall := p.toSubgraph_connected.preconnected
  let f : p.toSubgraph.coe →g p.toSubgraph.spanningCoe :=
    ⟨Subtype.val, fun h => h⟩
  have hh := (hall ⟨a,p.mem_verts_toSubgraph.mpr ha⟩ ⟨b,p.mem_verts_toSubgraph.mpr hb⟩).map f
  exact hh

private theorem walkLabels_cons {A : Edges G} (hA : Set.InjOn G.unorderedEnds (A : Set (E G)))
    {a b c : V G} (h : (G.simpleMask A).Adj a b) (p : (G.simpleMask A).Walk b c)
    {e : E G} (he : e ∈ A) (hEnds : G.unorderedEnds e = s(a,b)) :
    G.walkLabels (SimpleGraph.Walk.cons h p) = insert e (G.walkLabels p) := by
  ext f
  simp only [walkLabels,mem_filter,SimpleGraph.Walk.edges_cons,List.mem_cons,mem_insert]
  refine ⟨fun ⟨hf,hh⟩ => hh.elim (fun h => Or.inl (hA hf he (h.trans hEnds.symm)))
    (fun h => Or.inr ⟨hf,h⟩),?_⟩
  rintro (rfl | ⟨hf,hp⟩)
  · exact ⟨he,Or.inl hEnds⟩
  · exact ⟨hf,Or.inr hp⟩

theorem walkLabels_path_forest {A : Edges G} (hA : Set.InjOn G.unorderedEnds (A : Set (E G)))
    {a b : V G} {p : (G.simpleMask A).Walk a b} (hp : p.IsPath) :
    G.forest (G.walkLabels p) := by
  induction p with
  | nil => simp [walkLabels,Graph.forest]
  | @cons a b c h p ih =>
    obtain ⟨e,he,hEnds⟩ := h.2
    have hN := List.nodup_cons.mp hp.support_nodup
    have hpT : p.IsPath := by rw [SimpleGraph.Walk.isPath_def]; exact hN.2
    have hf := ih hpT
    have hCut : G.cut (G.walkLabels p) {a} = ∅ := by
      apply (G.cut_eq_empty_iff _ _).mpr
      intro f hf
      have hm := (mem_filter.mp hf).2
      simp only [mem_singleton]
      exact iff_of_false (fun h => hN.1 (h ▸ p.fst_mem_support_of_mem_edges hm))
        (fun h => hN.1 (h ▸ p.snd_mem_support_of_mem_edges hm))
    have hj : ¬ G.joined (G.walkLabels p) a b := fun hj =>
      h.ne.symm (mem_singleton.mp (((G.joined_iff _ _ _).mp hj {a} hCut).mp (mem_singleton_self _)))
    rw [G.walkLabels_cons hA h p he hEnds]
    apply G.forest_insert hf
    rcases (G.simpleMask_ends_iff _ _ _).mp hEnds with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · simpa only [hl,hr] using hj
    · intro hJoin
      rw [hl,hr] at hJoin
      exact hj (G.joined_symm hJoin)

theorem walkLabels_path_span {A : Edges G} (hA : Set.InjOn G.unorderedEnds (A : Set (E G)))
    {u v : V G} {p : (G.simpleMask A).Walk u v} (hp : p.IsPath) :
    G.path (G.walkLabels p) u v = G.walkLabels p := by
  induction p with
  | nil => simp [walkLabels,G.path_self]
  | @cons a b c h p ih =>
    let A₀ := G.walkLabels p
    let W := G.walkLabels (SimpleGraph.Walk.cons h p)
    obtain ⟨e,he,hEnds⟩ := h.2
    have hW : W = insert e A₀ := G.walkLabels_cons hA h p he hEnds
    have hE : e ∈ W := hW.symm ▸ mem_insert_self _ _
    have hNo : e ∉ A₀ := by
      intro he
      have hh := List.nodup_cons.mp hp.isTrail.edges_nodup
      apply hh.1
      change s(a,b) ∈ p.edges
      rw [← hEnds]
      exact (mem_filter.mp he).2
    have hErase : W.erase e = A₀ := by rw [hW,erase_insert hNo]
    have hP : p.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      exact (List.nodup_cons.mp hp.support_nodup).2
    have hOld := G.walkLabels_path_forest hA hP
    have hNew := G.walkLabels_path_forest hA hp
    have hJoin : G.joined A₀ c b := G.walkLabels_joined p p.end_mem_support p.start_mem_support
    have hStart : G.joined (W.erase e) c b := hErase.symm ▸ hJoin
    have hDir := (G.simpleMask_ends_iff _ _ _).mp hEnds
    have hStep := G.rooted_forest_path_step hNew hE (hDir.elim Or.inr Or.inl) hStart
    have hS : A₀ ⊆ W := hW.symm ▸ subset_insert _ _
    have hEq := G.path_eq_of_forest_extension hOld hNew hS hJoin
    change G.path W a c = W
    rw [G.path_symm W a c,hStep.2,← hEq,G.path_symm A₀ c b,ih hP,← hW]

theorem cycle_labels_degree {A : Edges G} (hA : Set.InjOn G.unorderedEnds (A : Set (E G)))
    {a : V G} {p : (G.simpleMask A).Walk a a} (hp : p.IsCycle) (v : V G) :
    G.degree (G.walkLabels p) v ≤ 2 := by
  apply (G.degree_le_simpleMask _ (hA.mono (filter_subset _ _)) v).trans
  change (G.simpleMask (G.walkLabels p)).degree v ≤ 2
  rw [G.simpleMask_walkLabels,← SimpleGraph.ncard_neighborSet,SimpleGraph.Subgraph.neighborSet_spanningCoe]
  by_cases hv : v ∈ p.support
  · exact (hp.ncard_neighborSet_toSubgraph_eq_two hv).le
  · have hh : p.toSubgraph.neighborSet v = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun _ hadj => hv (p.mem_support_of_adj_toSubgraph hadj)
    rw [hh,Set.ncard_empty]
    omega

private theorem cycle_orientation_at_edge {A : Edges G} {a : V G} {p : (G.simpleMask A).Walk a a}
    (hp : p.IsCycle) {u v : V G} (he : s(u,v) ∈ p.edges) :
    ∃ h : (G.simpleMask A).Adj u v, ∃ t : (G.simpleMask A).Walk v u,
      (SimpleGraph.Walk.cons h t).IsCycle ∧
        ∀ f : Sym2 (V G), f ∈ (SimpleGraph.Walk.cons h t).edges ↔ f ∈ p.edges := by
  let q := p.rotate u (p.fst_mem_support_of_mem_edges he)
  have hq := hp.rotate (p.fst_mem_support_of_mem_edges he)
  have hEq : q.toSubgraph = p.toSubgraph := p.toSubgraph_rotate _
  have hAdj : q.toSubgraph.Adj u v := hEq.symm ▸ SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he
  have orient (z : (G.simpleMask A).Walk u u) (hz : z.IsCycle) (hS : z.snd = v) (hSub : z.toSubgraph = p.toSubgraph) :
      ∃ h : (G.simpleMask A).Adj u v, ∃ t : (G.simpleMask A).Walk v u,
        (SimpleGraph.Walk.cons h t).IsCycle ∧ ∀ f : Sym2 (V G), f ∈ (SimpleGraph.Walk.cons h t).edges ↔ f ∈ p.edges := by
    cases z with
    | nil => exact (hz.not_nil SimpleGraph.Walk.Nil.nil).elim
    | @cons _ w _ h t =>
      rw [SimpleGraph.Walk.snd_cons] at hS
      subst w
      exact ⟨h,t,hz,fun f => ((SimpleGraph.Walk.cons h t).mem_edges_toSubgraph).symm.trans
        (hSub ▸ p.mem_edges_toSubgraph)⟩
  have hN : v ∈ q.toSubgraph.neighborSet u := hAdj
  rw [hq.neighborSet_toSubgraph_endpoint] at hN
  rcases hN with h | h
  · exact orient q hq h.symm hEq
  · exact orient q.reverse hq.reverse (by simpa only [SimpleGraph.Walk.snd_reverse] using h.symm)
      (q.toSubgraph_reverse.trans hEq)

theorem open_cycle {A : Edges G} (hA : Set.InjOn G.unorderedEnds (A : Set (E G)))
    {a : V G} {p : (G.simpleMask A).Walk a a} (hp : p.IsCycle)
    {e : E G} (he : e ∈ G.walkLabels p) :
    G.paths ((G.walkLabels p).erase e) ∧ G.maskVertices ((G.walkLabels p).erase e) = G.maskVertices (G.walkLabels p) ∧
    (∀ v w, v ∈ G.maskVertices (G.walkLabels p) → w ∈ G.maskVertices (G.walkLabels p) →
      G.joined ((G.walkLabels p).erase e) v w) ∧
    G.path ((G.walkLabels p).erase e) (G.ends e).1 (G.ends e).2 = (G.walkLabels p).erase e := by
  obtain ⟨heA,heEnds⟩ := mem_filter.mp he
  obtain ⟨h,t,ht,hSame⟩ := G.cycle_orientation_at_edge hp heEnds
  let q := SimpleGraph.Walk.cons h t
  have hQ : G.walkLabels q = G.walkLabels p := by
    ext f
    simp only [q,walkLabels,mem_filter,hSame]
  have hCard := ht.three_le_length
  have hT : ¬ t.Nil := by
    apply SimpleGraph.Walk.not_nil_iff_lt_length.mpr
    change 3 ≤ t.length + 1 at hCard
    omega
  have hNo : e ∉ G.walkLabels t := by
    intro hm
    have h := List.nodup_cons.mp ht.edges_nodup
    exact h.1 ((mem_filter.mp hm).2 : s((G.ends e).1,(G.ends e).2) ∈ t.edges)
  have hErase : (G.walkLabels p).erase e = G.walkLabels t := by
    rw [← hQ,show G.walkLabels q = _ from G.walkLabels_cons hA h t heA rfl,erase_insert hNo]
  have hSupport : G.maskVertices ((G.walkLabels p).erase e) = G.maskVertices (G.walkLabels p) := by
    rw [hErase,← hQ,G.walk_label_vertices hT,G.walk_label_vertices ht.not_nil]
    ext v
    simp only [List.mem_toFinset,SimpleGraph.Walk.support_cons,List.mem_cons]
    exact (or_iff_right_of_imp fun h : v = (G.ends e).1 => h.symm ▸ t.end_mem_support).symm
  have hPath : t.IsPath := by
    have hh := ht.isPath_tail
    rw [SimpleGraph.Walk.tail_cons] at hh
    exact (SimpleGraph.Walk.isPath_copy t _ _).mp hh
  have hFT : G.forest ((G.walkLabels p).erase e) := by
    rw [hErase]
    exact G.walkLabels_path_forest hA hPath
  refine ⟨⟨hFT,fun v => (G.degree_mono (erase_subset _ _) v).trans (G.cycle_labels_degree hA hp v)⟩,hSupport,?_⟩
  constructor
  · intro v w hv hw
    rw [← hSupport,hErase,G.walk_label_vertices hT,List.mem_toFinset] at hv hw
    rw [hErase]
    exact G.walkLabels_joined t hv hw
  · rw [hErase,G.path_symm]
    exact G.walkLabels_path_span hA hPath

end WeightedECSS.Graph
