module

public import Solution.Ascending.MergerNonterminalBudget
public import Solution.Paths.OpenConnectors
import Solution.Ascending.MergerSplitCuts
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.RobustConnectivity
import Solution.Paths.WorkingPieces
import Mathlib.Tactic

/-! Lift the purchases made on the scoped working graph to the full merger. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

variable (c : Merger)

abbrev scopedShore (S : Shore c.G) := c.project (c.shore S)
abbrev openChainConnectors (R J : Edges c.G) := c.scopedGraph.openConnectors (c.scopedForest \ R) J

theorem working_forest_from_scope {K : Edges c.G} (hK : K ⊆ c.X)
    (hForest : c.scopedGraph.forest (c.scopedForest ∪ K)) : c.Q.forest (c.old ∪ K) := by
  let B := c.old ∪ K
  have hKscope := hK.trans c.external_supported
  have hF := (c.Q.shoreGraph_forest c.scope c.scope_pos (union_subset c.scopedForest_supported hKscope)).mp hForest
  have hFlat : c.Q.cut B c.scope = ∅ := by
    rw [c.Q.cut_union,c.scope_old_flat,empty_union]
    exact (c.Q.cut_eq_empty_iff _ _).mpr fun e he => iff_of_true
      (mem_filter.mp (hKscope he)).2.1 (mem_filter.mp (hKscope he)).2.2
  intro e he
  refine ⟨he,fun hj => ?_⟩
  have hErase : c.Q.cut (B.erase e) c.scope = ∅ := subset_empty.mp ((c.Q.cut_mono (erase_subset _ _) _).trans_eq hFlat)
  have hSide := (c.Q.cut_eq_empty_iff _ _).mp hFlat e he
  by_cases hu : (c.Q.ends e).1 ∈ c.scope
  · have hv := hSide.mp hu
    have hI : c.Q.internal B c.scope = c.scopedForest ∪ K := by
      change c.Q.internal (c.old ∪ K) c.scope = _
      rw [c.Q.internal_union]
      congr 1
      exact filter_eq_self.mpr fun f hf => (mem_filter.mp (hKscope hf)).2
    have heI : e ∈ c.scopedForest ∪ K := hI ▸ mem_filter.mpr ⟨he,hu,hv⟩
    have hJoin := (c.Q.joined_restrict_flat hErase hu hv).mpr hj
    exact (hF e heI).2 (c.Q.joined_mono (fun f hf => by
      obtain ⟨hfB,hfU,hfV⟩ := mem_filter.mp hf
      obtain ⟨hne,hfB⟩ := mem_erase.mp hfB
      exact mem_erase.mpr ⟨hne,hI ▸ mem_filter.mpr ⟨hfB,hfU,hfV⟩⟩) hJoin)
  · have hv : (c.Q.ends e).2 ∉ c.scope := fun h => hu (hSide.mpr h)
    have heOld := (mem_union.mp he).resolve_right (fun h => hu (mem_filter.mp (hKscope h)).2.1)
    have hComp : c.Q.cut (B.erase e) c.scopeᶜ = ∅ := (c.Q.cut_eq_empty_iff _ _).mpr fun f hf => by
      have h := (c.Q.cut_eq_empty_iff _ _).mp hErase f hf
      simpa only [mem_compl] using not_congr h
    have hJoin := (c.Q.joined_restrict_flat hComp (mem_compl.mpr hu) (mem_compl.mpr hv)).mpr hj
    apply (c.forest e heOld).2
    apply c.Q.joined_mono _ hJoin
    intro f hf
    obtain ⟨hfB,hfN,_⟩ := mem_filter.mp hf
    obtain ⟨hn,hfB⟩ := mem_erase.mp hfB
    exact mem_erase.mpr ⟨hn,(mem_union.mp hfB).resolve_right (fun h => (mem_compl.mp hfN) (mem_filter.mp (hKscope h)).2.1)⟩

theorem lift_scoped_joined {K : Edges c.G} {e : E c.G} (hK : K ⊆ c.X) (he : e ∈ c.X)
    (h : c.scopedGraph.joined (c.scopedForest ∪ K) (c.scopedGraph.ends e).1 (c.scopedGraph.ends e).2) :
    c.G.joined (c.A ∪ K) (c.G.ends e).1 (c.G.ends e).2 := by
  obtain ⟨hu,hv⟩ := (mem_filter.mp (c.external_supported he)).2
  have hh := (c.Q.shoreGraph_joined c.scope c.scope_pos (union_subset c.scopedForest_supported (hK.trans c.external_supported)) hu hv).mp h
  exact (c.a.workingGraph_joined c.i c.A c.n_pos K _ _).mp (c.Q.joined_mono (union_subset_union (filter_subset _ _) Subset.rfl) hh)

theorem scoped_deferrals {H : Edges c.G} (hH : H ⊆ c.X) : c.deferred H ⊆ c.scopedGraph.localDeferrals c.scopedForest c.X H := by
  intro e hd
  have he := c.deferred_local hH hd
  obtain ⟨he,hn⟩ := mem_filter.mp he
  obtain ⟨hu,hv⟩ := (mem_filter.mp (c.external_supported (mem_sdiff.mp he).1)).2
  refine mem_filter.mpr ⟨he,fun h => hn ?_⟩
  exact c.Q.robust_mono (union_subset_union (filter_subset _ _) Subset.rfl)
    ((c.Q.shoreGraph_robust c.scope c.scope_pos (union_subset c.scopedForest_supported (hH.trans c.external_supported)) hu hv).mp h)

theorem scoped_cut_after {H : Edges c.G} (hH : H ⊆ c.X) {S : Shore c.G}
    (hS : c.G.exposed c.a.x (c.after H) (c.reserveAfter H) S) :
    c.scopedGraph.cut (c.scopedForest ∪ H) (c.scopedShore S) = c.G.cut (c.after H) S ∩ c.scopedForest ∪ c.G.cut H S := by
  have hFlat := c.exposed_flat hH hS
  rw [c.cut_scoped (union_subset c.scopedForest_supported (hH.trans c.external_supported))]
  rw [c.Q.cut_union,c.a.workingGraph_cut c.n_pos H hFlat]
  have hCut : c.Q.cut c.scopedForest (c.shore S) = c.Q.cut c.old (c.shore S) ∩ c.scopedForest := by
    ext e
    simp only [mem_cut_iff,mem_inter]
    exact ⟨fun ⟨he,hc⟩ => ⟨⟨(mem_filter.mp he).1,hc⟩,he⟩,fun ⟨⟨_,hc⟩,he⟩ => ⟨he,hc⟩⟩
  rw [hCut,c.working_cut_old hFlat]
  change _ = c.G.cut (c.A ∪ H) S ∩ _ ∪ _
  rw [c.G.cut_union]
  ext e
  simp only [mem_union,mem_inter]
  tauto

theorem scoped_protected_cut {H : Edges c.G} (hH : H ⊆ c.X) {S : Shore c.G} {e : E c.G}
    (hS : c.G.exposed c.a.x (c.after H) (c.reserveAfter H) S)
    (h : c.scopedGraph.protectedLabel (c.scopedForest ∪ H) e) : e ∉ c.G.cut c.X S := by
  intro he
  have hc : e ∈ c.scopedGraph.cut c.X (c.scopedShore S) := by
    rw [c.cut_scoped c.external_supported,c.a.workingGraph_cut c.n_pos _ (c.exposed_flat hH hS)]
    exact he
  have hr := c.scopedGraph.robust_crossing_cut h ((c.scopedGraph.mem_cut_iff _ _ _).mp hc).2
  have hd : c.scopedGraph.cut (c.scopedForest ∪ H) (c.scopedShore S) ⊆ c.G.cut (c.after H) S := by
    rw [c.scoped_cut_after hH hS]
    exact union_subset inter_subset_left (c.G.cut_mono subset_union_right _)
  obtain ⟨f,_,hf⟩ := hS
  have hCard := card_le_card hd
  rw [hf,card_singleton] at hCard
  omega

theorem matching_purchase_connects {R J H : Edges c.G} (hP : c.scopedGraph.chainPurchase c.scopedForest c.X R J H) :
    ∀ u ∈ c.C, ∀ v ∈ c.C, c.G.joined (c.A ∪ H) u v := by
  intro u hu v hv
  apply (c.G.joined_iff _ _ _).mpr
  intro S hs
  apply (c.G.joined_iff _ _ _).mp (c.a.external_connects_parent c.ready.1 c.pre c.large.1 u hu v hv) S
  rw [c.G.cut_union,union_eq_empty] at hs ⊢
  refine ⟨hs.1,(c.G.cut_eq_empty_iff _ _).mpr fun e he => ?_⟩
  by_cases heH : e ∈ H
  · exact (c.G.cut_eq_empty_iff _ _).mp hs.2 e heH
  · have hJ := c.lift_scoped_joined hP.1 he (hP.2.2.1 e (mem_sdiff.mpr ⟨he,heH⟩))
    exact (c.G.joined_iff _ _ _).mp hJ S (by rw [c.G.cut_union,hs.1,hs.2,union_empty])

theorem child_scoped_component {v : Shore c.G} (hv : v ∈ c.kids) {u : V c.G} (hu : u ∈ v) :
    c.scopedGraph.component c.scopedForest (c.projectVertex (c.vertex u)) = c.scopedShore v := by
  have hU : c.vertex u ∈ c.scope := (c.in_scope u).mpr ((mem_filter.mp hv).2 hu)
  have hD := c.childQ_component hv
  have hc := c.Q.component_eq_of_mem hD ((c.mem_childQ hv u).mpr hu)
  ext q
  let w := c.Q.shoreVertex c.scope q
  have hw := c.Q.shoreVertex_mem c.scope q
  have hProj : q ∈ c.scopedShore v ↔ w ∈ c.shore v := by simp [projectShore,w,scopedShore]
  rw [c.scopedGraph.mem_component_iff,hProj,← hc,c.Q.mem_component_iff]
  conv_lhs => rw [← c.Q.shoreIndex_shoreVertex c.scope c.scope_pos q]
  exact (c.Q.shoreGraph_joined c.scope c.scope_pos c.scopedForest_supported hU hw).trans (c.scope_child_joined hU)

theorem child_scoped_cut {v : Shore c.G} (hv : v ∈ c.kids) {J : Edges c.G} (hJ : J ⊆ c.X) :
    c.scopedGraph.cut J (c.scopedShore v) = c.G.cut J v := by
  rw [c.cut_scoped (hJ.trans c.external_supported),c.a.workingGraph_cut c.n_pos _ (c.child_flat hv)]

theorem matching_openChains_degree {R J : Edges c.G} (hR : c.Splits R) (hJ : c.Matching J)
    {q : V c.Q} (hq : q ∈ c.eligibleShore) : c.Q.degree (c.old ∪ c.openChainConnectors R J) q ≤ 2 := by
  let K := c.openChainConnectors R J
  have hKJ : K ⊆ J := c.scopedGraph.openConnectors_subset _ _
  obtain ⟨D,hD,hqD⟩ := mem_biUnion.mp hq
  have hDsub := (mem_filter.mp (c.eligible_subset hD)).2
  have hqScope := hDsub hqD
  have hCut : c.Q.cut c.old {q} = c.Q.cut (c.old \ R) {q} := by
    ext e
    simp only [mem_cut_iff,mem_sdiff]
    refine ⟨fun ⟨he,hc⟩ => ⟨⟨he,?_⟩,hc⟩,fun ⟨⟨he,_⟩,hc⟩ => ⟨he,hc⟩⟩
    intro heR
    have hEnds := c.Q.componentEnds (mem_filter.mp (c.eligible_subset hD)).1 he
    have hM : (c.Q.ends e).1 = q ∨ (c.Q.ends e).2 = q := by
      simpa only [mem_singleton] using (show (c.Q.ends e).1 ∈ ({q} : Shore c.Q) ∨ (c.Q.ends e).2 ∈ ({q} : Shore c.Q) from by tauto)
    have hI : e ∈ c.Q.internal R D := by
      rcases hM with h | h
      · have ht : (c.Q.ends e).1 ∈ D := by rw [h]; exact hqD
        exact mem_filter.mpr ⟨heR,ht,hEnds.mp ht⟩
      · have ht : (c.Q.ends e).2 ∈ D := by rw [h]; exact hqD
        exact mem_filter.mpr ⟨heR,hEnds.mpr ht,ht⟩
    exact notMem_empty e (c.split_eligible hR hD ▸ hI)
  have hEq : c.Q.degree (c.old ∪ K) q = c.Q.degree ((c.old \ R) ∪ K) q := by
    simp only [degree,c.Q.cut_union,hCut]
  rw [hEq]
  exact (c.Q.degree_mono (union_subset_union Subset.rfl hKJ) q).trans (c.matching_degree hJ hR hqScope)

theorem matching_openChains {R J : Edges c.G} (hR : c.Splits R) (hJ : c.Matching J) :
    c.a.openChains c.i c.A c.C (c.openChainConnectors R J) := by
  let K := c.openChainConnectors R J
  have hKJ : K ⊆ J := c.scopedGraph.openConnectors_subset _ _
  have hKX := hKJ.trans (c.matching_subset hJ)
  have hFore := c.working_forest_from_scope hKX (c.scopedGraph.forest_restore_open (c.provisional hJ hR))
  exact c.local_openChains (hKJ.trans (c.matching_supported hJ)) hFore (fun _ hq => c.matching_openChains_degree hR hJ hq)

theorem open_connector_cut {R J H : Edges c.G} (hP : c.scopedGraph.chainPurchase c.scopedForest c.X R J H)
    (hJ : J ⊆ c.X)
    {S : Shore c.G} (hS : c.G.exposed c.a.x (c.after H) (c.reserveAfter H) S) :
    c.G.cut (c.openChainConnectors R J) S ⊆ c.G.cut H S := by
  intro e he
  obtain ⟨hk,heS⟩ := (c.G.mem_cut_iff _ _ _).mp he
  by_cases hh : e ∈ H
  · exact (c.G.mem_cut_iff _ _ _).mpr ⟨hh,heS⟩
  · have hJmem := c.scopedGraph.openConnectors_subset _ _ hk
    have h := hP.2.1 e (mem_sdiff.mpr ⟨hJmem,hh⟩)
    exact (c.scoped_protected_cut hP.1 hS h ((c.G.mem_cut_iff _ _ _).mpr ⟨hJ hJmem,heS⟩)).elim

end WeightedECSS.Graph.Climb.Merger
