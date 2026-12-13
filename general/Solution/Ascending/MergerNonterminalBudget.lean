module

public import Solution.Ascending.MergerMatchingBudget
import Solution.Ascending.SmallDeferralBudget
import Solution.Graph.Connectivity
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic

/-! The scoped graph's nonterminal mass is the sum of physical block incidences. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

variable (c : Merger)

@[expose] def liftBlock (q : V c.scopedGraph) : Shore c.G :=
  c.G.denseLift c.inside c.n_pos {c.Q.shoreVertex c.scope q}

theorem liftBlock_injective : Function.Injective c.liftBlock := by
  intro q v h
  have hh := congrArg (fun S : Shore c.G => S.image c.vertex) h
  change (c.G.denseLift c.inside c.n_pos {c.Q.shoreVertex c.scope q}).image c.vertex =
    (c.G.denseLift c.inside c.n_pos {c.Q.shoreVertex c.scope v}).image c.vertex at hh
  change (c.G.denseLift c.inside c.n_pos {c.Q.shoreVertex c.scope q}).image (c.G.denseComponent c.inside c.n_pos) =
    (c.G.denseLift c.inside c.n_pos {c.Q.shoreVertex c.scope v}).image (c.G.denseComponent c.inside c.n_pos) at hh
  rw [c.G.denseComponent_image_lift,c.G.denseComponent_image_lift] at hh
  exact (c.Q.shoreVertex c.scope).injective (singleton_injective hh)

theorem liftBlock_cut (q : V c.scopedGraph) (K : Edges c.G) (hK : K ⊆ c.Q.internal univ c.scope) :
    c.scopedGraph.cut K {q} = c.G.cut K (c.liftBlock q) := by
  rw [c.Q.shoreGraph_cut c.scope c.scope_pos hK,c.Q.liftShore_singleton]
  exact c.G.denseLift_cut c.inside c.n_pos K _

theorem liftBlock_forest_degree (q : V c.scopedGraph) :
    c.scopedGraph.degree c.scopedForest q = (c.G.cut c.A (c.liftBlock q)).card := by
  obtain ⟨u,hu⟩ := c.G.denseComponent_surjective c.inside c.n_pos (c.Q.shoreVertex c.scope q)
  change c.vertex u = c.Q.shoreVertex c.scope q at hu
  have hScope : c.vertex u ∈ c.scope := hu.symm ▸ c.Q.shoreVertex_mem c.scope q
  have hDegree := c.Q.shoreGraph_degree c.scope c.scope_pos c.scopedForest_supported (c.Q.shoreVertex_mem c.scope q)
  rw [c.Q.shoreIndex_shoreVertex,← hu,c.scope_degree _ hScope,c.block_degree] at hDegree
  rw [hDegree]
  unfold liftBlock
  rw [← hu]
  exact congrArg (fun S : Shore c.G => (c.G.cut c.A S).card) (c.G.denseLift_singleton c.inside c.n_pos u).symm

theorem nonterminal_mass_bound :
    c.scopedGraph.nonterminalMass c.scopedForest c.X c.scopedEligible c.a.x ≤ c.a.terminalError c.i c.C c.save := by
  let W := (c.scopedEligible.biUnion id).filter fun q => 2 ≤ c.scopedGraph.degree c.scopedForest q
  let U := c.a.eligibleKids c.i c.C
  let b := penaltyBound periodB (¬ c.save)
  let f (B : Shore c.G) := c.G.mass c.a.x (c.G.cut c.X B)
  have hf (B : Shore c.G) : 0 ≤ f B := c.G.mass_nonneg (fun e => (c.boxed.1 e).1) _
  have hsub : W.image c.liftBlock ⊆ U.biUnion (c.a.nonterminalBlocks c.i c.A) := by
    intro B hB
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hB
    obtain ⟨hqE,hqD⟩ := mem_filter.mp hq
    obtain ⟨u,hu⟩ := c.G.denseComponent_surjective c.inside c.n_pos (c.Q.shoreVertex c.scope q)
    change c.vertex u = c.Q.shoreVertex c.scope q at hu
    have hScope : c.vertex u ∈ c.scope := hu.symm ▸ c.Q.shoreVertex_mem c.scope q
    have hqEq : c.projectVertex (c.vertex u) = q := by
      rw [hu]
      exact c.Q.shoreIndex_shoreVertex c.scope c.scope_pos q
    have hEligible : c.vertex u ∈ c.eligibleShore := (c.scoped_eligible_vertex _ hScope).mp (hqEq.symm ▸ hqE)
    obtain ⟨v,hv,he,hvu⟩ := c.in_eligibleShore.mp hEligible
    have hEq : c.liftBlock q = c.G.component c.inside u := by
      unfold liftBlock
      rw [← hu]
      exact c.G.denseLift_singleton c.inside c.n_pos u
    have hD : 2 ≤ (c.G.cut c.A (c.liftBlock q)).card := by rwa [← c.liftBlock_forest_degree]
    refine mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨hv,he⟩,
      mem_sdiff.mpr ⟨hEq.symm ▸ c.working_block_from_vertex hv hvu,fun h => ?_⟩⟩
    have ht := (mem_filter.mp h).2
    omega
  calc
    _ = ∑ q ∈ W, f (c.liftBlock q) := sum_congr rfl fun q _ => by
      unfold f
      rw [c.liftBlock_cut q c.X c.external_supported]
      rfl
    _ = ∑ B ∈ W.image c.liftBlock, f B := (sum_image c.liftBlock_injective.injOn).symm
    _ ≤ ∑ B ∈ U.biUnion (c.a.nonterminalBlocks c.i c.A), f B :=
      sum_le_sum_of_subset_of_nonneg hsub fun B _ _ => hf B
    _ = ∑ v ∈ U, ∑ B ∈ c.a.nonterminalBlocks c.i c.A v, f B := by
      apply sum_biUnion
      intro v hv w hw hne
      apply disjoint_left.mpr
      intro B hB hBw
      have hv' := (mem_filter.mp hv).1
      have hw' := (mem_filter.mp hw).1
      obtain ⟨z,hz⟩ := c.G.components_nonempty _ (mem_filter.mp (mem_sdiff.mp hB).1).1
      exact disjoint_left.mp (c.G.components_disjoint c.A v (c.child_component hv') w (c.child_component hw') hne)
        ((mem_filter.mp (mem_sdiff.mp hB).1).2 hz) ((mem_filter.mp (mem_sdiff.mp hBw).1).2 hz)
    _ ≤ ∑ v ∈ U, (2*b+2*c.a.account c.i v) := by
      apply sum_le_sum
      intro v hv
      obtain ⟨hv,he⟩ := mem_filter.mp hv
      exact (c.a.eligible_child_terminal_bounds c.ready c.large hv he c.X (c.a.external_subset_pending c.i c.C)).1
    _ ≤ _ := c.a.sum_eligible_account c.ready.1 c.save

end WeightedECSS.Graph.Climb.Merger
