module

public import Solution.Ascending.OrderedSplits
public import Solution.Ascending.MergerCutTransfer
import Solution.Banks.ScopedCertificate
import Solution.Banks.PrunedBounds
import Solution.Graph.RestrictedComponents
import Solution.Graph.ShoreGraph
import Solution.Graph.RobustConnectivity
import Solution.Parameters
import Mathlib.Tactic

/-! Restrict the working forest to the current parent and transfer the
resulting path-purchase certificates back to physical shores. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.PurchaseSite

variable (c : PurchaseSite)

@[expose] def fixed : Edges c.Q := c.Q.internal c.old c.scope

theorem scope_pos : 0 < c.scope.card := by
  obtain ⟨u,hu⟩ := c.G.components_nonempty _ c.parent
  exact card_pos.mpr ⟨c.vertex u,(c.in_scope u).mpr hu⟩

@[reducible, expose] def scopedGraph : Graph := c.Q.shoreGraph c.scope c.scope_pos

theorem fixed_supported : c.fixed ⊆ c.Q.internal univ c.scope :=
  filter_subset_filter _ (subset_univ _)

theorem fixed_subset : c.fixed ⊆ c.old := filter_subset _ _

theorem scope_component : c.scope ∈ c.Q.components (c.old ∪ c.X) := by
  have hOld := c.a.workingGraph_cut c.n_pos c.old c.parent_flat
  have hOldEmpty : c.Q.cut c.old c.scope = ∅ := by
    rw [hOld]
    exact subset_empty.mp ((c.G.cut_mono (c.a.workingForest_subset c.i c.A) c.C).trans_eq
      (c.a.working_parent_flat c.ready.1 c.pre c.parent))
  have hXEmpty : c.Q.cut c.X c.scope = ∅ := (c.Q.cut_eq_empty_iff _ _).mpr fun e he =>
    iff_of_true (mem_filter.mp (c.external_supported he)).2.1 (mem_filter.mp (c.external_supported he)).2.2
  obtain ⟨u,hu⟩ := card_pos.mp c.scope_pos
  apply (c.Q.mem_components_iff _ _).mpr
  refine ⟨u,?_⟩
  ext v
  rw [c.Q.mem_component_iff]
  exact ⟨fun h => ((c.Q.joined_iff _ _ _).mp h _ (by rw [c.Q.cut_union,hOldEmpty,hXEmpty,empty_union])).mp hu,
    c.external_connected u hu v⟩

theorem scoped_components : (c.scopedGraph.components c.fixed).card = c.kids.card := by
  rw [c.Q.shoreGraph_components_card _ _ c.fixed_supported,← c.children_count]
  unfold bankChildren
  rw [fixed,c.Q.components_internal subset_union_left c.scope_component]
  congr 1
  ext D
  simp only [mem_filter,mem_union,mem_image,mem_sdiff,mem_univ,true_and]
  constructor
  · rintro ⟨h | ⟨u,hn,rfl⟩,hD⟩
    · exact ⟨(mem_filter.mp h).1,hD⟩
    · exact (hn (hD (mem_singleton_self u))).elim
  · intro h
    exact ⟨Or.inl (mem_filter.mpr h),h.2⟩

theorem paths_split {R : Edges c.G} (hR : c.Splits R) : c.Q.paths (c.fixed \ R) := by
  have hsub : c.fixed \ R ⊆ c.old \ R := sdiff_subset_sdiff_left R c.fixed_subset
  refine ⟨c.Q.forest_mono c.forest (hsub.trans sdiff_subset),fun v => ?_⟩
  by_cases hv : v ∈ c.scope
  · exact (card_le_card (c.Q.cut_mono hsub {v})).trans (c.split_degree hR hv)
  · have hCut : c.Q.cut (c.fixed \ R) {v} = ∅ := (c.Q.cut_eq_empty_iff _ _).mpr fun e he => by
      have h := (mem_filter.mp (c.fixed_supported (mem_sdiff.mp he).1)).2
      exact iff_of_false (fun hu => hv ((mem_singleton.mp hu) ▸ h.1))
        (fun hw => hv ((mem_singleton.mp hw) ▸ h.2))
    simp [degree,hCut]

theorem discard_eq_empty (hSmall : c.a.U c.i c.C ≤ rho) : c.discard = ∅ := by
  have hρ : (rho : ℝ) ≤ 1/100 := by
    have h := Rat.cast_le (K := ℝ).mpr (rho_le_small.trans (by norm_num : (1 / (10^50 : ℚ)) ≤ 1/100))
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using h
  have hc : (c.discard.card : ℝ) ≤ 4*c.a.U c.i c.C := c.discard_splits.count
  apply card_eq_zero.mp
  by_contra hn
  have h1 : (1 : ℝ) ≤ c.discard.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  linarith only [h1,hc,hρ,hSmall]

theorem paths_ordinary (hSmall : c.a.U c.i c.C ≤ rho) : c.Q.paths c.fixed := by
  have h := c.paths_split c.discard_splits
  rwa [c.discard_eq_empty hSmall,sdiff_empty] at h

theorem split_components_bound : ((c.scopedGraph.components (c.fixed \ c.discard)).card : ℝ) ≤
    (c.kids.card : ℝ) + 4*c.a.U c.i c.C := by
  have h := c.scopedGraph.components_count_le_add_diff (sdiff_subset : c.fixed \ c.discard ⊆ c.fixed)
  have he : c.fixed \ (c.fixed \ c.discard) ⊆ c.discard := by
    intro e he
    by_contra hn
    exact (mem_sdiff.mp he).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,hn⟩)
  rw [c.scoped_components] at h
  have hn := h.trans (Nat.add_le_add_left (card_le_card he) _)
  have hn' : ((c.scopedGraph.components (c.fixed \ c.discard)).card : ℝ) ≤ c.kids.card + c.discard.card := by
    exact_mod_cast hn
  exact hn'.trans (add_le_add_right c.discard_splits.count _)

theorem between_of_subforest {P : Edges c.Q} (hP : P ⊆ c.fixed) : c.Q.betweenChildren P c.X :=
  fun _ he hj => c.external_between _ he (c.Q.joined_mono (hP.trans c.fixed_subset) hj)

theorem scoped_between {P : Edges c.Q} (hP : P ⊆ c.fixed) : c.scopedGraph.betweenChildren P c.X := by
  intro e he hj
  have h := (mem_filter.mp (c.external_supported he)).2
  exact c.between_of_subforest hP e he ((c.Q.shoreGraph_joined c.scope c.scope_pos
    (hP.trans c.fixed_supported) h.1 h.2).mp hj)

theorem scoped_paths {P : Edges c.Q} (hP : P ⊆ c.fixed) (hPath : c.Q.paths P) :
    c.scopedGraph.paths P := c.Q.shoreGraph_paths c.scope c.scope_pos (hP.trans c.fixed_supported) hPath

theorem projected_cut_subset (H : Edges c.G) {P : Edges c.Q} (hP : P ⊆ c.fixed) {S : Shore c.G}
    (hS : c.G.cut c.inside S = ∅) : c.Q.cut (P ∪ H) (c.shore S) ⊆ c.G.cut (c.A ∪ H) S := by
  rw [c.a.workingGraph_cut c.n_pos _ hS]
  exact c.G.cut_mono (union_subset_union
    (hP.trans (c.fixed_subset.trans (c.a.workingForest_subset c.i c.A))) Subset.rfl) _

theorem projected_flat {S : Shore c.G} (hS : c.G.cut c.A S = ∅) : c.G.cut c.inside S = ∅ :=
  subset_empty.mp ((c.G.cut_mono sdiff_subset S).trans_eq hS)

theorem robust_prevents_exposure {H R : Edges c.G} (hR : c.a.reserve c.i c.A ⊆ R)
    {P : Edges c.Q} (hP : P ⊆ c.fixed) {e : E c.G} (hRob : c.Q.protectedLabel (P ∪ H) e) :
    e ∉ c.G.unprotected c.a.x (c.A ∪ H) R c.X := by
  intro he
  obtain ⟨_,S,hS,hCut⟩ := mem_filter.mp he
  have hFlat := c.exposed_flat_of_reserve hR hS
  have hCut' : e ∈ c.Q.cut c.X (c.shore S) := by rwa [c.a.workingGraph_cut c.n_pos _ hFlat]
  have hc := (c.Q.robust_crossing_cut hRob ((c.Q.mem_cut_iff _ _ _).mp hCut').2).trans
    (card_le_card (c.projected_cut_subset H hP hFlat))
  obtain ⟨f,_,hf⟩ := hS
  rw [hf,card_singleton] at hc
  omega

theorem terminal_degree {u : V c.G}
    (hu : u ∈ ((c.kids.biUnion (c.a.terminals c.i c.A)).biUnion id)) :
    c.Q.degree c.fixed (c.vertex u) ≤ 1 := by
  obtain ⟨B,hB,huB⟩ := mem_biUnion.mp hu
  obtain ⟨v,hv,hBv⟩ := mem_biUnion.mp hB
  obtain ⟨hBlock,hDeg⟩ := mem_filter.mp hBv
  have hEq : c.G.component c.inside u = B := c.G.component_eq_of_mem (mem_filter.mp hBlock).1 huB
  have h := c.a.workingGraph_block_degree (i := c.i) (A := c.A) (R := ∅) c.n_pos u
  rw [sdiff_empty,sdiff_empty,hEq] at h
  exact (card_le_card (c.Q.cut_mono c.fixed_subset {c.vertex u})).trans (h.trans_le hDeg)

theorem connects_of_flat_crossings {Y : Edges c.G}
    (hCut : ∀ S, c.G.cut c.A S = ∅ → (c.G.cut (c.X \ Y) S).Nonempty → (c.G.cut Y S).Nonempty) :
    ∀ u ∈ c.C, ∀ v ∈ c.C, c.G.joined (c.A ∪ Y) u v := by
  intro u hu v hv S hsep
  by_contra hn
  have hEmpty := not_nonempty_iff_eq_empty.mp hn
  rw [c.G.cut_union,union_eq_empty] at hEmpty
  obtain ⟨e,he⟩ := c.a.external_connects_parent c.ready.1 c.pre c.parent u hu v hv S hsep
  rw [c.G.cut_union,hEmpty.1,empty_union] at he
  have he' := (c.G.mem_cut_iff _ _ _).mp he
  have hnY : e ∉ Y := fun heY => notMem_empty e
    (hEmpty.2 ▸ (c.G.mem_cut_iff _ _ _).mpr ⟨heY,he'.2⟩)
  obtain ⟨f,hf⟩ := hCut S hEmpty.1 ⟨e,(c.G.mem_cut_iff _ _ _).mpr ⟨mem_sdiff.mpr ⟨he'.1,hnY⟩,he'.2⟩⟩
  exact notMem_empty f (hEmpty.2 ▸ hf)

end WeightedECSS.Graph.Climb.PurchaseSite
