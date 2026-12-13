module

public import Solution.Ascending.SitePaths
import all Solution.Banks.ScopedCertificate
import Solution.Paths.SparsePurchase
import Solution.Graph.ShoreGraph
import Solution.Graph.RobustConnectivity
import Solution.Graph.RestrictedComponents
import Mathlib.Tactic

/-! The two small-merger purchases and the repair list stored by the
ordinary branch. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.PurchaseSite

variable (c : PurchaseSite)

@[expose] def exceptional : Prop :=
  rho < c.a.U c.i c.C ∨ rho < c.G.halfSlack c.a.x c.C ∨ c.C = univ

structure SparseResult (Y : Edges c.G) : Prop where
  subset : Y ⊆ c.X
  count : Y.card ≤ 2*(c.kids.card-1)
  flatCuts : ∀ S, c.G.cut c.A S = ∅ → (c.G.cut (c.X \ Y) S).Nonempty → 2 ≤ (c.G.cut Y S).card
  regular : Disjoint (c.deferred Y) (c.G.internal c.X ((c.kids.biUnion (c.a.terminals c.i c.A)).biUnion id))

theorem sparse_query : ∃ M : Machine, ∀ (k : PurchaseSite), ¬ k.exceptional →
    ∃ Y, M.runs (graphWord k.scopedGraph ++ setWord k.fixed ++ setWord k.X) (setWord Y) ∧ k.SparseResult Y := by
  obtain ⟨M,hM⟩ := sparse_path_purchase
  refine ⟨M,fun c hException => ?_⟩
  have hU : c.a.U c.i c.C ≤ rho := le_of_not_gt (fun h => hException (Or.inl h))
  have hPath := c.scoped_paths Subset.rfl (c.paths_ordinary hU)
  have hJoin (u v : V c.scopedGraph) : c.scopedGraph.joined (c.fixed ∪ c.X) u v := by
    let U := c.Q.shoreVertex c.scope u
    let V := c.Q.shoreVertex c.scope v
    have hU := c.Q.shoreVertex_mem c.scope u
    have hV := c.Q.shoreVertex_mem c.scope v
    have hJ := c.external_connected U hU V hV
    have hJ' : c.Q.joined (c.fixed ∪ c.X) U V := by
      have h := c.Q.component_internal (subset_refl (c.old ∪ c.X)) c.scope_component U
      rw [ite_eq_left hU] at h
      have he : c.Q.internal (c.old ∪ c.X) c.scope = c.fixed ∪ c.X := by
        ext e
        simp only [internal,mem_filter,mem_union,fixed]
        constructor
        · rintro ⟨h | h,hu,hv⟩
          · exact Or.inl ⟨h,hu,hv⟩
          · exact Or.inr h
        · rintro (h | h)
          · exact ⟨Or.inl h.1,h.2⟩
          · exact ⟨Or.inr h,(mem_filter.mp (c.external_supported h)).2⟩
      apply (c.Q.mem_component_iff _ _ _).mp
      rw [← he,h]
      exact (c.Q.mem_component_iff _ _ _).mpr hJ
    have h := (c.Q.shoreGraph_joined c.scope c.scope_pos
      (union_subset c.fixed_supported c.external_supported) hU hV).mpr hJ'
    simpa only [U,V,c.Q.shoreIndex_shoreVertex] using h
  obtain ⟨Y,hY,hRun,hCost,hProtect⟩ := hM c.scopedGraph c.fixed c.X hPath
    (c.scoped_between Subset.rfl) hJoin
  refine ⟨Y,hRun,⟨hY,?_,?_,?_⟩⟩
  · simpa only [c.scoped_components] using hCost
  · intro S hS hC
    obtain ⟨e,he⟩ := hC
    obtain ⟨hXY,hSep⟩ := (c.G.mem_cut_iff _ _ _).mp he
    have hFlat := c.projected_flat hS
    have hE := (mem_sdiff.mp hXY).1
    have hQcut : e ∈ c.Q.cut c.X (c.shore S) := by
      rw [c.a.workingGraph_cut c.n_pos _ hFlat]
      exact (c.G.mem_cut_iff _ _ _).mpr ⟨hE,hSep⟩
    let T := c.Q.projectShore c.scope (c.shore S)
    have hST : e ∈ c.scopedGraph.cut c.X T := by
      rw [c.Q.shoreGraph_project_cut _ _ c.external_supported]
      exact hQcut
    have hFixed : c.scopedGraph.cut c.fixed T = ∅ := by
      rw [c.Q.shoreGraph_project_cut _ _ c.fixed_supported,c.a.workingGraph_cut c.n_pos _ hFlat]
      exact subset_empty.mp ((c.G.cut_mono (c.fixed_subset.trans (c.a.workingForest_subset c.i c.A)) S).trans_eq hS)
    have hSep' := (c.scopedGraph.mem_cut_iff _ _ _).mp hST |>.2
    have hTwo : 2 ≤ (c.scopedGraph.cut Y T).card := by
      by_cases h : (c.scopedGraph.ends e).1 ∈ T
      · exact (hProtect e hXY).1 T ⟨h,fun hn => hSep' (iff_of_true h hn)⟩ hFixed
      · have hv : (c.scopedGraph.ends e).2 ∈ T := by
          by_contra hn
          exact hSep' (iff_of_false h hn)
        have hc (Z : Edges c.scopedGraph) : c.scopedGraph.cut Z Tᶜ = c.scopedGraph.cut Z T := by
          ext f
          simp only [c.scopedGraph.mem_cut_iff,mem_compl]
          tauto
        have hTwo := (hProtect e hXY).1 Tᶜ ⟨mem_compl.mpr h,fun hn => (mem_compl.mp hn) hv⟩
          ((hc c.fixed).trans hFixed)
        rwa [hc] at hTwo
    rw [c.Q.shoreGraph_project_cut _ _ (hY.trans c.external_supported),c.a.workingGraph_cut c.n_pos _ hFlat] at hTwo
    exact hTwo
  · apply disjoint_left.mpr
    intro e he hRegular
    obtain ⟨hX,hu,hv⟩ := mem_filter.mp hRegular
    have heY : e ∉ Y := fun h => (mem_sdiff.mp (mem_filter.mp he).1).2 (mem_union_right c.A h)
    have hAt := (mem_filter.mp (c.external_supported hX)).2
    have hDegree₀ := c.terminal_degree hu
    have hDegree₁ := c.terminal_degree hv
    have hDegree₀' : c.scopedGraph.degree c.fixed (c.scopedGraph.ends e).1 ≤ 1 :=
      (c.Q.shoreGraph_degree _ _ c.fixed_supported hAt.1).trans_le hDegree₀
    have hDegree₁' : c.scopedGraph.degree c.fixed (c.scopedGraph.ends e).2 ≤ 1 :=
      (c.Q.shoreGraph_degree _ _ c.fixed_supported hAt.2).trans_le hDegree₁
    have hRob := (hProtect e (mem_sdiff.mpr ⟨hX,heY⟩)).2 hDegree₀' hDegree₁'
    have hRob' := (c.Q.shoreGraph_robust _ _
      (union_subset c.fixed_supported (hY.trans c.external_supported)) hAt.1 hAt.2).mp hRob
    exact c.robust_prevents_exposure (c.reserve_mono hY) Subset.rfl hRob' he

theorem mixed_query : ∃ M : Machine, ∀ (k : PurchaseSite) (R : Edges k.G),
    (R = k.discard ∨ (R = ∅ ∧ ¬ k.exceptional)) →
    ∃ Z ⊆ k.X, M.runs (frameWord (graphWord k.Q) (frameWord (setWord k.scope)
        (frameWord (setWord (k.fixed \ R)) (setWord k.X)))) (setWord Z) ∧
      Z.card ≤ 4*(k.scopedGraph.components (k.fixed \ R)).card ∧
      ∀ e ∈ k.X \ Z, k.Q.protectedLabel ((k.fixed \ R) ∪ Z) e := by
  obtain ⟨M,hM⟩ := WeightedECSS.Bank.scoped_mixed_certificate
  refine ⟨M,fun c R hR => ?_⟩
  have hPath : c.Q.paths (c.fixed \ R) := by
    rcases hR with rfl | ⟨rfl,h⟩
    · exact c.paths_split c.discard_splits
    · rw [sdiff_empty]
      exact c.paths_ordinary (le_of_not_gt fun hu => h (Or.inl hu))
  obtain ⟨Z,hZ,hRun,hCost,hProtec⟩ := hM c.Q c.scope (c.fixed \ R) c.X c.scope_pos
    (sdiff_subset.trans c.fixed_supported) c.external_supported hPath (c.between_of_subforest sdiff_subset)
  refine ⟨Z,hZ,hRun,?_,hProtec⟩
  simpa only [c.Q.shoreGraph_components_card _ _ (sdiff_subset.trans c.fixed_supported)] using hCost

theorem exceptional_rule {Y : Edges c.G} (hEx : c.exceptional) (hY : Y ⊆ c.X)
    (hCost : Y.card ≤ 4*(c.scopedGraph.components (c.fixed \ c.discard)).card)
    (hProtect : ∀ e ∈ c.X \ Y, c.Q.protectedLabel ((c.fixed \ c.discard) ∪ Y) e) :
    c.a.smallRule c.i c.A c.C Y ∅ ∧ ∀ u ∈ c.C, ∀ v ∈ c.C, c.G.joined (c.A ∪ Y) u v := by
  constructor
  · refine ⟨hY,empty_subset _,?_⟩
    rw [ite_eq_left (show rho < c.a.U c.i c.C ∨ rho < c.G.halfSlack c.a.x c.C ∨ c.C = univ from hEx)]
    refine ⟨eq_empty_iff_forall_notMem.mpr (fun e he => ?_),rfl,?_⟩
    · have hXY := (mem_filter.mp he).1
      have heY : e ∉ Y := fun heY => (mem_sdiff.mp hXY).2 (mem_union_right c.A heY)
      exact c.robust_prevents_exposure (c.reserve_mono hY) sdiff_subset
        (hProtect e (mem_sdiff.mpr ⟨(mem_sdiff.mp hXY).1,heY⟩)) he
    · have h : (Y.card : ℝ) ≤ 4*((c.scopedGraph.components (c.fixed \ c.discard)).card : ℝ) := by
        exact_mod_cast hCost
      exact h.trans (mul_le_mul_of_nonneg_left c.split_components_bound (by norm_num))
  · apply c.connects_of_flat_crossings
    intro S hS hCross
    obtain ⟨e,he⟩ := hCross
    have hFlat := c.projected_flat hS
    have hRob := hProtect e ((c.G.mem_cut_iff _ _ _).mp he).1
    have hC : e ∈ c.Q.cut (c.X \ Y) (c.shore S) := by rwa [c.a.workingGraph_cut c.n_pos _ hFlat]
    have hcard := (c.Q.robust_crossing_cut hRob ((c.Q.mem_cut_iff _ _ _).mp hC).2).trans
      (card_le_card (c.projected_cut_subset Y (sdiff_subset : c.fixed \ c.discard ⊆ c.fixed) hFlat))
    rw [c.G.cut_union,hS,empty_union] at hcard
    exact card_pos.mp ((by decide : 0 < 2).trans_le hcard)

theorem ordinary_rule {Y Z : Edges c.G} (hEx : ¬ c.exceptional) (hL : (c.kids.card : ℕ) ≤ largeL)
    (hY : c.SparseResult Y) (hZ : Z ⊆ c.X) (hCost : Z.card ≤ 4*(c.scopedGraph.components c.fixed).card)
    (hProtect : ∀ e ∈ c.X \ Z, c.Q.protectedLabel (c.fixed ∪ Z) e) :
    c.a.smallRule c.i c.A c.C Y Z ∧ ∀ u ∈ c.C, ∀ v ∈ c.C, c.G.joined (c.A ∪ Y) u v := by
  constructor
  · refine ⟨hY.subset,hZ,?_⟩
    rw [ite_eq_right (show ¬ (rho < c.a.U c.i c.C ∨ rho < c.G.halfSlack c.a.x c.C ∨ c.C = univ) from hEx)]
    refine ⟨hY.count,hY.regular,fun S hS hc => hY.flatCuts S hS (hc.mono ?_),
      hCost.trans (by rw [c.scoped_components]; exact Nat.mul_le_mul_left _ hL),?_⟩
    · apply c.G.cut_mono
      exact fun _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,
        fun hY => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_union_right _ hY)⟩
    · apply eq_empty_iff_forall_notMem.mpr
      intro e he
      rw [union_assoc] at he
      have heX := (mem_filter.mp he).1
      have hnZ : e ∉ Z := fun heZ => (mem_sdiff.mp heX).2 (mem_union_right _ (mem_union_right _ heZ))
      have hRob := hProtect e (mem_sdiff.mpr ⟨(mem_sdiff.mp heX).1,hnZ⟩)
      exact c.robust_prevents_exposure (c.reserve_mono hY.subset) Subset.rfl
        (c.Q.robust_mono (union_subset_union Subset.rfl subset_union_right) hRob) he
  · exact c.connects_of_flat_crossings fun S hS hc =>
      card_pos.mp ((by decide : 0 < 2).trans_le (hY.flatCuts S hS hc))

end WeightedECSS.Graph.Climb.PurchaseSite
