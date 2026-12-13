module

public import Solution.Banks.CyclePurchaseCore
public import Solution.Banks.ProtectedMerger
public import Solution.Banks.ScopedCertificate
import all Solution.Banks.CyclePurchaseCore
import all Solution.Banks.ResidualBudget
import all Solution.Banks.BankScope
import all Solution.Banks.BankWeights
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import all Solution.Graph.ShoreGraph
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.RestrictedComponents
import Mathlib.Tactic

/-! The certificate sees the scoped graph with the completed bridgeless blocks contracted. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

@[reducible] private def CyclePurchaseInput.scopedGraph (c : CyclePurchaseInput) : Graph :=
  c.p.G.shoreGraph c.p.C (card_pos.mpr c.p.scope_nonempty)

private def CyclePurchaseInput.scopedOld (c : CyclePurchaseInput) : Edges c.p.G :=
  c.p.G.internal c.p.F c.p.C

private def CyclePurchaseInput.scopedInstalled (c : CyclePurchaseInput) : Edges c.p.G :=
  c.scopedOld ∪ c.core

private def CyclePurchaseInput.splitOld (c : CyclePurchaseInput) : Edges c.p.G :=
  c.scopedOld \ c.p.R

@[reducible] private def CyclePurchaseInput.certGraph (c : CyclePurchaseInput) : Graph :=
  c.scopedGraph.collapsedGraph c.scopedInstalled

private def CyclePurchaseInput.certForest (c : CyclePurchaseInput) : Edges c.p.G :=
  c.certGraph.componentCandidates ∅ c.splitOld

private def CyclePurchaseInput.certCandidates (c : CyclePurchaseInput) : Edges c.p.G :=
  c.certGraph.componentCandidates c.certForest c.p.X

private theorem CyclePurchaseInput.core_supported (c : CyclePurchaseInput) : c.core ⊆ c.p.G.internal univ c.p.C :=
  c.core_candidates.trans c.p.valid.2.2.2.2.1

private theorem CyclePurchaseInput.core_internal (c : CyclePurchaseInput) :
    c.scopedInstalled = c.p.G.internal c.installed c.p.C := by
  have hh : c.p.G.internal c.core c.p.C = c.core :=
    filter_eq_self.mpr fun e he => (mem_filter.mp (c.core_supported he)).2
  change c.p.G.internal c.p.F c.p.C ∪ c.core = c.p.G.internal (c.p.F ∪ c.core) c.p.C
  rw [internal_union,hh]

private theorem CyclePurchaseInput.scoped_installed_supported (c : CyclePurchaseInput) :
    c.scopedInstalled ⊆ c.p.G.internal univ c.p.C := by
  rw [c.core_internal]
  exact filter_subset_filter _ (subset_univ _)

private theorem CyclePurchaseInput.scoped_core_absorbed (c : CyclePurchaseInput) :
    c.scopedGraph.absorbsPurchasedChildren c.scopedOld c.core := by
  let p := c.p
  let Q := c.scopedGraph
  let hC : 0 < p.C.card := card_pos.mpr p.scope_nonempty
  have hScope : c.scopedOld ⊆ p.G.internal univ p.C := filter_subset_filter _ (subset_univ _)
  have hScopeEdges {e : E p.G} (he : e ∈ c.core) :=
    p.G.supports_ends c.core_supported he
  intro e he u hu v hv
  have hES := hScopeEdges he
  let u' := p.G.shoreVertex p.C u
  let v' := p.G.shoreVertex p.C v
  have hUV (w : V Q) (hw : w ∈ Q.component c.scopedOld (Q.ends e).1 ∪ Q.component c.scopedOld (Q.ends e).2) :
      p.G.shoreVertex p.C w ∈
        p.G.component p.F (p.G.ends e).1 ∪ p.G.component p.F (p.G.ends e).2 := by
    have hw' : p.G.shoreIndex p.C hC (p.G.shoreVertex p.C w) = w := p.G.shoreIndex_shoreVertex p.C hC w
    rcases mem_union.mp hw with hh | hh
    · have hJ := (Q.mem_component_iff _ _ _).mp hh
      have h := (p.G.shoreGraph_joined p.C hC hScope hES.1 (p.G.shoreVertex_mem p.C w)).mp (by rw [hw']; exact hJ)
      exact mem_union_left _ ((p.G.mem_component_iff _ _ _).mpr (p.G.joined_mono (filter_subset _ _) h))
    · have hJ := (Q.mem_component_iff _ _ _).mp hh
      have h := (p.G.shoreGraph_joined p.C hC hScope hES.2 (p.G.shoreVertex_mem p.C w)).mp (by rw [hw']; exact hJ)
      exact mem_union_right _ ((p.G.mem_component_iff _ _ _).mpr (p.G.joined_mono (filter_subset _ _) h))
  have h := c.robust_on_purchase he u' (hUV u hu) v' (hUV v hv)
  have hLift : p.G.robust (p.G.internal c.installed p.C) u' v' := by
    intro S hS
    have huC : u' ∈ p.C := p.G.shoreVertex_mem _ u
    have hvC : v' ∈ p.C := p.G.shoreVertex_mem _ v
    have hSep : p.G.separates (S ∩ p.C) u' v' := by simpa only [separates,mem_inter,huC,hvC,and_true] using hS
    have hCut : p.G.cut c.installed (S ∩ p.C) = p.G.cut (p.G.internal c.installed p.C) S := by
      ext f
      constructor
      · intro hf
        obtain ⟨hf,hCross⟩ := (p.G.mem_cut_iff _ _ _).mp hf
        have hInside : (p.G.ends f).1 ∈ p.C ↔ (p.G.ends f).2 ∈ p.C :=
          p.G.componentEnds p.scope_component ((union_subset_union Subset.rfl c.core_candidates) hf)
        by_cases hL : (p.G.ends f).1 ∈ p.C
        · have hR := hInside.mp hL
          exact (p.G.mem_cut_iff _ _ _).mpr ⟨mem_filter.mpr ⟨hf,hL,hR⟩,
            by simpa only [mem_inter,hL,hR,and_true] using hCross⟩
        · have hR : (p.G.ends f).2 ∉ p.C := fun h => hL (hInside.mpr h)
          exfalso
          exact hCross (by simp [hL,hR])
      · intro hf
        obtain ⟨hf,hCross⟩ := (p.G.mem_cut_iff _ _ _).mp hf
        obtain ⟨hf,hL,hR⟩ := mem_filter.mp hf
        exact (p.G.mem_cut_iff _ _ _).mpr ⟨hf,by simpa only [mem_inter,hL,hR,and_true] using hCross⟩
    exact hCut ▸ h (S ∩ p.C) hSep
  rw [← c.core_internal] at hLift
  have h' := (p.G.shoreGraph_robust p.C hC c.scoped_installed_supported
    (p.G.shoreVertex_mem _ u) (p.G.shoreVertex_mem _ v)).mpr hLift
  change Q.robust c.scopedInstalled (p.G.shoreIndex p.C hC (p.G.shoreVertex p.C u))
    (p.G.shoreIndex p.C hC (p.G.shoreVertex p.C v)) at h'
  rwa [p.G.shoreIndex_shoreVertex,p.G.shoreIndex_shoreVertex] at h'

private theorem CyclePurchaseInput.scoped_between (c : CyclePurchaseInput) :
    c.scopedGraph.betweenChildren c.scopedOld c.p.X := by
  intro e he hj
  let p := c.p
  have hx := p.G.supports_ends p.valid.2.2.2.2.1 he
  have hSupport : c.scopedOld ⊆ p.G.internal univ p.C := filter_subset_filter _ (subset_univ _)
  have h := (p.G.shoreGraph_joined _ _ hSupport hx.1 hx.2).mp hj
  exact p.data.between e he (p.G.joined_mono (filter_subset _ _) h)

private theorem CyclePurchaseInput.forest_eq (c : CyclePurchaseInput) :
    c.certForest = c.splitOld.filter (fun e => ¬ c.scopedGraph.protectedLabel c.scopedInstalled e) := by
  let Q := c.certGraph
  have empty_join (u v : V Q) : Q.joined ∅ u v ↔ u = v := by
    refine ⟨fun h => ?_,fun h => h ▸ Q.joined_refl _ _⟩
    have hCut : Q.cut ∅ {u} = ∅ := by simp [cut]
    exact (mem_singleton.mp (((Q.joined_iff _ _ _).mp h _ hCut).mp (mem_singleton_self _))).symm
  unfold CyclePurchaseInput.certForest componentCandidates
  apply Finset.filter_congr
  intro e _
  change (¬ Q.joined ∅ (Q.ends e).1 (Q.ends e).2) ↔ _
  rw [empty_join]
  exact not_congr (c.scopedGraph.collapsedVertex_eq_iff _ _ _)

private theorem CyclePurchaseInput.cert_paths (c : CyclePurchaseInput) : c.certGraph.paths c.certForest := by
  let Q := c.scopedGraph
  let p := c.p
  have hDeg (v : V Q) : Q.degree c.splitOld v ≤ 2 := by
    have hEq : c.splitOld = p.G.internal (p.F \ p.R) p.C := by
      ext e
      simp only [CyclePurchaseInput.splitOld,CyclePurchaseInput.scopedOld,mem_sdiff,internal,mem_filter]
      tauto
    have hSupport : c.splitOld ⊆ p.G.internal univ p.C := by
      rw [hEq]
      exact filter_subset_filter _ (subset_univ _)
    have h := p.G.shoreGraph_degree p.C (card_pos.mpr p.scope_nonempty) hSupport (p.G.shoreVertex_mem p.C v)
    rw [p.G.shoreIndex_shoreVertex] at h
    change Q.degree c.splitOld v = _ at h
    rw [h,hEq]
    exact (p.G.degree_mono (filter_subset _ _) _).trans
      (p.valid.2.2.2.2.2.2.2.1 _ (p.G.shoreVertex_mem _ v))
  have hOld : Q.forest c.scopedOld :=
    (p.G.shoreGraph_forest p.C (card_pos.mpr p.scope_nonempty) (filter_subset_filter _ (subset_univ _))).mpr
      (p.G.forest_mono p.valid.1 (filter_subset _ _))
  have hAbs := c.scoped_core_absorbed
  rw [c.forest_eq]
  exact Q.collapsedGraph_unprotected_paths c.scopedInstalled c.splitOld
    (sdiff_subset.trans subset_union_left) hDeg
    (fun e he hN u hU v hV => Q.untouched_child_robust_singleton hOld
      (fun e he => c.scoped_between e (c.core_candidates he)) hAbs (mem_sdiff.mp he).1 hN hU hV)

private theorem CyclePurchaseInput.cert_component_bound (c : CyclePurchaseInput) :
    ((c.certGraph.components c.certForest).card : ℝ) ≤ c.p.error := by
  let p := c.p
  let Q := c.scopedGraph
  let A := c.scopedInstalled
  let W := c.certForest
  let B := c.splitOld ∪ c.core
  have hBA : B ⊆ A := union_subset_union sdiff_subset Subset.rfl
  have hs : B ⊆ Q.protectedPart A ∪ W := by
    intro e he
    rcases mem_union.mp he with he | he
    · by_cases hp : Q.protectedLabel A e
      · exact mem_union_left _ ((Q.mem_protectedPart _ _).mpr ⟨hBA (mem_union_left _ he),hp⟩)
      · apply mem_union_right
        change e ∈ c.certForest
        rw [c.forest_eq]
        exact mem_filter.mpr ⟨he,hp⟩
    · have hL : (Q.ends e).1 ∈ Q.component c.scopedOld (Q.ends e).1 :=
        (Q.mem_component_iff _ _ _).mpr (Q.joined_refl _ _)
      have hR : (Q.ends e).2 ∈ Q.component c.scopedOld (Q.ends e).2 :=
        (Q.mem_component_iff _ _ _).mpr (Q.joined_refl _ _)
      exact mem_union_left _ ((Q.mem_protectedPart _ _).mpr ⟨mem_union_right _ he,c.scoped_core_absorbed e he
        _ (mem_union_left _ hL) _ (mem_union_right _ hR)⟩)
  have hDel : (A \ B).card ≤ p.R.card := by
    apply card_le_card
    intro e he
    obtain ⟨he,hNo⟩ := mem_sdiff.mp he
    have hOld := (mem_union.mp he).resolve_right (fun h => hNo (mem_union_right _ h))
    by_contra hn
    exact hNo (mem_union_left _ (mem_sdiff.mpr ⟨hOld,hn⟩))
  have hBound := Q.components_count_le_add_diff hBA
  have hMono := Q.components_card_antitone hs
  have hC := Q.collapsedGraph_components_card A W
  have hNat : (c.certGraph.components c.certForest).card ≤ (Q.components A).card + p.R.card := by
    change _ = (Q.components (Q.protectedPart A ∪ W)).card at hC
    change (c.certGraph.components c.certForest).card = _ at hC
    exact hC.le.trans (hMono.trans (hBound.trans (Nat.add_le_add_left hDel _)))
  have hCA := p.G.shoreGraph_components_card p.C (card_pos.mpr p.scope_nonempty) c.scoped_installed_supported
  change (Q.components A).card = _ at hCA
  have hScope : p.G.bankChildren (p.G.internal c.installed p.C) p.C = p.G.bankChildren c.installed p.C :=
    p.internal_preserves_scope (union_subset_union Subset.rfl c.core_candidates)
  rw [hCA,c.core_internal,hScope,p.scoped_count_eq c.core_joined_iff] at hNat
  have hDef := p.G.bank_components_bound p.F p.data.complementary p.C p.x p.nonneg p.cut_mass
  change _ ≤ 1 + p.totalDeficit p.data.complementary/2 at hDef
  have hReal : ((c.certGraph.components c.certForest).card : ℝ) ≤
      ((p.G.bankChildren (p.F ∪ p.data.complementary) p.C).card : ℝ) + p.R.card := by exact_mod_cast hNat
  change _ ≤ p.error
  unfold Problem.error
  linarith only [hReal,hDef,p.total_deficit_nonneg p.data.complementary,p.total_slack_nonneg]

private theorem CyclePurchaseInput.uncertified_absorbed (c : CyclePurchaseInput) {e : E c.p.G}
    (he : e ∈ c.p.X) (hn : e ∉ c.certCandidates) : c.p.G.protectedLabel c.installed e := by
  let p := c.p
  let G := p.G
  let Q := c.scopedGraph
  let u := (Q.ends e).1
  let v := (Q.ends e).2
  have hf : c.certGraph.joined c.certForest (c.certGraph.ends e).1 (c.certGraph.ends e).2 := by
    by_contra h
    exact hn (mem_filter.mpr ⟨he,h⟩)
  have h := (Q.collapsedGraph_joined c.scopedInstalled c.certForest u v).mp hf
  have hSub : Q.protectedPart c.scopedInstalled ∪ c.certForest ⊆ c.scopedInstalled := by
    refine union_subset (filter_subset _ _) ?_
    exact (filter_subset _ _).trans (sdiff_subset.trans subset_union_left)
  have hP := Q.new_join_is_robust c.scoped_core_absorbed (c.scoped_between e he) (Q.joined_mono hSub h)
  have hE := G.supports_ends p.valid.2.2.2.2.1 he
  have hA : c.scopedInstalled ⊆ c.installed := by rw [c.core_internal]; exact filter_subset _ _
  exact G.robust_mono hA
    ((G.shoreGraph_robust p.C _ c.scoped_installed_supported hE.1 hE.2).mp hP)

end WeightedECSS.Bank
