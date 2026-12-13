module

public import Solution.Ascending.TraceExtension
import Solution.Ascending.SmallFresh
import Solution.Ascending.WorkingScope
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Assemble disjoint local purchases into a connected prefix one band longer. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

structure LocalPurchase (G : Graph) where
  bought : Edges G
  stored : Edges G
  connectors : Edges G

@[expose] def LocalPurchase.empty (G : Graph) : LocalPurchase G := ⟨∅,∅,∅⟩

@[expose] def localRule (t : Trace G) (i : ℕ) (C : Shore G) (b : LocalPurchase G) : Prop :=
  let A := t.entry i
  if a.large i C then
    b.stored = ∅ ∧ a.largeRule i A C (C ∈ t.saving i) b.bought b.connectors ∧
      (b.bought.card : ℝ) ≤ a.largeBudget i C (C ∈ t.saving i)
  else b.connectors = ∅ ∧
    if (a.kids i C).card < 2 then b.bought = ∅ ∧ b.stored = ∅
    else a.smallRule i A C b.bought b.stored

private theorem local_subset {t : Trace G} {i : ℕ} {C : Shore G} {b : LocalPurchase G}
    (h : a.localRule t i C b) : b.bought ⊆ a.external i C := by
  unfold localRule at h
  split at h
  · exact h.2.1.1
  · split at h
    · rw [h.2.1]
      exact empty_subset _
    · exact h.2.1

theorem unary_conn {i : ℕ} {C : Shore G} {A : Edges G} (ha : a.valid) (hp : a.prefixOK i A)
    (hC : C ∈ a.parts (i+1)) (h : (a.kids i C).card < 2) :
    ∀ u ∈ C, ∀ v ∈ C, G.joined A u v := by
  have hX := a.external_eq_empty_of_few_kids ha hC h
  have hp := a.external_connects_parent ha hp hC
  rwa [hX,union_empty] at hp

@[expose] def boughtBand (t : Trace G) (i : ℕ) (buy : Shore G → LocalPurchase G) : Edges G :=
  t.entry i ∪ (a.parts (i+1)).biUnion fun C => (buy C).bought

theorem purchase_band {t : Trace G} {i : ℕ} (hReady : a.ready t i) (buy : Shore G → LocalPurchase G)
    (hBuy : ∀ C ∈ a.parts (i+1), a.localRule t i C (buy C))
    (hConn : ∀ C ∈ a.parts (i+1), ∀ u ∈ C, ∀ v ∈ C, G.joined (t.entry i ∪ (buy C).bought) u v) :
    let B := a.boughtBand t i buy
    let u := a.extendBand i t B (fun C => (buy C).stored) (fun C => (buy C).connectors)
    a.bandStep u i ∧ a.plan u ∧ a.history u (i+1) := by
  let A := t.entry i
  let P := (univ : Edges G) \ a.rest (i+1)
  let Y := (a.parts (i+1)).biUnion (fun C => (buy C).bought)
  let B := A ∪ Y
  let u := a.extendBand i t B (fun C => (buy C).stored) (fun C => (buy C).connectors)
  have ha := hReady.1
  have hp := hReady.2.2.2.2.2.1
  have hy : ∀ C ∈ a.parts (i+1), (buy C).bought ⊆ a.external i C := fun C hC => a.local_subset (hBuy C hC)
  have hY : Y ⊆ (a.parts (i+1)).biUnion (a.external i) := by
    intro e he
    obtain ⟨C,hC,he⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨C,hC,hy C hC he⟩
  have hNow : Y ⊆ a.now i := by
    intro e he
    obtain ⟨C,_,he⟩ := mem_biUnion.mp (hY he)
    exact (mem_filter.mp (mem_filter.mp he).1).1
  have hA : A ⊆ P := by
    intro e he
    refine mem_sdiff.mpr ⟨mem_univ _,fun h => disjoint_left.mp hp.2.1 he (a.rest_succ_subset ha i h)⟩
  have hYP : Y ⊆ P := by
    intro e he
    have hn := hNow he
    rw [a.band_eq_rest_diff] at hn
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hn).2⟩
  have hDis : Disjoint A Y := disjoint_left.mpr fun e he heY => by
    have heN := hNow heY
    rw [a.band_eq_rest_diff] at heN
    exact disjoint_left.mp hp.2.1 he (mem_sdiff.mp heN).1
  have hB : B ⊆ P := union_subset hA hYP
  have hComponents : G.components B = a.parts (i+1) := by
    have hJ (u v : V G) : G.joined B u v ↔ G.joined P u v := by
      refine ⟨G.joined_mono hB,fun h => ?_⟩
      let C := G.component P u
      have hC : C ∈ a.parts (i+1) := (G.mem_components_iff _ _).mpr ⟨u,rfl⟩
      have hu : u ∈ C := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
      have hv : v ∈ C := (G.mem_component_iff _ _ _).mpr h
      have hsub : (buy C).bought ⊆ Y := fun e he => mem_biUnion.mpr ⟨C,hC,he⟩
      exact G.joined_mono (union_subset_union Subset.rfl hsub) (hConn C hC u hu v hv)
    change G.components B = G.components P
    unfold components component
    simp only [hJ]
  have hDiff : B \ A = Y := by
    ext e
    simp only [B,mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun he => ⟨Or.inr he,fun ha => disjoint_left.mp hDis ha he⟩⟩
  have hLocal (C : Shore G) (hC : C ∈ a.parts (i+1)) : G.internal (B \ A) C = (buy C).bought := by
    rw [hDiff]
    ext e
    constructor
    · intro he
      obtain ⟨hEY,hLeft,_⟩ := mem_filter.mp he
      obtain ⟨D,hD,hED⟩ := mem_biUnion.mp hEY
      have hLeftD := (mem_filter.mp (mem_filter.mp (hy D hD hED)).1).2.1
      have heq : D = C := by
        by_contra hn
        exact disjoint_left.mp (G.components_disjoint P D hD C hC hn) hLeftD hLeft
      exact heq ▸ hED
    · intro he
      have h := (mem_filter.mp (mem_filter.mp (hy C hC he)).1).2
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨C,hC,he⟩,h⟩
  have hReady' : a.ready u i := a.extendBand_ready i t B _ _ hReady
  have hStep : a.bandStep u i := by
    have hDis' : Disjoint B (a.rest (i+1)) := disjoint_left.mpr fun e he hr => (mem_sdiff.mp (hB he)).2 hr
    have hBu : u.bought (i+1) = B := by simp [u,extendBand]
    have hFlag : u.flags (i+1) = a.nextFlags i (t.flags i) (t.saving i) := by simp [u,extendBand]
    have hFlag' : u.flags i = t.flags i := by simp [u,extendBand,Function.update_of_ne (by omega : i ≠ i+1)]
    have hStore (C : Shore G) : u.stored i C = (buy C).stored := by simp [u,extendBand]
    have hConnect (C : Shore G) : u.connectors i C = (buy C).connectors := by simp [u,extendBand]
    have hEntry : u.entry i = A := rfl
    have hSaving : u.saving i = t.saving i := rfl
    unfold bandStep
    simp only [hBu,hFlag,hFlag',hStore,hConnect,hEntry,hSaving]
    refine ⟨subset_union_left,hDiff.symm ▸ hY,⟨hp.1.trans subset_union_left,hDis',hComponents⟩,trivial,?_⟩
    intro C hC
    rw [hLocal C hC]
    exact hBuy C hC
  exact ⟨hStep,hReady'.2.1,a.history_succ hReady' hStep⟩

end WeightedECSS.Graph.Climb
