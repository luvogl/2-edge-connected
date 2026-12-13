module

public import Solution.Frontier.CanonicalQuotient
public import Solution.Frontier.DeficiencyDetection
public import Solution.Frontier.MinimalDemands
import Mathlib.Tactic

/-! Extend the price hierarchy by the heavy subdivision vertices. For
each exposure guess, retain the selectable stops and include all
singleton columns so the leaf order distinguishes every vertex. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput
open Graph

variable (a : FrontierInput)

@[expose] def heavyLabels : Edges a.G :=
  (a.G.internal univ a.C).filter (fun e => (98 : ℚ)/100 ≤ a.g e)

lemma heavy_inside : a.heavyLabels ⊆ a.G.internal univ a.C := filter_subset _ _

@[reducible, expose] def subdivision : SubdivisionInput :=
  ⟨a.G,a.heavyLabels,a.g,fun e => Rat.cast_nonneg.mp (a.boxed.1 e).1⟩

abbrev Expanded := subdivided a.G a.heavyLabels
abbrev capacity := subdividedPoint a.G a.heavyLabels (realPoint a.g)

@[expose] def expandedRoot : Shore a.Expanded := extendedShore a.G a.heavyLabels a.C

@[expose] def physicalStops : Finset (Shore a.G) :=
  (a.G.clusters a.d).filter fun F =>
    F ⊂ a.C ∧ (F.card = 1 ∨ ∃ s ∈ a.table, a.G.canStop a.C a.X F s)

@[expose] def artificialStops : Finset (Shore a.Expanded) := subdivisionStops a.G a.heavyLabels univ

@[expose] def possible : Finset (Shore a.Expanded) :=
  a.physicalStops.image (extendedShore a.G a.heavyLabels) ∪ a.artificialStops

@[expose] def exposed (F : Shore a.Expanded) : Prop :=
  (8 : ℝ)/10 ≤ crossingMass a.Expanded a.capacity F (univ \ a.expandedRoot)

@[expose] def allowed (guess : Finset (Shore a.Expanded)) : Finset (Shore a.Expanded) :=
  a.possible.filter (fun F => (∀ H ∈ guess, ¬ H ⊂ F ∧ ¬ F ⊂ H) ∧ (a.exposed F → F ∈ guess))

@[expose] def columns (guess : Finset (Shore a.Expanded)) : Finset (Shore a.Expanded) :=
  a.allowed guess ∪ a.expandedRoot.image (fun v => {v})

@[expose] def detects (F : Shore a.Expanded) : DeficiencyInput := ⟨a.subdivision,a.expandedRoot,F⟩

@[expose] def tested (guess : Finset (Shore a.Expanded)) : Finset (Shore a.Expanded) :=
  (a.allowed guess).filter (fun F => (1 < F.card ∨ F ∈ a.artificialStops) ∧ (a.detects F).reply.isSome)

lemma expanded_nonneg (e : E a.Expanded) : 0 ≤ a.capacity e := by
  let i := a.G.bidirectedArc e
  change 0 ≤ (if i.1 ∈ a.heavyLabels ∨ i.2 = false then realPoint a.g i.1 else 0)
  split
  · exact (a.boxed.1 _).1
  · rfl

lemma heavy_mass (e : E a.G) (he : e ∈ a.heavyLabels) : (98 : ℝ)/100 ≤ realPoint a.g e := by
  have h : (98 : ℚ)/100 ≤ a.g e := (mem_filter.mp he).2
  have hR := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hR
  exact hR

lemma expanded_border : borderMass a.Expanded a.capacity a.expandedRoot ≤ 201/100 := by
  unfold expandedRoot
  rw [extended_border]
  exact a.cluster_border

lemma expanded_lower (F : Shore a.Expanded) (hF : a.Expanded.proper F) :
    (196 : ℝ)/100 ≤ borderMass a.Expanded a.capacity F :=
  expanded_cut_lower _ _ _ (fun e => (a.boxed.1 e).1) a.boxed.2 a.heavy_mass F hF

lemma extended_singleton (v : V a.G) :
    extendedShore a.G a.heavyLabels {v} = {originalVertex a.G a.heavyLabels v} := by
  ext w
  rcases expanded_vertex_cases a.G a.heavyLabels w with ⟨x,rfl⟩ | ⟨e,he,rfl⟩
  · rw [original_mem_extended,mem_singleton,mem_singleton,(originalVertex_injective a.G a.heavyLabels).eq_iff]
  · have hNe := middleVertex_not_original a.G a.heavyLabels e he v
    rw [middle_mem_extended,mem_singleton]
    refine iff_of_false ?_ hNe
    intro h
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp h).2
    exact a.normal.2 e ((mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm)

lemma possible_nonempty {H : Shore a.Expanded} (h : H ∈ a.possible) : H.Nonempty := by
  rcases mem_union.mp h with h | h
  · obtain ⟨F,hF,rfl⟩ := mem_image.mp h
    exact extended_nonempty (a.G.cluster_nonempty (mem_filter.mp hF).1)
  · obtain ⟨e,_,rfl⟩ := mem_image.mp h
    exact singleton_nonempty _

lemma possible_inside {H : Shore a.Expanded} (h : H ∈ a.possible) : H ⊆ a.expandedRoot := by
  rcases mem_union.mp h with h | h
  · obtain ⟨F,hF,rfl⟩ := mem_image.mp h
    exact extendedShore_mono _ _ (mem_filter.mp hF).2.1.le
  · obtain ⟨e,_,rfl⟩ := mem_image.mp h
    exact singleton_subset_iff.mpr ((middle_mem_extended _ _ _ _ _).mpr (a.heavy_inside e.property))

lemma physical_border {F : Shore a.G} (hF : F ∈ a.physicalStops) (h1 : F.card ≠ 1) :
    borderMass a.G (realPoint a.g) F ≤ 201/100 := by
  obtain ⟨hC,hP,hE⟩ := mem_filter.mp hF
  obtain ⟨s,hs,hStop⟩ := hE.resolve_left h1
  have hI := (a.stateTable s hs).2.1.2.2
  have hEq : s.cluster = F := hStop.1
  rw [hEq,ite_eq_right (fun h => (h ▸ hP).not_ge (subset_univ _))] at hI
  exact hI.1

lemma artificial_border {F : Shore a.Expanded} (hF : F ∈ a.artificialStops) :
    borderMass a.Expanded a.capacity F ≤ 201/100 := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp hF
  rw [middle_border]
  linarith only [(a.boxed.1 e.val).2]

lemma possible_border {H : Shore a.Expanded} (h : H ∈ a.possible) (h1 : H.card ≠ 1) :
    borderMass a.Expanded a.capacity H ≤ 201/100 := by
  rcases mem_union.mp h with h | h
  · obtain ⟨F,hF,rfl⟩ := mem_image.mp h
    rw [extended_border]
    apply a.physical_border hF
    intro hN
    obtain ⟨v,rfl⟩ := card_eq_one.mp hN
    exact h1 (by rw [a.extended_singleton]; simp)
  · exact a.artificial_border h

lemma possible_laminar {F D : Shore a.Expanded} (hF : F ∈ a.possible) (hD : D ∈ a.possible) :
    Disjoint F D ∨ F ⊆ D ∨ D ⊆ F := by
  have hS (v : V a.Expanded) (W : Shore a.Expanded) : Disjoint {v} W ∨ ({v} : Shore a.Expanded) ⊆ W := by
    by_cases h : v ∈ W
    · exact Or.inr (singleton_subset_iff.mpr h)
    · exact Or.inl (disjoint_singleton_left.mpr h)
  rcases mem_union.mp hF with hF | hF
  · obtain ⟨V,hV,rfl⟩ := mem_image.mp hF
    rcases mem_union.mp hD with hD | hD
    · obtain ⟨W,hW,rfl⟩ := mem_image.mp hD
      rcases a.G.clusters_laminar (mem_filter.mp hV).1 (mem_filter.mp hW).1 with hd | hs | hs
      · exact Or.inl (extendedShore_disjoint _ _ hd)
      · exact Or.inr (Or.inl (extendedShore_mono _ _ hs))
      · exact Or.inr (Or.inr (extendedShore_mono _ _ hs))
    · obtain ⟨e,_,rfl⟩ := mem_image.mp hD
      exact (hS _ _).elim (fun h => Or.inl h.symm) (fun h => Or.inr (Or.inr h))
  · obtain ⟨e,_,rfl⟩ := mem_image.mp hF
    exact (hS _ _).elim Or.inl (fun h => Or.inr (Or.inl h))

@[reducible, expose] def demandFamily (guess : Finset (Shore a.Expanded)) : CandidateDemands a.Expanded a.capacity a.expandedRoot where
  columns := a.columns guess
  tested := a.tested guess
  tested_columns := fun F h => mem_union_left _ (mem_filter.mp h).1
  split F h := (a.detects F).reply.get (mem_filter.mp h).2.2
  nonempty F h := by
    rcases mem_union.mp h with h | h
    · exact a.possible_nonempty (mem_filter.mp h).1
    · obtain ⟨v,_,rfl⟩ := mem_image.mp h
      exact singleton_nonempty _
  inside F h := by
    rcases mem_union.mp h with h | h
    · exact a.possible_inside (mem_filter.mp h).1
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact singleton_subset_iff.mpr hv
  laminar F hF D hD := by
    have single (v : V a.Expanded) (H : Shore a.Expanded) : Disjoint {v} H ∨ ({v} : Shore a.Expanded) ⊆ H := by
      by_cases h : v ∈ H
      · exact Or.inr (singleton_subset_iff.mpr h)
      · exact Or.inl (disjoint_singleton_left.mpr h)
    rcases mem_union.mp hF with h | h
    · rcases mem_union.mp hD with h' | h'
      · exact a.possible_laminar (mem_filter.mp h).1 (mem_filter.mp h').1
      · obtain ⟨v,_,rfl⟩ := mem_image.mp h'
        exact (single v F).elim (fun h => Or.inl h.symm) (fun h => Or.inr (Or.inr h))
    · obtain ⟨v,_,rfl⟩ := mem_image.mp h
      exact (single v D).elim Or.inl (fun h => Or.inr (Or.inl h))
  column_bound F h := by
    rcases mem_union.mp h with h | h
    · by_cases hOne : F.card = 1
      · exact Or.inl hOne
      · exact Or.inr (a.possible_border (mem_filter.mp h).1 hOne)
    · obtain ⟨v,_,rfl⟩ := mem_image.mp h
      exact Or.inl (card_singleton v)
  tested_bound F h := by
    rcases (mem_filter.mp h).2.1 with hBig | hArt
    · exact a.possible_border (mem_filter.mp (mem_filter.mp h).1).1 (ne_of_gt hBig)
    · exact a.artificial_border hArt
  lightly_exposed F hF D hD hSub := by
    apply lt_of_not_ge
    intro h
    have hGuess : F ∈ guess := (mem_filter.mp (mem_filter.mp hF).1).2.2 h
    exact ((mem_filter.mp (mem_filter.mp hD).1).2.1 F hGuess).2 hSub
  cluster_border := a.expanded_border
  nonneg := a.expanded_nonneg
  cut_lower := a.expanded_lower

theorem guess_for_partition {F : Finset (Shore a.Expanded)} (hF : F ⊆ a.possible) (h : Partition a.expandedRoot F) :
    ∃ B, B ⊆ a.possible ∧ B.card ≤ 2 ∧ F ⊆ a.allowed B := by
  let B := F.filter a.exposed
  have hB : B ⊆ F := filter_subset _ _
  refine ⟨B,hB.trans hF,?_,?_⟩
  · exact at_most_two_exposed a.capacity a.expanded_border a.expanded_nonneg
      (fun A hA => h.inside (hB hA)) (fun A hA D hD => h.disjoint A (hB hA) D (hB hD))
      (fun A hA => (mem_filter.mp hA).2)
  · intro U hU
    refine mem_filter.mpr ⟨hF hU,?_,fun hExp => mem_filter.mpr ⟨hU,hExp⟩⟩
    intro A hA
    have hn (he : A ≠ U) := h.disjoint A (hB hA) U hU he
    refine ⟨fun hSub => ?_,fun hSub => ?_⟩
    · obtain ⟨v,hv⟩ := h.nonempty A (hB hA)
      exact disjoint_left.mp (hn hSub.ne) hv (hSub.le hv)
    · obtain ⟨v,hv⟩ := h.nonempty U hU
      exact disjoint_left.mp (hn hSub.ne.symm) (hSub.le hv) hv

end WeightedECSS.Frontier.FrontierInput
