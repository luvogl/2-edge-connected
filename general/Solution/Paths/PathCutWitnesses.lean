module

public import Solution.Paths.OverfullFamily
public import Solution.Paths.PruneLinks
public import Solution.Graph.ComponentEdges
import Mathlib.Tactic

/-! Inside an overfull family an irregular link would have been deleted.
Every retained regular link has a physical cut with exactly one path edge. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem component_side_of_cut_empty {P : Edges G} {C S : Shore G} (hC : C ∈ G.components P)
    (hcut : G.cut (G.componentEdges P C) S = ∅) : C ⊆ S ∨ Disjoint C S := by
  by_cases h : (C ∩ S).Nonempty
  · obtain ⟨u,hu⟩ := h
    have hu := mem_inter.mp hu
    left
    intro w hw
    exact ((G.joined_iff _ _ _).mp (G.joined_componentEdges_of_mem hC hu.1 hw) S hcut).mp hu.2
  · exact Or.inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))

theorem three_crossings_on_flat_shore {P Y : Edges G} {S : Finset (Shore G)}
    (_hS : S ⊆ G.components P)
    (hthree : ∀ A ⊆ S, A.Nonempty → A ≠ S →
      3 ≤ (G.cut (G.internal Y (S.biUnion id)) (A.biUnion id)).card)
    {T : Shore G} (hflat : ∀ C ∈ S, C ⊆ T ∨ Disjoint C T)
    (hn : (G.cut (G.internal Y (S.biUnion id)) T).Nonempty) :
    3 ≤ (G.cut (G.internal Y (S.biUnion id)) T).card := by
  let A := S.filter (· ⊆ T)
  let W := S.biUnion id
  let U := A.biUnion id
  let B := G.internal Y W
  have hU (v : V G) (hv : v ∈ W) : v ∈ U ↔ v ∈ T := by
    constructor
    · intro hu
      obtain ⟨C,hC,hvC⟩ := mem_biUnion.mp hu
      exact (mem_filter.mp hC).2 hvC
    · intro ht
      obtain ⟨C,hC,hvC⟩ := mem_biUnion.mp hv
      have hs := (hflat C hC).resolve_right (fun h => disjoint_left.mp h hvC ht)
      exact mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨hC,hs⟩,hvC⟩
  have heq : G.cut B T = G.cut B U := by
    ext e
    simp only [G.mem_cut_iff]
    constructor
    · rintro ⟨he,hsep⟩
      exact ⟨he,fun h => hsep ((hU _ (mem_filter.mp he).2.1).symm.trans
        (h.trans (hU _ (mem_filter.mp he).2.2)))⟩
    · rintro ⟨he,hsep⟩
      exact ⟨he,fun h => hsep ((hU _ (mem_filter.mp he).2.1).trans
        (h.trans (hU _ (mem_filter.mp he).2.2).symm))⟩
  have hA : A.Nonempty := by
    by_contra! hA
    have he := hn
    rw [heq,show U = ∅ by simp [U,hA]] at he
    simp [cut] at he
  have hneq : A ≠ S := by
    intro h
    have he := hn
    rw [heq,show U = W by simp only [U,W,h]] at he
    obtain ⟨e,he⟩ := he
    obtain ⟨he,hs⟩ := (G.mem_cut_iff _ _ _).mp he
    exact hs (iff_of_true (mem_filter.mp he).2.1 (mem_filter.mp he).2.2)
  rw [heq]
  exact hthree A (filter_subset _ _) hA hneq

theorem retained_overfull_witnesses {P X : Edges G} (hx : G.betweenChildren P X)
    {S : Finset (Shore G)} (hS : S ⊆ G.components P)
    (hthree : ∀ A ⊆ S, A.Nonempty → A ≠ S →
      3 ≤ (G.cut (G.internal (G.retainedPathLinks P X) (S.biUnion id)) (A.biUnion id)).card) :
    let Y := G.retainedPathLinks P X
    ∀ e ∈ G.internal Y (S.biUnion id), G.localTerminals P e ∧
      ∃ C ∈ S, ∃ f ∈ G.componentEdges P C, ∃ T : Shore G, G.cut P T = {f} ∧ G.cut Y T = {e} := by
  let Y := G.retainedPathLinks P X
  let B := G.internal Y (S.biUnion id)
  have hspec := G.retainedPathLinks_spec P X hx
  have hd : Disjoint P Y := disjoint_left.mpr fun e heP heY => hx e (hspec.1 heY) (G.joined_of_mem heP)
  intro effectiveY e he
  have heY : e ∈ Y := (mem_filter.mp he).1
  have hcutB (T : Shore G) (heT : e ∈ G.cut univ T) : (G.cut B T).Nonempty :=
    ⟨e,(G.mem_cut_iff _ _ _).mpr ⟨he,((G.mem_cut_iff _ _ _).mp heT).2⟩⟩
  have hycut (T : Shore G) (heT : e ∈ G.cut univ T)
      (hflat : ∀ C ∈ S, C ⊆ T ∨ Disjoint C T) : 2 ≤ (G.cut (Y.erase e) T).card := by
    have hh := G.three_crossings_on_flat_shore hS hthree hflat (hcutB T heT)
    have hb := card_le_card (G.cut_mono (filter_subset _ _) T : G.cut B T ⊆ G.cut Y T)
    change 3 ≤ (G.cut B T).card at hh
    change (G.cut B T).card ≤ (G.cut Y T).card at hb
    have hy : e ∈ G.cut Y T := (G.mem_cut_iff _ _ _).mpr ⟨heY,((G.mem_cut_iff _ _ _).mp heT).2⟩
    rw [G.cut_erase,card_erase_of_mem hy]
    omega
  have hreg : G.localTerminals P e := by
    by_contra hn
    apply (hspec.2.2 e heY).2 hn
    intro T heT hP
    apply hycut T heT
    intro C hC
    have hsub : G.cut (G.componentEdges P C) T ⊆ G.cut P T :=
      G.cut_mono (fun _ hf => (G.mem_componentEdges.mp hf).1) T
    rw [hP] at hsub
    exact G.component_side_of_cut_empty (hS hC) (subset_empty.mp hsub)
  refine ⟨hreg,?_⟩
  have hbad := (hspec.2.2 e heY).1 hreg
  unfold protectedLabel robust at hbad
  push Not at hbad
  obtain ⟨T,hsep,hcard⟩ := hbad
  change (G.cut (P ∪ Y.erase e) T).card < 2 at hcard
  have heT : e ∈ G.cut univ T := (G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,fun h => hsep.2 (h.mp hsep.1)⟩
  have hsplit : ∃ C ∈ S, ¬ (C ⊆ T ∨ Disjoint C T) := by
    by_contra! hflat
    exact hcard.not_ge ((hycut T heT hflat).trans (card_le_card (G.cut_mono subset_union_right T)))
  obtain ⟨C,hC,hflat⟩ := hsplit
  have hn : (G.cut (G.componentEdges P C) T).Nonempty :=
    nonempty_iff_ne_empty.mpr (fun h => hflat (G.component_side_of_cut_empty (hS hC) h))
  obtain ⟨f,hf⟩ := hn
  have hf1 : f ∈ G.cut P T := G.cut_mono (fun _ he => (G.mem_componentEdges.mp he).1) T hf
  have hfY : f ∉ Y := fun h => disjoint_left.mp hd (((G.mem_cut_iff _ _ _).mp hf1).1) h
  have hP : G.cut P T = {f} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hf1)
    have hh := card_le_card (G.cut_mono (subset_union_left : P ⊆ P ∪ Y.erase e) T)
    simp only [card_singleton]
    omega
  have hY₀ : G.cut (Y.erase e) T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have haY := (mem_erase.mp ((G.mem_cut_iff _ _ _).mp ha).1).2
    have hf' := G.cut_mono (subset_union_left : P ⊆ P ∪ Y.erase e) T hf1
    have ha' := G.cut_mono (subset_union_right : Y.erase e ⊆ P ∪ Y.erase e) T ha
    have hc := card_le_card (insert_subset hf' (singleton_subset_iff.mpr ha'))
    have hne : f ≠ a := by intro h; subst a; exact hfY haY
    rw [card_pair hne] at hc
    omega
  have heY' : e ∈ G.cut Y T := (G.mem_cut_iff _ _ _).mpr ⟨heY,((G.mem_cut_iff _ _ _).mp heT).2⟩
  rw [G.cut_erase] at hY₀
  have hY : G.cut Y T = {e} := by
    simpa [hY₀] using (insert_erase heY').symm
  exact ⟨C,hC,f,((G.mem_cut_iff _ _ _).mp hf).1,T,hP,hY⟩

end WeightedECSS.Graph
