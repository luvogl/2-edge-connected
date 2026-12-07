module

public import Model
import Solution.Graph.Connectivity
public import Solution.Graph.DegreeTrimming

/-! A single scan keeps free edges while both endpoints have room. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

@[expose] def keepPathEdge (A : Edges G) (e : E G) : Edges G :=
  if e ∈ G.free ∧ G.degree A (G.ends e).1 < 2 ∧ G.degree A (G.ends e).2 < 2 then insert e A else A

@[expose] def greedyPathTrim : Edges G :=
  G.free \ (List.ofFn fun e : E G => e).foldl G.keepPathEdge ∅

private lemma degree_le_of_subset {A B : Edges G} (h : A ⊆ B) (v : V G) :
    G.degree A v ≤ G.degree B v := card_le_card (cut_mono G h {v})

private lemma trimStep_spec {A : Edges G} (hA : A ⊆ G.free) (hdeg : ∀ v, G.degree A v ≤ 2) (e : E G) :
    A ⊆ G.keepPathEdge A e ∧ G.keepPathEdge A e ⊆ G.free ∧ (∀ v, G.degree (G.keepPathEdge A e) v ≤ 2) ∧
      (e ∈ G.free → e ∈ G.keepPathEdge A e ∨
        G.degree (G.keepPathEdge A e) (G.ends e).1 = 2 ∨ G.degree (G.keepPathEdge A e) (G.ends e).2 = 2) := by
  classical
  unfold keepPathEdge
  split
  · rename_i h
    refine ⟨subset_insert _ _,insert_subset h.1 hA,fun v => ?_,fun _ => Or.inl (mem_insert_self _ _)⟩
    by_cases hcross : ¬ ((G.ends e).1 ∈ ({v} : Shore G) ↔ (G.ends e).2 ∈ ({v} : Shore G))
    · have hv : v = (G.ends e).1 ∨ v = (G.ends e).2 := by
        by_contra hn
        push Not at hn
        exact hcross (by simp [Ne.symm hn.1,Ne.symm hn.2])
      have hvdeg : G.degree A v < 2 := hv.elim (fun he => he.symm ▸ h.2.1) (fun he => he.symm ▸ h.2.2)
      change (G.cut (insert e A) {v}).card ≤ 2
      rw [cut_insert,ite_eq_left hcross]
      exact (card_insert_le _ _).trans (by change G.degree A v+1 ≤ 2; omega)
    · change (G.cut (insert e A) {v}).card ≤ 2
      rw [cut_insert,ite_eq_right hcross]
      exact hdeg v
  · rename_i h
    refine ⟨Subset.rfl,hA,hdeg,fun he => Or.inr ?_⟩
    have h₁ := hdeg (G.ends e).1
    have h₂ := hdeg (G.ends e).2
    have hn : ¬ (G.degree A (G.ends e).1 < 2 ∧ G.degree A (G.ends e).2 < 2) := fun h' => h ⟨he,h'⟩
    push Not at hn
    omega

private lemma trimList_spec (edges : List (E G)) {A : Edges G} (hA : A ⊆ G.free)
    (hdeg : ∀ v, G.degree A v ≤ 2) :
    let B := edges.foldl G.keepPathEdge A
    A ⊆ B ∧ B ⊆ G.free ∧ (∀ v, G.degree B v ≤ 2) ∧
      ∀ e ∈ edges, e ∈ G.free → e ∈ B ∨ G.degree B (G.ends e).1 = 2 ∨ G.degree B (G.ends e).2 = 2 := by
  induction edges generalizing A with
  | nil => exact ⟨Subset.rfl,hA,hdeg,by simp⟩
  | cons e edges ih =>
    let C := G.keepPathEdge A e
    let B := edges.foldl G.keepPathEdge C
    obtain ⟨hAC,hC,hCdeg,hEdge⟩ := trimStep_spec G hA hdeg e
    obtain ⟨hCB,hB,hBdeg,hEdges⟩ := ih hC hCdeg
    refine ⟨hAC.trans hCB,hB,hBdeg,fun f hf hff => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · rcases hEdge hff with he | h₁ | h₂
      · exact Or.inl (hCB he)
      · exact Or.inr (Or.inl (le_antisymm (hBdeg _) (h₁ ▸ degree_le_of_subset G hCB _)))
      · exact Or.inr (Or.inr (le_antisymm (hBdeg _) (h₂ ▸ degree_le_of_subset G hCB _)))
    · exact hEdges f hf hff

lemma greedyPathTrim_spec (hforest : G.forest G.free) (hloop : ∀ e ∈ G.free, (G.ends e).1 ≠ (G.ends e).2) :
    G.greedyPathTrim ⊆ G.free ∧ G.paths (G.free \ G.greedyPathTrim) ∧
      G.greedyPathTrim.card ≤ G.degreeExcess G.free := by
  classical
  let B := (List.ofFn fun e : E G => e).foldl G.keepPathEdge ∅
  obtain ⟨_,hB,hdeg,hsat⟩ := trimList_spec G (List.ofFn fun e : E G => e) (empty_subset G.free)
    (fun v => by simp [degree,cut])
  let R := G.greedyPathTrim
  have hR : R = G.free \ B := rfl
  have hEq : G.free \ R = B := by rw [hR,Finset.sdiff_sdiff_eq_self hB]
  have hpaths : G.paths (G.free \ R) := by
    rw [hEq]
    exact ⟨forest_mono G hforest hB,hdeg⟩
  let owner (e : E G) := if G.degree B (G.ends e).1 = 2 then (G.ends e).1 else (G.ends e).2
  have hcharge (e : E G) (he : e ∈ R) : G.degree B (owner e) = 2 ∧ e ∈ G.cut R {owner e} := by
    obtain ⟨heF,heB⟩ := mem_sdiff.mp (hR ▸ he)
    have h := (hsat e (by simp [List.mem_ofFn]) heF).resolve_left heB
    change G.degree B (G.ends e).1 = 2 ∨ G.degree B (G.ends e).2 = 2 at h
    have hn := hloop e heF
    by_cases h₁ : G.degree B (G.ends e).1 = 2
    · exact ⟨by simp [owner,h₁],(mem_cut_iff G R {owner e} e).mpr ⟨he,by simp [owner,h₁,Ne.symm hn]⟩⟩
    · exact ⟨by simp [owner,h₁,h.resolve_left h₁],(mem_cut_iff G R {owner e} e).mpr ⟨he,by simp [owner,h₁,hn]⟩⟩
  have hsplit : R ∪ B = G.free := by rw [hR,sdiff_union_of_subset hB]
  have hSum (v : V G) : G.degree R v + G.degree B v = G.degree G.free v := by
    have hdisj : Disjoint R B := hR.symm ▸ sdiff_disjoint
    have hcut : Disjoint (G.cut R {v}) (G.cut B {v}) :=
      hdisj.mono (filter_subset _ _) (filter_subset _ _)
    unfold degree
    rw [← card_union_of_disjoint hcut,← cut_union,hsplit]
  refine ⟨(show R ⊆ G.free from hR.symm ▸ sdiff_subset),hpaths,?_⟩
  change R.card ≤ G.degreeExcess G.free
  rw [card_eq_sum_card_fiberwise (f := owner) (t := univ) (fun _ _ => mem_univ _),degreeExcess]
  apply sum_le_sum
  intro v _
  let fiber := R.filter fun e => owner e = v
  rcases fiber.eq_empty_or_nonempty with h | ⟨e,he⟩
  · change fiber.card ≤ _
    simp [h]
  · have hcard : fiber.card ≤ G.degree R v := by
      apply card_le_card
      intro f hf
      obtain ⟨hfR,hfv⟩ := mem_filter.mp hf
      exact hfv ▸ (hcharge f hfR).2
    obtain ⟨heR,hev⟩ := mem_filter.mp he
    have hsat := hev ▸ (hcharge e heR).1
    have hsum := hSum v
    change fiber.card ≤ _
    omega

end BoundedWeights.Graph
