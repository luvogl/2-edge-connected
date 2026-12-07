module

public import Model
import Mathlib.Order.Prod.Lex.Basic
import Solution.Machines.MaskRanks

/-! Retain the first two edge labels in each bank under cost and label order. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

@[expose] def edgePriority (G : Graph) (e : E G) : ℚ ×ₗ E G := toLex (G.c e,e)

lemma edgePriority_injective (G : Graph) : Function.Injective (edgePriority G) :=
  fun _ _ h => congrArg (Prod.snd ∘ ofLex) h

lemma edgePriority_lt_iff (G : Graph) (e f : E G) :
    edgePriority G e < edgePriority G f ↔ G.c e < G.c f ∨ (G.c e = G.c f ∧ e < f) :=
  Prod.Lex.toLex_lt_toLex

@[expose] def cheapestLabels (G : Graph) (B : Edges G) : Edges G :=
  B.filter fun e => (B.filter fun f => edgePriority G f < edgePriority G e).card < 2

lemma cheapestLabels_subset (G : Graph) (B : Edges G) : cheapestLabels G B ⊆ B :=
  filter_subset _ _

private lemma key_rank_count (G : Graph) (B : Edges G) (e : E G) (he : e ∈ B) :
    ((B.image (edgePriority G)).sort).idxOf (edgePriority G e) =
      (B.filter fun f => edgePriority G f < edgePriority G e).card := by
  let A := B.image (edgePriority G)
  have hA : edgePriority G e ∈ A := mem_image_of_mem _ he
  change A.sort.idxOf (edgePriority G e) = _
  rw [idxOf_eq_countP_of_sorted (Finset.pairwise_sort _ _) ((Finset.mem_sort (· ≤ ·)).mpr hA),filter_lt_index]
  have hFilter : A.filter (· < edgePriority G e) =
      (B.filter fun f => edgePriority G f < edgePriority G e).image (edgePriority G) := by
    ext p
    simp only [A,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,he⟩
      exact ⟨i,⟨hi,he⟩,rfl⟩
    · rintro ⟨i,⟨hi,he⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,he⟩
  rw [hFilter,card_image_of_injective _ (edgePriority_injective G)]

private lemma cheapest_mem_take (G : Graph) (B : Edges G) (e : E G) :
    e ∈ cheapestLabels G B ↔ edgePriority G e ∈ ((B.image (edgePriority G)).sort.take 2) := by
  constructor
  · intro he
    obtain ⟨heB,hr⟩ := mem_filter.mp he
    rw [List.mem_take_iff_idxOf_lt ((Finset.mem_sort (· ≤ ·)).mpr (mem_image_of_mem _ heB)),
      key_rank_count G B e heB]
    exact hr
  · intro he
    have heA := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take he)
    obtain ⟨f,hf,h⟩ := mem_image.mp heA
    have heB := edgePriority_injective G h ▸ hf
    apply mem_filter.mpr
    refine ⟨heB,?_⟩
    rw [← key_rank_count G B e heB]
    exact (List.mem_take_iff_idxOf_lt ((Finset.mem_sort (· ≤ ·)).mpr heA)).mp he

lemma cheapestLabels_card (G : Graph) (B : Edges G) : (cheapestLabels G B).card ≤ 2 := by
  let keys := ((B.image (edgePriority G)).sort.take 2)
  have hSub : (cheapestLabels G B).image (edgePriority G) ⊆ keys.toFinset := by
    intro k hk
    obtain ⟨e,he,rfl⟩ := mem_image.mp hk
    exact List.mem_toFinset.mpr ((cheapest_mem_take G B e).mp he)
  rw [← card_image_of_injective _ (edgePriority_injective G)]
  exact (card_le_card hSub).trans ((List.toFinset_card_le (l := keys)).trans (by simp [keys]))

lemma two_cheapest_before (G : Graph) (B : Edges G) (e : E G)
    (he : e ∈ B) (h : e ∉ cheapestLabels G B) :
    ∃ i ∈ cheapestLabels G B, ∃ j ∈ cheapestLabels G B, i ≠ j ∧ G.c i ≤ G.c e ∧ G.c j ≤ G.c e := by
  classical
  let A := B.image (edgePriority G)
  let l := A.sort
  let k := edgePriority G e
  have hk : k ∈ l := (Finset.mem_sort (· ≤ ·)).mpr (mem_image_of_mem _ he)
  have hr : 2 ≤ l.idxOf k := by
    rw [key_rank_count G B e he]
    exact Nat.le_of_not_lt (fun hl => h (mem_filter.mpr ⟨he,hl⟩))
  have hl := List.idxOf_lt_length_of_mem hk
  have h0 : 0 < l.length := by omega
  have h1 : 1 < l.length := by omega
  have hM0 : l[0] ∈ A := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0)
  have hM1 : l[1] ∈ A := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h1)
  obtain ⟨i,hi,hi'⟩ := mem_image.mp hM0
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hM1
  have hMem {a : ℕ} (ha : a < l.length) (ha' : a < 2) : l[a] ∈ l.take 2 :=
    List.mem_take_iff_getElem.mpr ⟨a,by omega,by simp⟩
  have hle {a : ℕ} (ha : a < l.length) (ha' : a < l.idxOf k) : l[a] ≤ k := by
    have hSorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    exact List.getElem_idxOf hl ▸ List.pairwise_iff_getElem.mp hSorted a (l.idxOf k) ha hl ha'
  have hCost {a b : E G} (h : edgePriority G a ≤ edgePriority G b) : G.c a ≤ G.c b := by
    rcases Prod.Lex.toLex_le_toLex.mp h with h | h
    · exact h.le
    · exact h.1.le
  refine ⟨i,(cheapest_mem_take G B i).mpr (hi'.symm ▸ hMem h0 (by omega)),
    j,(cheapest_mem_take G B j).mpr (hj'.symm ▸ hMem h1 (by omega)),?_,
    hCost (hi'.symm ▸ hle h0 (by omega)),hCost (hj'.symm ▸ hle h1 (by omega))⟩
  intro hij
  have hh : l[0] = l[1] := hi'.symm.trans ((congrArg (edgePriority G) hij).trans hj')
  have hn := Finset.sort_nodup A (· ≤ ·)
  have hi0 : l.idxOf l[0] = 0 := hn.idxOf_getElem _ _
  have hi1 : l.idxOf l[1] = 1 := hn.idxOf_getElem _ _
  rw [hh,hi1] at hi0
  omega

end BoundedWeights
