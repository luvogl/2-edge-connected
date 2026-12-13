module

public import Solution.Paths.IntervalCover
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Disjoint witness triples control the number of banks spanned by long labels. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

variable {E : Type}

@[expose] def tripleCenters (lo hi : E → ℕ) (X : Finset E) : Finset ℕ :=
  X.biUnion fun e => Ioo (lo e) (hi e)

@[expose] def tripleBoundary (s : ℕ) : Finset ℕ := {s,s+1}

@[expose] def nearTriple (s t : ℕ) : Prop := s ≤ t+2 ∧ t ≤ s+2

@[expose] def addTriple (available chosen : Finset ℕ) (t : ℕ) : Finset ℕ :=
  if t ∈ available ∧ ∀ s ∈ chosen, ¬ nearTriple s t then insert t chosen else chosen

private theorem nearTriple_symm {s t : ℕ} (h : nearTriple s t) : nearTriple t s := ⟨h.2,h.1⟩

theorem addTriple_extends (available chosen : Finset ℕ) (t : ℕ) :
    chosen ⊆ addTriple available chosen t := by
  unfold addTriple
  split
  · exact subset_insert _ _
  · exact Subset.rfl

theorem greedy_triples_spec (A : Finset ℕ) (xs : List ℕ) (C : Finset ℕ) (hC : C ⊆ A)
    (hSep : (C : Set ℕ).Pairwise fun s t => ¬ nearTriple s t) :
    let S := xs.foldl (addTriple A) C
    C ⊆ S ∧ S ⊆ A ∧ (S : Set ℕ).Pairwise (fun s t => ¬ nearTriple s t) ∧
      ∀ t ∈ xs, t ∈ A → ∃ s ∈ S, nearTriple s t := by
  induction xs generalizing C with
  | nil => simpa only [List.foldl_nil,List.not_mem_nil,false_implies,implies_true, and_true] using
      (show C ⊆ C ∧ C ⊆ A ∧ (C : Set ℕ).Pairwise (fun s t => ¬ nearTriple s t) from ⟨Subset.rfl,hC,hSep⟩)
  | cons t xs ih =>
    let C' := addTriple A C t
    have hc : C ⊆ C' := addTriple_extends A C t
    have hGood : C' ⊆ A ∧ (C' : Set ℕ).Pairwise (fun s t => ¬ nearTriple s t) ∧
        (t ∈ A → ∃ s ∈ C', nearTriple s t) := by
      by_cases hl : t ∈ A ∧ ∀ s ∈ C, ¬ nearTriple s t
      · have he : C' = insert t C := ite_eq_left hl
        rw [he]
        refine ⟨insert_subset hl.1 hC,?_,fun _ => ⟨t,mem_insert_self _ _,by simp [nearTriple]⟩⟩
        intro a ha b hb hn
        change a ∈ insert t C at ha
        change b ∈ insert t C at hb
        rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
        · exact (hn (ha'.trans hb'.symm)).elim
        · subst a
          exact fun h => hl.2 b hb' (nearTriple_symm h)
        · subst b
          exact hl.2 a ha'
        · exact hSep ha' hb' hn
      · have he : C' = C := ite_eq_right hl
        rw [he]
        refine ⟨hC,hSep,fun h => ?_⟩
        by_contra! hh
        exact hl ⟨h,hh⟩
    obtain ⟨hS,hSub,hPair,hCover⟩ := ih C' hGood.1 hGood.2.1
    refine ⟨hc.trans hS,hSub,hPair,?_⟩
    intro v hv ha
    rcases List.mem_cons.mp hv with rfl | hv
    · obtain ⟨s,hs,h⟩ := hGood.2.2 ha
      exact ⟨s,hS hs,h⟩
    · exact hCover v hv ha

theorem boundary_card (S : Finset ℕ) (hS : (S : Set ℕ).Pairwise fun s t => ¬ nearTriple s t) :
    (S.biUnion tripleBoundary).card = 2*S.card := by
  have hDis : (S : Set ℕ).PairwiseDisjoint tripleBoundary := by
    intro s hs t ht hn
    apply disjoint_left.mpr
    intro i hi hj
    apply hS hs ht hn
    simp only [tripleBoundary,mem_insert,mem_singleton] at hi hj
    exact ⟨by omega,by omega⟩
  rw [card_biUnion hDis]
  have h (s : ℕ) : (tripleBoundary s).card = 2 := by simp [tripleBoundary]
  rw [sum_const_nat (fun s _ => h s),Nat.mul_comm]

@[expose] def spannedBanks (lo hi : E → ℕ) (X : Finset E) : Finset ℕ :=
  (X.filter fun e => lo e+1 < hi e).biUnion fun e => Ioc (lo e) (hi e)

theorem spanned_bank_count (lo hi : E → ℕ) (X : Finset E) (S : Finset ℕ)
    (hMax : ∀ t ∈ tripleCenters lo hi X, ∃ s ∈ S, nearTriple s t) :
    (spannedBanks lo hi X).card ≤ 6*S.card := by
  let R (s : ℕ) := Icc (s-2) (s+3)
  have he : spannedBanks lo hi X ⊆ S.biUnion R := by
    intro i hi'
    obtain ⟨e,he,hI⟩ := mem_biUnion.mp hi'
    obtain ⟨heX,hLong⟩ := mem_filter.mp he
    have hb := mem_Ioc.mp hI
    let t := min i (hi e-1)
    have ht : t ∈ tripleCenters lo hi X := by
      refine mem_biUnion.mpr ⟨e,heX,mem_Ioo.mpr ⟨?_,?_⟩⟩ <;> omega
    obtain ⟨s,hs,h⟩ := hMax t ht
    exact mem_biUnion.mpr ⟨s,hs,mem_Icc.mpr ⟨by have := h.1; omega,by have := h.2; omega⟩⟩
  have hSize (s : ℕ) : (R s).card ≤ 6 := by
    rw [show (R s).card = (s+3+1)-(s-2) from Nat.card_Icc _ _]
    omega
  calc
    _ ≤ (S.biUnion R).card := card_le_card he
    _ ≤ 6*S.card := by
      simpa only [Nat.mul_comm] using card_biUnion_le_card_mul S R 6 (fun s _ => hSize s)

theorem neighboring_bank_count (P : Finset ℕ) :
    (P.biUnion fun i => Icc (i-1) (i+1)).card ≤ 3*P.card := by
  have hc := card_biUnion_le_card_mul P (fun i => Icc (i-1) (i+1)) 3 (fun i _ => by
    rw [Nat.card_Icc]
    omega)
  simpa only [Nat.mul_comm] using hc

end WeightedECSS.Bank
