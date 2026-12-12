module

public import Model
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Data.Finset.SymmDiff
import Solution.Graph.Connectivity

/-! Parity of cuts and symmetric differences of labelled edge sets. -/

public section
noncomputable section
open Finset
open scoped BigOperators
open scoped symmDiff
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

lemma mem_odd_iff (A : Edges G) (v : V G) : v ∈ G.odd A ↔ Odd (G.degree A v) := by
  simp only [odd,mem_filter,mem_univ,true_and]

lemma odd_empty : G.odd (∅ : Edges G) = ∅ := by
  ext v
  rw [mem_odd_iff]
  simp [degree,cut]

lemma cut_degree_parity (A : Edges G) (S : Shore G) :
    (∑ v ∈ S, G.degree A v) ≡ (G.cut A S).card [MOD 2] := by
  classical
  unfold degree cut
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply Nat.ModEq.sum
  intro e _
  let a := (G.ends e).1
  let b := (G.ends e).2
  by_cases hab : a = b
  · simp [a,b] at hab
    simp only [hab,iff_self,not_true_eq_false,ite_false,sum_const_zero]
    rfl
  · have hOne (v : V G) : (if ¬ (a ∈ ({v} : Shore G) ↔ b ∈ ({v} : Shore G)) then 1 else 0) =
        (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
      simp only [mem_singleton]
      by_cases ha : a = v <;> by_cases hb : b = v <;> simp_all
    change (∑ v ∈ S, if ¬ (a ∈ ({v} : Shore G) ↔ b ∈ ({v} : Shore G)) then _ else _) ≡
      (if ¬ (a ∈ S ↔ b ∈ S) then _ else _) [MOD 2]
    simp only [hOne,sum_add_distrib,Nat.ModEq]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha,hb]

lemma equal_odd_vertices_cut_parity {A B : Edges G} (h : G.odd A = G.odd B) (S : Shore G) :
    (G.cut A S).card ≡ (G.cut B S).card [MOD 2] := by
  have hv (v : V G) : Odd (G.degree A v) ↔ Odd (G.degree B v) := by
    have hm : v ∈ G.odd A ↔ v ∈ G.odd B := h ▸ Iff.rfl
    simpa only [odd,mem_filter,mem_univ,true_and] using hm
  have hs : (∑ v ∈ S, G.degree A v) ≡ (∑ v ∈ S, G.degree B v) [MOD 2] := by
    apply Nat.ModEq.sum
    intro v _
    have hh := hv v
    rw [Nat.odd_iff,Nat.odd_iff] at hh
    have h₁ := Nat.mod_lt (G.degree A v) (by decide : 0 < 2)
    have h₂ := Nat.mod_lt (G.degree B v) (by decide : 0 < 2)
    change G.degree A v % 2 = G.degree B v % 2
    omega
  exact (cut_degree_parity G A S).symm.trans (hs.trans (cut_degree_parity G B S))

lemma cut_odd_iff (A : Edges G) (S : Shore G) :
    Odd (G.cut A S).card ↔ Odd (S ∩ G.odd A).card := by
  classical
  have hsum : (∑ v ∈ S, G.degree A v) ≡ (S ∩ G.odd A).card [MOD 2] := by
    have hcard : (S ∩ G.odd A).card = ∑ v ∈ S, if v ∈ G.odd A then (1:ℕ) else 0 := by
      rw [← sum_filter,filter_mem_eq_inter]
      simp
    rw [hcard]
    apply Nat.ModEq.sum
    intro v _
    by_cases h : v ∈ G.odd A
    · simpa [h,Nat.ModEq] using Nat.odd_iff.mp ((mem_odd_iff G A v).mp h)
    · simpa [h,Nat.ModEq] using Nat.not_odd_iff.mp (fun hv => h ((mem_odd_iff G A v).mpr hv))
  have he := (cut_degree_parity G A S).symm.trans hsum
  simp only [Nat.odd_iff,Nat.ModEq] at he ⊢
  rw [he]

lemma cut_symmDiff (A B : Edges G) (S : Shore G) :
    G.cut (A ∆ B) S = G.cut A S ∆ G.cut B S := by
  classical
  ext e
  simp only [mem_cut_iff,mem_symmDiff]
  tauto

private lemma card_symmDiff_parity {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∆ B).card ≡ A.card + B.card [MOD 2] := by
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [Finset.symmDiff_def,card_union_of_disjoint hdisj]
  have ha := card_sdiff_add_card_inter A B
  have hb := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hb
  unfold Nat.ModEq
  omega

lemma odd_symmDiff (A B : Edges G) : G.odd (A ∆ B) = G.odd A ∆ G.odd B := by
  classical
  ext v
  simp only [mem_symmDiff,mem_odd_iff,Nat.odd_iff]
  have h := card_symmDiff_parity (G.cut A {v}) (G.cut B {v})
  rw [← cut_symmDiff] at h
  change G.degree (A ∆ B) v % 2 = (G.degree A v + G.degree B v) % 2 at h
  omega

lemma odd_singleton (e : E G) (h : (G.ends e).1 ≠ (G.ends e).2) :
    G.odd {e} = {(G.ends e).1,(G.ends e).2} := by
  classical
  ext v
  rw [mem_odd_iff]
  unfold degree
  have hz : G.cut ∅ {v} = ∅ := by simp [cut]
  have he : G.cut {e} {v} =
      if ¬ ((G.ends e).1 ∈ ({v} : Shore G) ↔ (G.ends e).2 ∈ ({v} : Shore G)) then {e} else ∅ := by
    simpa only [hz,insert_empty] using cut_insert G e ∅ {v}
  rw [he]
  by_cases h₁ : v = (G.ends e).1 <;> by_cases h₂ : v = (G.ends e).2
  · exact (h (h₁.symm.trans h₂)).elim
  all_goals simp [h,h₁,h₂,Ne.symm]

lemma odd_singleton_xor (e : E G) :
    G.odd {e} = ({(G.ends e).1} : Shore G) ∆ {(G.ends e).2} := by
  classical
  by_cases h : (G.ends e).1 = (G.ends e).2
  · rw [h,symmDiff_self]
    ext v
    rw [mem_odd_iff]
    have hz : G.cut {e} {v} = ∅ := by
      ext f
      simp only [mem_cut_iff,mem_singleton,notMem_empty,iff_false]
      rintro ⟨rfl,hf⟩
      exact hf (h ▸ Iff.rfl)
    simp [degree,hz]
  · rw [odd_singleton G e h]
    ext v
    simp only [mem_insert,mem_symmDiff,mem_singleton]
    by_cases ha : v = (G.ends e).1
    · simp [ha,h]
    · simp [ha]

lemma odd_sdiff_of_subset {P A : Edges G} (h : P ⊆ A) :
    G.odd (A \ P) = G.odd A ∆ G.odd P := by
  classical
  rw [← odd_symmDiff G,Finset.symmDiff_def,sdiff_eq_empty_iff_subset.mpr h,union_empty]

lemma even_card_odd (A : Edges G) : Even (G.odd A).card := by
  classical
  have he : G.cut A univ = ∅ := by
    ext e
    simp [mem_cut_iff]
  have h := cut_odd_iff G A univ
  rw [he,card_empty,univ_inter] at h
  exact Nat.not_odd_iff_even.mp (fun ho => (by decide : ¬Odd 0) (h.mpr ho))

end BoundedWeights.Graph
