module

public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Pair neighboring occupied starts in order, leaving only the last
start of an odd run unmatched. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

@[expose] def pairStarts (S : Finset ℕ) (i : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => ∅
  | n+2 => if i ∈ S ∧ i+1 ∈ S then insert i (pairStarts S (i+2) n) else pairStarts S (i+1) (n+1)

theorem pairStarts_spec (S : Finset ℕ) (i n : ℕ) :
    let A := S ∩ Ico i (i+n)
    let Q := pairStarts S i n
    Q ⊆ A ∧ Q.image Nat.succ ⊆ A ∧ Disjoint Q (Q.image Nat.succ) ∧
      ∀ p ∈ A \ (Q ∪ Q.image Nat.succ), p+1 ∉ A := by
  induction n using Nat.strong_induction_on generalizing i
  rename_i n ih
  match n with
  | 0 => simp [pairStarts]
  | 1 =>
    have h : ∀ p ∈ S ∩ Ico i (i+1), p+1 ∉ S ∩ Ico i (i+1) := by
      intro p hp hq
      have hp₁ := (mem_Ico.mp (mem_inter.mp hp).2).1
      have hq₂ := (mem_Ico.mp (mem_inter.mp hq).2).2
      omega
    simpa [pairStarts] using h
  | n+2 =>
    let A := S ∩ Ico i (i+(n+2))
    by_cases h : i ∈ S ∧ i+1 ∈ S
    · let A' := S ∩ Ico (i+2) (i+2+n)
      let Q := pairStarts S (i+2) n
      obtain ⟨hl,hr,hd,hu⟩ := ih n (by omega) (i+2)
      change Q ⊆ A' at hl
      change Q.image Nat.succ ⊆ A' at hr
      change Disjoint Q (Q.image Nat.succ) at hd
      change ∀ p ∈ A' \ (Q ∪ Q.image Nat.succ), p+1 ∉ A' at hu
      have hA' : A' ⊆ A := by
        intro p hp
        obtain ⟨hS,hp⟩ := mem_inter.mp hp
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hp
        exact mem_inter.mpr ⟨hS,mem_Ico.mpr ⟨by omega,by omega⟩⟩
      have hi (p : ℕ) (hp : p = i ∨ p = i+1) : p ∈ A :=
        hp.elim (fun h₁ => h₁.symm ▸ mem_inter.mpr ⟨h.1,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩)
          (fun h₂ => h₂.symm ▸ mem_inter.mpr ⟨h.2,mem_Ico.mpr ⟨by omega,by omega⟩⟩)
      have hlow p (hp : p ∈ A') : i+2 ≤ p := (mem_Ico.mp (mem_inter.mp hp).2).1
      have hlt : i+1 ∉ Q := fun hm => by have := hlow _ (hl hm); omega
      have hno : i ∉ Q.image Nat.succ := fun hm => by have := hlow _ (hr hm); omega
      simp only [pairStarts,ite_eq_left h,image_insert,Nat.succ_eq_add_one]
      change insert i Q ⊆ A ∧ insert (i+1) (Q.image Nat.succ) ⊆ A ∧
        Disjoint (insert i Q) (insert (i+1) (Q.image Nat.succ)) ∧
        ∀ p ∈ A \ (insert i Q ∪ insert (i+1) (Q.image Nat.succ)), p+1 ∉ A
      refine ⟨insert_subset (hi _ (Or.inl rfl)) (hl.trans hA'),insert_subset (hi _ (Or.inr rfl)) (hr.trans hA'),?_,?_⟩
      · apply disjoint_left.mpr
        intro x hx hy
        rcases mem_insert.mp hx with rfl | hx
        · rcases mem_insert.mp hy with h | h
          · omega
          · exact hno h
        · rcases mem_insert.mp hy with h | h
          · exact hlt (h ▸ hx)
          · exact disjoint_left.mp hd hx h
      · intro p hp hsucc
        obtain ⟨hp,hun⟩ := mem_sdiff.mp hp
        obtain ⟨hpS,hpI⟩ := mem_inter.mp hp
        obtain ⟨hpl,hpr⟩ := mem_Ico.mp hpI
        have hpne : p ≠ i := fun he => hun (mem_union_left _ (he.symm ▸ mem_insert_self _ _))
        have hpne' : p ≠ i+1 := fun he => hun (mem_union_right _ (he.symm ▸ mem_insert_self _ _))
        have hpp : i+2 ≤ p := by omega
        have hp' : p ∈ A' := mem_inter.mpr ⟨hpS,mem_Ico.mpr ⟨hpp,by omega⟩⟩
        have hn : p ∉ Q ∪ Q.image Nat.succ :=
          fun hp => hun (union_subset_union (subset_insert _ _) (subset_insert _ _) hp)
        have hs := (mem_Ico.mp ((mem_inter.mp hsucc).2)).2
        exact hu p (mem_sdiff.mpr ⟨hp',hn⟩) (mem_inter.mpr ⟨(mem_inter.mp hsucc).1,mem_Ico.mpr ⟨by omega,by omega⟩⟩)
    · let A' := S ∩ Ico (i+1) (i+1+(n+1))
      let Q := pairStarts S (i+1) (n+1)
      obtain ⟨hl,hr,hd,hu⟩ := ih (n+1) (by omega) (i+1)
      change Q ⊆ A' at hl
      change Q.image Nat.succ ⊆ A' at hr
      change Disjoint Q (Q.image Nat.succ) at hd
      change ∀ p ∈ A' \ (Q ∪ Q.image Nat.succ), p+1 ∉ A' at hu
      have hA' : A' ⊆ A := by
        intro p hp
        obtain ⟨hS,hp⟩ := mem_inter.mp hp
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hp
        exact mem_inter.mpr ⟨hS,mem_Ico.mpr ⟨by omega,by omega⟩⟩
      simp only [pairStarts,ite_eq_right h]
      change Q ⊆ A ∧ Q.image Nat.succ ⊆ A ∧ Disjoint Q (Q.image Nat.succ) ∧
        ∀ p ∈ A \ (Q ∪ Q.image Nat.succ), p+1 ∉ A
      refine ⟨hl.trans hA',hr.trans hA',hd,?_⟩
      intro p hp hsucc
      obtain ⟨hp,hun⟩ := mem_sdiff.mp hp
      obtain ⟨hpS,hpI⟩ := mem_inter.mp hp
      obtain ⟨hpl,hpr⟩ := mem_Ico.mp hpI
      by_cases hp : p = i
      · subst p; exact h ⟨hpS,(mem_inter.mp hsucc).1⟩
      · have hp' : p ∈ A' := mem_inter.mpr ⟨hpS,mem_Ico.mpr ⟨by omega,by omega⟩⟩
        have hs := (mem_Ico.mp ((mem_inter.mp hsucc).2)).2
        exact hu p (mem_sdiff.mpr ⟨hp',hun⟩) (mem_inter.mpr ⟨(mem_inter.mp hsucc).1,mem_Ico.mpr ⟨by omega,by omega⟩⟩)

theorem pairStarts_card (S : Finset ℕ) (n : ℕ) (hS : S ⊆ range n) :
    2*S.card ≤ 2*(pairStarts S 0 n).card+n+1 := by
  let Q := pairStarts S 0 n
  let P := Q ∪ Q.image Nat.succ
  let U := S \ P
  have hA : S ∩ Ico 0 (0+n) = S := by simpa only [Nat.zero_add,Nat.Ico_zero_eq_range] using inter_eq_left.mpr hS
  have h := pairStarts_spec S 0 n
  change Q ⊆ S ∩ Ico 0 (0+n) ∧ Q.image Nat.succ ⊆ S ∩ Ico 0 (0+n) ∧ _ at h
  rw [hA] at h
  obtain ⟨hl,hr,hd,huns⟩ := h
  have hP : P ⊆ S := union_subset hl hr
  have hpc : P.card = 2*Q.card := by
    change (Q ∪ Q.image Nat.succ).card = _
    rw [card_union_of_disjoint hd,card_image_of_injective _ Nat.succ_injective]
    exact (two_mul Q.card).symm
  have hus : U.image Nat.succ ⊆ range (n+1) \ S := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    have huS := (mem_sdiff.mp hu).1
    have hun := huns u hu
    exact mem_sdiff.mpr ⟨mem_range.mpr (Nat.succ_lt_succ (mem_range.mp (hS huS))),hun⟩
  have hcard := card_le_card hus
  rw [card_image_of_injective _ Nat.succ_injective] at hcard
  have hS' : S ⊆ range (n+1) := hS.trans (range_mono (Nat.le_succ n))
  have hc := card_sdiff_add_card_eq_card hS'
  have hu : U.card + P.card = S.card := card_sdiff_add_card_eq_card hP
  rw [hpc] at hu
  simp only [card_range] at hc
  change 2*S.card ≤ 2*Q.card+n+1
  omega

end WeightedECSS
