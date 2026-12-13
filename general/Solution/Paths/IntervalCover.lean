module

public import Mathlib.Data.Finset.Union
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Deleting redundant intervals preserves their union and leaves a family of depth at most two. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

universe u
variable {ι : Type u} [DecidableEq ι]

@[expose] def interval (lo hi : ι → ℕ) (e : ι) : Finset ℕ := Ioc (lo e) (hi e)

@[expose] def intervalUnion (lo hi : ι → ℕ) (H : Finset ι) : Finset ℕ := H.biUnion (interval lo hi)

@[expose] def intervalPrune (lo hi : ι → ℕ) (H : Finset ι) (e : ι) : Finset ι :=
  if interval lo hi e ⊆ intervalUnion lo hi (H.erase e) then H.erase e else H

theorem intervalPrune_subset (lo hi : ι → ℕ) (H : Finset ι) (e : ι) : intervalPrune lo hi H e ⊆ H := by
  unfold intervalPrune
  split
  · exact erase_subset _ _
  · exact Subset.rfl

omit [DecidableEq ι] in
theorem intervalUnion_mono {lo hi : ι → ℕ} {S T : Finset ι} (h : S ⊆ T) : intervalUnion lo hi S ⊆ intervalUnion lo hi T := by
  intro p hp
  obtain ⟨e,he,hp⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨e,h he,hp⟩

private theorem intervalUnion_prune (lo hi : ι → ℕ) (H : Finset ι) (e : ι) :
    intervalUnion lo hi (intervalPrune lo hi H e) = intervalUnion lo hi H := by
  apply Subset.antisymm (intervalUnion_mono (intervalPrune_subset lo hi H e))
  intro p hp
  unfold intervalPrune
  split
  · rename_i h
    obtain ⟨f,hf,hp⟩ := mem_biUnion.mp hp
    by_cases he : f = e
    · subst f; exact h hp
    · exact mem_biUnion.mpr ⟨f,mem_erase.mpr ⟨he,hf⟩,hp⟩
  · exact hp

theorem intervalCover_fold_spec (lo hi : ι → ℕ) (H : Finset ι) (ls : List ι) :
    let Y := ls.foldl (intervalPrune lo hi) H
    Y ⊆ H ∧ intervalUnion lo hi Y = intervalUnion lo hi H ∧
      ∀ e ∈ ls, e ∈ Y → ¬ interval lo hi e ⊆ intervalUnion lo hi (Y.erase e) := by
  induction ls generalizing H with
  | nil => exact ⟨Subset.rfl,rfl,fun _ he => (List.not_mem_nil he).elim⟩
  | cons e ls ih =>
    let H' := intervalPrune lo hi H e
    let Y := ls.foldl (intervalPrune lo hi) H'
    obtain ⟨hY,heq,hmin⟩ := ih H'
    have hsub := hY.trans (intervalPrune_subset lo hi H e)
    refine ⟨hsub,heq.trans (intervalUnion_prune lo hi H e),fun f hf hfY h => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · have htest := h.trans (intervalUnion_mono (erase_subset_erase f hsub))
      have hf' := hY hfY
      change f ∈ intervalPrune lo hi H f at hf'
      rw [intervalPrune,ite_eq_left htest] at hf'
      exact notMem_erase f H hf'
    · exact hmin f hf hfY h

@[expose] def minimalIntervals (lo hi : ι → ℕ) (Y : Finset ι) : Prop :=
  ∀ e ∈ Y, ¬ interval lo hi e ⊆ intervalUnion lo hi (Y.erase e)

theorem minimalIntervals.lo_lt_hi {lo hi : ι → ℕ} {Y : Finset ι} (hY : minimalIntervals lo hi Y)
    {e : ι} (he : e ∈ Y) : lo e < hi e := by
  by_contra! h
  apply hY e he
  intro p hp
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hp
  omega

theorem minimalIntervals.no_containment {lo hi : ι → ℕ} {Y : Finset ι} (hY : minimalIntervals lo hi Y)
    {a b : ι} (ha : a ∈ Y) (hb : b ∈ Y) (hne : a ≠ b) (hlo : lo a ≤ lo b) : hi a < hi b := by
  by_contra! hhi
  apply hY b hb
  intro p hp
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hp
  exact mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨hne,ha⟩,mem_Ioc.mpr ⟨lt_of_le_of_lt hlo hl,hr.trans hhi⟩⟩

theorem minimalIntervals.lo_injective {lo hi : ι → ℕ} {Y : Finset ι} (hY : minimalIntervals lo hi Y) :
    Set.InjOn lo (↑Y : Set ι) := by
  intro a ha b hb h
  by_contra hn
  exact (hY.no_containment ha hb hn h.le).not_ge (hY.no_containment hb ha (fun h => hn h.symm) h.ge).le

theorem minimalIntervals.gap {lo hi : ι → ℕ} {Y : Finset ι} (hY : minimalIntervals lo hi Y)
    {a b c : ι} (ha : a ∈ Y) (hb : b ∈ Y) (hc : c ∈ Y) (hab : lo a < lo b) (hbc : lo b < lo c) : hi a < lo c := by
  have hab' : a ≠ b := fun he => hab.ne (congrArg lo he)
  have hcb' : c ≠ b := fun he => hbc.ne (congrArg lo he.symm)
  have hhi := hY.no_containment hb hc hcb'.symm hbc.le
  by_contra! h
  apply hY b hb
  intro p hp
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hp
  by_cases hp : p ≤ hi a
  · exact mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨hab',ha⟩,mem_Ioc.mpr ⟨hab.trans hl,hp⟩⟩
  · exact mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨hcb',hc⟩,mem_Ioc.mpr ⟨by omega,hr.trans hhi.le⟩⟩

omit [DecidableEq ι] in
private theorem order_distinct_three {lo : ι → ℕ} {a b c : ι}
    (hab : lo a ≠ lo b) (hac : lo a ≠ lo c) (hbc : lo b ≠ lo c) :
    lo a < lo b ∧ lo b < lo c ∨ lo a < lo c ∧ lo c < lo b ∨
    lo b < lo a ∧ lo a < lo c ∨ lo b < lo c ∧ lo c < lo a ∨
    lo c < lo a ∧ lo a < lo b ∨ lo c < lo b ∧ lo b < lo a := by omega

theorem minimalIntervals.depth {lo hi : ι → ℕ} {Y : Finset ι} (hY : minimalIntervals lo hi Y) (p : ℕ) :
    (Y.filter fun e => p ∈ interval lo hi e).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  have ha' := mem_filter.mp ha
  have hb' := mem_filter.mp hb
  have hc' := mem_filter.mp hc
  have hL a b c (ha : a ∈ Y ∧ p ∈ interval lo hi a) (hb : b ∈ Y ∧ p ∈ interval lo hi b)
      (hc : c ∈ Y ∧ p ∈ interval lo hi c) (h₁ : lo a < lo b) (h₂ : lo b < lo c) : False := by
    have g := hY.gap ha.1 hb.1 hc.1 h₁ h₂
    have h₃ := (mem_Ioc.mp ha.2).2
    have h₄ := (mem_Ioc.mp hc.2).1
    omega
  rcases order_distinct_three (lo := lo) (fun h => hab (hY.lo_injective ha'.1 hb'.1 h))
    (fun h => hac (hY.lo_injective ha'.1 hc'.1 h)) (fun h => hbc (hY.lo_injective hb'.1 hc'.1 h)) with
    h | h | h | h | h | h
  · exact hL a b c ha' hb' hc' h.1 h.2
  · exact hL a c b ha' hc' hb' h.1 h.2
  · exact hL b a c hb' ha' hc' h.1 h.2
  · exact hL b c a hb' hc' ha' h.1 h.2
  · exact hL c a b hc' ha' hb' h.1 h.2
  · exact hL c b a hc' hb' ha' h.1 h.2

theorem minimalIntervals.card_le_hits {lo hi : ι → ℕ} {Y : Finset ι} (hY : minimalIntervals lo hi Y)
    (J : Finset ℕ) (hHit : ∀ e ∈ Y, 2 ≤ (J.filter fun p => p ∈ interval lo hi e).card) : Y.card ≤ J.card := by
  have heq : (∑ e ∈ Y, (J.filter fun p => p ∈ interval lo hi e).card) =
      ∑ p ∈ J, (Y.filter fun e => p ∈ interval lo hi e).card := by
    simp only [card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
  have hlow : 2*Y.card ≤ ∑ e ∈ Y, (J.filter fun p => p ∈ interval lo hi e).card := calc
    _ = ∑ _e ∈ Y, 2 := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum hHit
  have hhigh : (∑ p ∈ J, (Y.filter fun e => p ∈ interval lo hi e).card) ≤ 2*J.card := calc
    _ ≤ ∑ _p ∈ J, 2 := sum_le_sum fun p _ => hY.depth p
    _ = _ := by simp [Nat.mul_comm]
  omega

end WeightedECSS
