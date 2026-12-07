module

public import Solution.Optimization.ExactLP.Imports

/-! # A common supporting potential for nested cuts -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

section

variable {V : Type*} [DecidableEq V]

private def cutLevel (y : V → ℚ) (s : Finset V) (t : ℚ) : Finset V :=
  s.filter (fun v => t ≤ y v)

/-- Greedy increments give a modular lower bound for a submodular function.
The increments are tight on every superlevel set of the specified vector. -/
private theorem submodular_level_potential (f : Finset V → ℚ)
    (hsub : ∀ A B, f (A ∩ B) + f (A ∪ B) ≤ f A + f B)
    (y : V → ℚ) (s : Finset V) :
    ∃ p : V → ℚ,
      (∀ A ⊆ s, ∑ v ∈ A, p v ≤ f A - f ∅) ∧
      (∑ v ∈ s, p v) = f s - f ∅ ∧
      ∀ t, (∑ v ∈ cutLevel y s t, p v) = f (cutLevel y s t) - f ∅ := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hmax⟩ := exists_max_image s y hs
      let g (U : Finset V) := f (insert a U) - f {a}
      have hgsub (A B : Finset V) : g (A ∩ B) + g (A ∪ B) ≤ g A + g B := by
        have hinter : insert a (A ∩ B) = insert a A ∩ insert a B := by
          ext v
          by_cases hv : v = a <;> simp [hv]
        have hunion : insert a (A ∪ B) = insert a A ∪ insert a B := by
          ext v
          by_cases hv : v = a <;> simp [hv]
        unfold g
        rw [hinter, hunion]
        linarith only [hsub (insert a A) (insert a B)]
      have hgzero : g ∅ = 0 := sub_self _
      obtain ⟨q, hq, htotal, hlevels⟩ := ih (s.erase a) (erase_ssubset ha) g hgsub
      let p (v : V) := if v = a then f {a} - f ∅ else q v
      have hp_on (U : Finset V) (hU : a ∉ U) :
          (∑ v ∈ U, p v) = ∑ v ∈ U, q v := by
        apply sum_congr rfl
        intro v hv
        have hva : v ≠ a := fun he => hU (he ▸ hv)
        simp [p, hva]
      have hp_insert (U : Finset V) (hU : a ∉ U) :
          (∑ v ∈ insert a U, p v) = f {a} - f ∅ + ∑ v ∈ U, q v := by
        rw [sum_insert hU, hp_on U hU]
        simp [p]
      have hsub_insert (U : Finset V) (hU : a ∉ U) :
          g U ≤ f U - f ∅ := by
        have hinter : U ∩ {a} = ∅ := by simp [hU]
        have hunion : U ∪ {a} = insert a U := by ext v; simp
        have h := hsub U {a}
        rw [hinter, hunion] at h
        unfold g
        linarith only [h]
      refine ⟨p, ?_, ?_, ?_⟩
      · intro U hU
        by_cases haU : a ∈ U
        · have hqU := hq (U.erase a) (erase_subset_erase a hU)
          rw [hgzero, sub_zero] at hqU
          rw [← insert_erase haU, hp_insert _ (notMem_erase _ _)]
          change _ ≤ f (insert a (U.erase a)) - f ∅
          unfold g at hqU
          linarith only [hqU]
        · have hU' : U ⊆ s.erase a := by
            intro v hv
            exact mem_erase.mpr ⟨fun he => haU (he ▸ hv), hU hv⟩
          have hqU := hq U hU'
          rw [hgzero, sub_zero] at hqU
          exact (hp_on U haU).trans_le (hqU.trans (hsub_insert U haU))
      · rw [← insert_erase ha, hp_insert _ (notMem_erase _ _), htotal, hgzero, sub_zero]
        unfold g
        ring
      · intro t
        by_cases hta : t ≤ y a
        · have hno : a ∉ cutLevel y (s.erase a) t := fun h =>
            notMem_erase a s (mem_filter.mp h).1
          have hcut : cutLevel y s t = insert a (cutLevel y (s.erase a) t) := by
            ext v
            by_cases hv : v = a
            · subst v
              simp [cutLevel, ha, hta]
            · simp [cutLevel, hv]
          rw [hcut, hp_insert _ hno, hlevels, hgzero, sub_zero]
          unfold g
          ring
        · have hcut : cutLevel y s t = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro v hv
            obtain ⟨hvs, htv⟩ := mem_filter.mp hv
            exact hta (htv.trans (hmax v hvs))
          simp [hcut]
    · have h := not_nonempty_iff_eq_empty.mp hs
      subst s
      refine ⟨fun _ => 0, ?_, by simp, by simp [cutLevel]⟩
      intro A hA
      simp [subset_empty.mp hA]

end

end BoundedWeights.ExactLP
