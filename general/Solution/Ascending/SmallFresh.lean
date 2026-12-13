module

public import Solution.Ascending.SmallDeferralBudget
import Solution.Parameters
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic

/-! A fresh crossing at a small merger must split an old component.
The total newly deferred mass fits the next penalty budget. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph
namespace Climb

variable {G : Graph} (a : Climb G)

theorem age_le_period {t : Trace G} (hr : t.residue < periodB) (i : ℕ) :
    age t i ≤ periodB := by
  unfold age
  split
  · omega
  · apply Nat.le_of_lt (Nat.mod_lt _ _)
    omega

theorem flag_small_transfer {t : Trace G} {i : ℕ} (hs : a.bandStep t i) {C v : Shore G}
    (hC : C ∈ a.parts (i+1)) (hsmall : ¬ a.large i C) (hv : v ∈ a.kids i C)
    (hflag : v ∈ t.flags i) : C ∈ t.flags (i+1) := by
  rw [hs.2.2.2.1]
  exact mem_filter.mpr ⟨hC,Or.inr ⟨v,hv,hflag,Or.inl hsmall⟩⟩

theorem external_eq_empty_of_few_kids {i : ℕ} (ha : a.valid) {C : Shore G}
    (hC : C ∈ a.parts (i+1)) (hsmall : (a.kids i C).card < 2) : a.external i C = ∅ := by
  have hc := a.kids_biUnion ha i C hC
  have hCne := G.components_nonempty _ hC
  have hKids : (a.kids i C).Nonempty := by
    obtain ⟨u,hu⟩ := hCne
    rw [← hc] at hu
    obtain ⟨v,hv,_⟩ := mem_biUnion.mp hu
    exact ⟨v,hv⟩
  have hcard : (a.kids i C).card = 1 := by have := card_pos.mpr hKids; omega
  obtain ⟨v,hv⟩ := card_eq_one.mp hcard
  have hvC : v = C := by simpa [hv] using hc
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he,u,hu,h⟩ := mem_filter.mp he
  have huc : u = C := by
    rw [hv,mem_singleton] at hu
    exact hu.trans hvC
  rw [huc] at h
  obtain ⟨_,hL,hR⟩ := mem_filter.mp he
  exact ((mem_cut_iff G _ _ _).mp h).2 (iff_of_true hL hR)

theorem small_fresh {t : Trace G} {i : ℕ} (ha : a.valid) (hres : t.residue < periodB)
    (hp : a.prefixOK i (t.entry i))
    (hinv : a.invariant i (t.entry i) (age t i) (t.flags i) (a.entryPenalty t i)) (hs : a.bandStep t i)
    {C S : Shore G} (hC : C ∈ a.parts (i+1)) (hsmall : (a.kids i C).card ≤ largeL)
    {f : E G} (hcut : G.cut (t.bought (i+1)) S = {f})
    (hf : f ∈ G.internal (t.bought (i+1)) C)
    (hex : f ∈ G.exposedBridges a.x (t.bought (i+1)) (a.reserve (i+1) (t.bought (i+1)))) :
    ((a.fresh t i C S).Nonempty → (G.cut (t.entry i) S).Nonempty) ∧
      G.mass a.x (a.fresh t i C S) ≤ 4*(largeL : ℝ)*penaltyBound (age t i) (C ∈ t.flags (i+1)) := by
  let A := t.entry i
  let B := t.bought (i+1)
  let Y := G.internal (B \ A) C
  let P := A ∪ Y
  let Z := t.stored i C
  let X := a.external i C
  let F := a.fresh t i C S
  let D := G.unprotected a.x P (a.reserve (i+1) P) X
  let b := penaltyBound (age t i) (C ∈ t.flags (i+1))
  have hlarge : ¬ a.large i C := fun h => (not_lt_of_ge hsmall) h.2
  have hb₀ : 0 ≤ b := (by exact_mod_cast rho_pos.le : (0 : ℝ) ≤ rho).trans (rho_le_penalty _ _)
  have hz (hF : F = ∅) : (F.Nonempty → (G.cut A S).Nonempty) ∧ G.mass a.x F ≤ 4*(largeL : ℝ)*b := by
    rw [hF]
    refine ⟨by simp,?_⟩
    simp only [mass,sum_empty]
    positivity
  have hstep := hs.2.2.2.2 C hC
  rw [ite_eq_right hlarge] at hstep
  by_cases hk : (a.kids i C).card < 2
  · apply hz
    unfold F fresh
    rw [a.external_eq_empty_of_few_kids ha hC hk]
    simp [cut]
  · have hsmallRule := hstep.2
    rw [ite_eq_right hk] at hsmallRule
    change a.smallRule i A C Y Z at hsmallRule
    have hFcut : F ⊆ G.cut D S := a.fresh_unprotected_subset ha hp hs hcut hf hex
    have h := hsmallRule.2.2
    change (if (rho : ℝ) < a.U i C ∨ (rho : ℝ) < G.halfSlack a.x C ∨ C = univ then _ else _) at h
    split at h
    · obtain ⟨hD,_,_⟩ := h
      apply hz
      have hh := hFcut
      rw [show D = ∅ from hD] at hh
      exact subset_empty.mp (by simpa [cut] using hh)
    · rename_i hne
      have hU : a.U i C ≤ (rho : ℝ) := le_of_not_gt (fun h => hne (Or.inl h))
      obtain ⟨_,hdis,hquot,_,_⟩ := h
      constructor
      · intro hF
        by_contra! hOld
        have hY := hquot S hOld (hF.mono hFcut)
        have hsub : Y ⊆ B := (filter_subset _ _).trans sdiff_subset
        have hc := card_le_card (G.cut_mono hsub S)
        rw [hcut,card_singleton] at hc
        omega
      · have hb₁ : b ≤ 1 :=
          (penalty_le_maximal (age_le_period hres _) _).trans (maximal_penalty_small.trans (by norm_num))
        have hmono (v : Shore G) (hv : v ∈ a.kids i C) :
            penaltyBound (age t i) (v ∈ t.flags i) ≤ b :=
          penalty_mono_flag _ (a.flag_small_transfer hs hC hlarge hv)
        have huse : Disjoint F (G.internal X (((a.kids i C).biUnion (a.terminals i A)).biUnion id)) :=
          hdis.mono (hFcut.trans (filter_subset _ _)) Subset.rfl
        refine (a.small_deferral_budget ha hp hinv hC rfl
          ((hFcut.trans (filter_subset _ _)).trans ((filter_subset _ _).trans sdiff_subset))
          huse hmono hb₀ hb₁).trans ?_
        have hcard : ((a.kids i C).card : ℝ) ≤ largeL := by exact_mod_cast hsmall
        have hc := mul_le_mul_of_nonneg_right hcard hb₀
        have hh := hU.trans (rho_le_penalty (age t i) (C ∈ t.flags (i+1)))
        have hL : (1 : ℝ) ≤ (largeL : ℝ) := by norm_num [largeL]
        have hl := mul_le_mul_of_nonneg_right hL hb₀
        change 2*((a.kids i C).card : ℝ)*b + 2*a.U i C ≤ 4*(largeL : ℝ)*b
        linarith only [hc,hh,hl]

end Climb
end Graph
end WeightedECSS
