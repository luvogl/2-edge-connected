module

public import Solution.Paths.IntervalCover
public import Model
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Scan required interval positions from left to right and retain a longest-reaching
interval at each position that is still uncovered. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

universe u
variable {ι : Type u} [DecidableEq ι]

@[expose] def intervalMass (lo hi : ι → ℕ) (X : Finset ι) (y : ι → ℝ) (p : ℕ) : ℝ :=
  ∑ e ∈ X.filter (fun e => p ∈ interval lo hi e), y e

@[expose] def IntervalScanStep (lo hi : ι → ℕ) (X : Finset ι) (y : ι → ℝ) (threshold : ℝ)
    (p : ℕ) (A B : Finset ι) : Prop :=
  if threshold ≤ intervalMass lo hi X y p ∧ p ∉ intervalUnion lo hi A then
    ∃ e ∈ X, p ∈ interval lo hi e ∧ (∀ f ∈ X, p ∈ interval lo hi f → hi f ≤ hi e) ∧ B = insert e A
  else B = A

private structure ScanCertificates (lo hi : ι → ℕ) (X : Finset ι) (y : ι → ℝ) (threshold : ℝ)
    (n : ℕ) (A : Finset ι) : Prop where
  retained : A ⊆ X
  full : ∀ p < n, threshold ≤ intervalMass lo hi X y p → p ∈ intervalUnion lo hi A
  points : ∃ W ⊆ range n, A.card ≤ W.card ∧
    (∀ p ∈ W, threshold ≤ intervalMass lo hi X y p) ∧
    (∀ f ∈ X, (W.filter fun p => p ∈ interval lo hi f).card ≤ 1) ∧
    ∀ p ∈ W, ∀ f ∈ X, p ∈ interval lo hi f → ∃ e ∈ A, p ∈ interval lo hi e ∧ hi f ≤ hi e

omit [DecidableEq ι] in
private theorem scanCertificates_init (lo hi : ι → ℕ) (X : Finset ι) (y : ι → ℝ) (t : ℝ) :
    ScanCertificates lo hi X y t 0 ∅ := by
  refine ⟨empty_subset _,fun _ hp => (Nat.not_lt_zero _ hp).elim,⟨∅,empty_subset _,by simp,by simp,?_,by simp⟩⟩
  simp

private theorem scanCertificates_step {lo hi : ι → ℕ} {X A B : Finset ι} {y : ι → ℝ} {t : ℝ} {n : ℕ}
    (hA : ScanCertificates lo hi X y t n A) (hs : IntervalScanStep lo hi X y t n A B) :
    ScanCertificates lo hi X y t (n+1) B := by
  obtain ⟨W,hW,hcount,hmass,hpoints,hwit⟩ := hA.points
  unfold IntervalScanStep at hs
  by_cases h : t ≤ intervalMass lo hi X y n ∧ n ∉ intervalUnion lo hi A
  · rw [ite_eq_left h] at hs
    obtain ⟨e,he,hn,hemax,rfl⟩ := hs
    have hsub : A ⊆ insert e A := subset_insert _ _
    have hnew : (insert n W) ⊆ range (n+1) := insert_subset (mem_range.mpr (by omega)) (hW.trans (range_mono (Nat.le_succ n)))
    have hnW : n ∉ W := fun hw => Nat.lt_irrefl n (mem_range.mp (hW hw))
    have hcard : (insert e A).card ≤ (insert n W).card := (card_insert_le _ _).trans
      (by rw [card_insert_of_notMem hnW]; omega)
    refine ⟨insert_subset he hA.retained,?_,⟨insert n W,hnew,hcard,?_,?_,?_⟩⟩
    · intro p hp hmass
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hp) with h | rfl
      · exact intervalUnion_mono hsub (hA.full p h hmass)
      · exact mem_biUnion.mpr ⟨e,mem_insert_self _ _,hn⟩
    · intro p hp
      exact (mem_insert.mp hp).elim (fun he => he.symm ▸ h.1) (hmass p)
    · intro f hf
      by_cases hp : n ∈ interval lo hi f
      · have hz : (W.filter fun p => p ∈ interval lo hi f) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro p hpW
          obtain ⟨hpW,hpf⟩ := mem_filter.mp hpW
          obtain ⟨a,ha,hpa,hmax⟩ := hwit p hpW f hf hpf
          have hpn := mem_range.mp (hW hpW)
          have hna : n ∈ interval lo hi a := mem_Ioc.mpr ⟨lt_trans (mem_Ioc.mp hpa).1 hpn,
            ((mem_Ioc.mp hp).2).trans hmax⟩
          exact h.2 (mem_biUnion.mpr ⟨a,ha,hna⟩)
        rw [filter_insert,ite_eq_left hp,hz]
        simp
      · rw [filter_insert,ite_eq_right hp]
        exact hpoints f hf
    · intro p hp f hf hpf
      rcases mem_insert.mp hp with rfl | hp
      · exact ⟨e,mem_insert_self _ _,hn,hemax f hf hpf⟩
      · obtain ⟨a,ha,hpa,hmax⟩ := hwit p hp f hf hpf
        exact ⟨a,mem_insert_of_mem ha,hpa,hmax⟩
  · rw [ite_eq_right h] at hs
    subst B
    refine ⟨hA.retained,?_,⟨W,hW.trans (range_mono (Nat.le_succ n)),hcount,hmass,hpoints,hwit⟩⟩
    intro p hp hmass
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hc | rfl
    · exact hA.full p hc hmass
    · by_contra hn
      exact h ⟨hmass,hn⟩

theorem interval_scan_bound {lo hi : ι → ℕ} {X : Finset ι} {y : ι → ℝ} {t : ℝ} (ht : 0 < t)
    (hy : ∀ e ∈ X, 0 ≤ y e) {n : ℕ} (hhi : ∀ e ∈ X, hi e < n)
    (sets : ℕ → Finset ι) (h0 : sets 0 = ∅)
    (hs : ∀ i < n, IntervalScanStep lo hi X y t i (sets i) (sets (i+1))) :
    sets n ⊆ X ∧ (∀ p, t ≤ intervalMass lo hi X y p → p ∈ intervalUnion lo hi (sets n)) ∧
      ((sets n).card : ℝ) ≤ (∑ e ∈ X, y e)/t := by
  have hcert (i : ℕ) (hib : i ≤ n) : ScanCertificates lo hi X y t i (sets i) := by
    induction i with
    | zero => rw [h0]; exact scanCertificates_init lo hi X y t
    | succ i ih => exact scanCertificates_step (ih (Nat.le_of_succ_le hib)) (hs i (Nat.lt_of_succ_le hib))
  have hcert := hcert n le_rfl
  obtain ⟨W,hW,hcount,hmass,hpoints,_⟩ := hcert.points
  refine ⟨hcert.retained,?_,?_⟩
  · intro p hp
    have hp' : p < n := by
      by_contra! h
      have he : X.filter (fun e => p ∈ interval lo hi e) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he,hp⟩ := mem_filter.mp he
        exact h.not_gt ((mem_Ioc.mp hp).2.trans_lt (hhi e he))
      simp only [intervalMass,he,sum_empty] at hp
      exact ht.not_ge hp
    exact hcert.full p hp' hp
  · have hQ : t*(W.card : ℝ) ≤ ∑ e ∈ X, y e := calc
      _ = ∑ _p ∈ W, t := by simp [mul_comm]
      _ ≤ ∑ p ∈ W, intervalMass lo hi X y p := sum_le_sum hmass
      _ = ∑ e ∈ X, ∑ _p ∈ W.filter (fun p => p ∈ interval lo hi e), y e := by
        simp only [intervalMass,sum_filter]
        rw [sum_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro e he
        rw [sum_const,nsmul_eq_mul]
        have h : ((W.filter fun p => p ∈ interval lo hi e).card : ℝ) ≤ 1 := by exact_mod_cast hpoints e he
        nlinarith [hy e he]
    apply (le_div_iff₀ ht).mpr
    have hc : ((sets n).card : ℝ) ≤ W.card := by exact_mod_cast hcount
    nlinarith

end WeightedECSS
