module

public import Solution.Ascending.BandAccounting
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic

/-! Averaging the deterministic bounds across reset residues charges the
whole reset schedule to a small fraction of the guide objective. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable {G : Graph} (a : Climb G)

theorem Climb.pending_mass_step (ha : a.valid) (i : ℕ) :
    G.mass a.x (a.now i) + G.mass a.x (a.rest (i+1)) = G.mass a.x (a.rest i) := by
  rw [a.band_eq_rest_diff]
  exact sum_sdiff (a.rest_succ_subset ha i)

theorem Climb.sum_pending_mass_price (ha : a.valid) :
    ((qGrid : ℝ)-1) * (∑ i ∈ range a.p.count, (a.p.top i : ℝ) * G.mass a.x (a.rest i)) ≤
      (qGrid : ℝ)^2 * G.dot a.d a.x := by
  let b (i : ℕ) := (a.p.top i : ℝ)
  let mass (i : ℕ) := G.mass a.x (a.rest i)
  let band (i : ℕ) := G.mass a.x (a.now i)
  have hstep (i : ℕ) : b (i+1) = b i * (qGrid : ℝ) := by
    change (a.p.top (i+1) : ℝ) = _
    rw [a.p.top_succ,Rat.cast_mul]
  have hsum (n : ℕ) :
      ((qGrid : ℝ)-1) * (∑ i ∈ range n, b i * mass i) =
        (qGrid : ℝ) * (∑ i ∈ range n, b i * band i) - b 0*mass 0 + b n*mass n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ,hstep,mul_add,mul_add,ih]
      have hn := a.pending_mass_step ha n
      change band n + mass (n+1) = mass n at hn
      rw [← hn]
      ring
  have hend : mass a.p.count = 0 := by
    change G.mass a.x (G.pending a.d a.p a.p.count) = 0
    rw [G.pending_final_empty ha.2.1 ha.2.2.1]
    simp [Graph.mass]
  specialize hsum a.p.count
  rw [hend,mul_zero,add_zero] at hsum
  have hnon : 0 ≤ b 0 * mass 0 := mul_nonneg (by
    change (0 : ℝ) ≤ a.p.top 0
    exact_mod_cast (a.p.top_pos ha.2.2.1.1 0).le) (G.mass_nonneg (fun e => (ha.1.2.2.2.1.1.1 e).1) _)
  have hq : (0 : ℝ) ≤ qGrid := by exact_mod_cast (zero_lt_one.trans qGrid_gt_one).le
  have hdot := G.dot_upper_le (fun e => (ha.1.2.2.2.1.1.1 e).1) ha.2.1 ha.2.2.1
  rw [G.dot_upper_eq_bands] at hdot
  have h := mul_le_mul_of_nonneg_left hdot hq
  change (qGrid : ℝ) * (∑ i ∈ range a.p.count, b i * band i) ≤ _ at h
  rw [← mul_assoc,← pow_two] at h
  change _ * (∑ i ∈ range a.p.count, b i * mass i) ≤ _
  linarith only [hsum,h,hnon]

theorem Climb.resetBound_sum :
    (∑ r ∈ range periodB, a.resetBound r) =
      (12 * (largeL : ℝ) / ((qGrid : ℝ)-1)) * ∑ i ∈ range a.p.count, (a.p.top i : ℝ) * G.mass a.x (a.rest i) := by
  have hb : 0 < periodB := by norm_num [periodB]
  unfold resetBound
  rw [mul_sum]
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (i % periodB) (mem_range.mpr (Nat.mod_lt _ hb))]
  · simp only [ite_true]
    ring
  · intro j _ hj
    exact ite_eq_right (Ne.symm hj)

theorem Climb.resetBound_min_le (ha : a.valid) (r : ℕ)
    (hmin : ∀ s < periodB, a.resetBound r ≤ a.resetBound s) : a.resetBound r ≤ G.dot a.d a.x / 10^58 := by
  let M := ∑ i ∈ range a.p.count, (a.p.top i : ℝ) * G.mass a.x (a.rest i)
  have hcross : (0 : ℝ) < qGrid - 1 := by
    exact sub_pos.mpr (by exact_mod_cast qGrid_gt_one)
  have hB : (0 : ℝ) < periodB := by exact_mod_cast (show 0 < periodB by norm_num [periodB])
  have hL : (0 : ℝ) ≤ 12*(largeL : ℝ) := by positivity
  have h1 : (periodB : ℝ) * a.resetBound r ≤ ∑ s ∈ range periodB, a.resetBound s := by
    calc
      _ = ∑ _ ∈ range periodB, a.resetBound r := by simp [nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun s hs => hmin s (mem_range.mp hs)
  rw [a.resetBound_sum] at h1
  change _ ≤ (12*(largeL : ℝ)/((qGrid : ℝ)-1))*M at h1
  have h2 := a.sum_pending_mass_price ha
  change ((qGrid : ℝ)-1)*M ≤ _ at h2
  have h3 : a.resetBound r ≤ (12*(largeL : ℝ)*(qGrid : ℝ)^2 /
      ((periodB : ℝ)*((qGrid : ℝ)-1)^2))*G.dot a.d a.x := by
    apply (le_of_mul_le_mul_left _ (mul_pos hB (sq_pos_of_pos hcross)))
    calc
      ((periodB : ℝ)*((qGrid : ℝ)-1)^2)*a.resetBound r
          = ((qGrid : ℝ)-1)^2 * ((periodB : ℝ)*a.resetBound r) := by ring
      _ ≤ ((qGrid : ℝ)-1)^2 * ((12*(largeL : ℝ)/((qGrid : ℝ)-1))*M) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = 12*(largeL : ℝ)*(((qGrid : ℝ)-1)*M) := by field_simp [hcross.ne']
      _ ≤ 12*(largeL : ℝ)*((qGrid : ℝ)^2*G.dot a.d a.x) := mul_le_mul_of_nonneg_left h2 hL
      _ = _ := by field_simp [hcross.ne',hB.ne']
  have hz : 0 ≤ G.dot a.d a.x := by
    apply sum_nonneg
    intro e _
    have hd : (0 : ℝ) ≤ a.d e := by
      by_cases he : e ∈ G.free
      · simp [ha.2.1.1 e he]
      · exact_mod_cast ((G.nonneg e).trans
          (ha.2.1.2 e (mem_sdiff.mpr ⟨mem_univ _,he⟩)).1)
    exact mul_nonneg hd ((ha.1.2.2.2.1.1.1 e).1)
  have hconst : 12*(largeL : ℝ)*(qGrid : ℝ)^2 /
      ((periodB : ℝ)*((qGrid : ℝ)-1)^2) ≤ (1 : ℝ)/10^58 := by
    norm_num [periodB,largeL,qGrid]
  exact h3.trans (by simpa only [one_div,one_mul,div_eq_mul_inv,mul_comm] using
    mul_le_mul_of_nonneg_right hconst hz)

theorem Climb.exists_minimum_reset_residue (ha : a.valid) :
    ∃ r < periodB, (∀ s < periodB, a.resetBound r ≤ a.resetBound s) ∧
      a.resetBound r ≤ G.dot a.d a.x / 10^58 := by
  have hne : (range periodB).Nonempty := ⟨0,mem_range.mpr (by norm_num [periodB])⟩
  obtain ⟨r,hr,hmin⟩ := exists_min_image (range periodB) a.resetBound hne
  have hmin' (s : ℕ) (hs : s < periodB) := hmin s (mem_range.mpr hs)
  exact ⟨r,mem_range.mp hr,hmin',a.resetBound_min_le ha r hmin'⟩

end WeightedECSS.Graph
