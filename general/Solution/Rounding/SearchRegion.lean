module

public import Solution.Rounding.FixedCoordinates
public import Solution.Rounding.AmplifiedTolerance
import all Solution.Optimization.ExactLP.Slack.EllipsoidProgress
import all Solution.Optimization.ExactLP.Slack.EllipsoidPrecision
import Mathlib.Tactic

/-! The search region contains a ball of polynomial bit radius. Mix an
optimal point with the simplex of integral purchases to find its center.
The stronger oracle factor gives enough room for the objective bound. -/

public section
noncomputable section
open Finset
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Rounding
open Graph ExactLP

abbrev targetFactor : ℝ := 2-(epsilon kappa : ℝ)
abbrev oracleFactor : ℝ := 2-(epsilon searchTolerance : ℝ)

theorem oracleFactor_pos : 0 < oracleFactor := by
  have h : (epsilon searchTolerance : ℝ) ≤ 1 := by exact_mod_cast epsilon_search_le
  change 0 < 2-(epsilon searchTolerance : ℝ)
  linarith only [h]

theorem oracleFactor_lt_target : oracleFactor < targetFactor := by
  have h : (epsilon kappa : ℝ) < (epsilon searchTolerance : ℝ) := Rat.cast_lt.mpr epsilon_search_gt
  exact sub_lt_sub_left h _

theorem oracleFactor_le_two : oracleFactor ≤ 2 := by
  have h := (Rat.cast_lt (K := ℝ)).mpr (epsilon_kappa_positive.trans epsilon_search_gt)
  exact sub_le_self _ (by simpa only [Rat.cast_zero] using h.le)

private theorem exists_margin_exponent : ∃ K : ℕ, ((2 : ℝ)^K)⁻¹ ≤ targetFactor-oracleFactor := by
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1/(targetFactor-oracleFactor)) (by norm_num : (1 : ℝ) < 2)
  exact ⟨K,(inv_le_iff_one_le_mul₀ (by positivity)).mpr
    (by have h := (div_lt_iff₀ (sub_pos.mpr oracleFactor_lt_target)).mp hK
        simpa only [mul_comm] using h.le)⟩

def marginExponent : ℕ := Classical.choose exists_margin_exponent

lemma margin_exponent_spec : ((2 : ℝ)^marginExponent)⁻¹ ≤ targetFactor-oracleFactor :=
  Classical.choose_spec exists_margin_exponent

variable (G : Graph)

abbrev Dimension := G.m + 2

@[expose] def project {K : Type*} [One K] (v : Fin (Dimension G) → K) (e : E G) : K :=
  if e ∈ G.fixedEdges then 1 else v (Fin.castAdd 2 e)

lemma real_project (v : Fin (Dimension G) → ℚ) :
    realPoint (project G v) = project G (fun i => (v i : ℝ)) := by
  funext e
  by_cases h : e ∈ G.fixedEdges <;> simp [realPoint,project,h]

@[expose] def region (assembly : Machine) : Set (Fin (Dimension G) → ℝ) :=
  {v | (∀ i, v i ∈ Set.Icc (0:ℝ) 1) ∧ G.diamond assembly (project G v) ∧
    oracleFactor * G.z (project G v) ≤ targetFactor * G.zDiamond assembly}

private lemma inv_pow_mul (a b : ℕ) :
    inverseDyadic (a+b) = inverseDyadic a * inverseDyadic b := by
  simp only [inverseDyadic,pow_add,mul_inv_rev, mul_comm]

private lemma inv_pow_le_one (a : ℕ) : inverseDyadic a ≤ 1 := by
  simpa only [inverseDyadic,pow_zero,inv_one] using inverse_dyadic_antitone (Nat.zero_le a)

private lemma coord_close {n : ℕ} {x c : Fin n → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (h : x ∈ squaredEuclideanBall c r) (i : Fin n) : |x i-c i| ≤ r := by
  apply abs_le_of_sq_le_sq _ hr
  have h' : (x i - c i)^2 ≤ (x-c) ⬝ᵥ (x-c) := by
    rw [dotProduct]
    simpa only [Pi.sub_apply,pow_two] using (single_le_sum (fun j (_ : j ∈ (univ : Finset (Fin n))) =>
      mul_self_nonneg ((x-c) j)) (mem_univ i))
  exact h'.trans h

private theorem region_ball (assembly : Machine) (ha : assembles assembly qGrid largeL) (hn : 1 ≤ G.n)
    (hN : G.normal) (hf : G.feasible univ) (hFree : ¬ G.feasible G.free)
    (L inner : ℕ) (hPrice : ∀ e ∈ G.links,inverseDyadic L ≤ (G.c e : ℝ))
    (hFull : (G.price univ : ℝ) ≤ (2 : ℝ)^(2*L))
    (hEnough : marginExponent+3*L+2+(G.m+3) ≤ inner) :
    ∃ c, squaredEuclideanBall c (inverseDyadic inner) ⊆ region G assembly := by
  obtain ⟨x,hx,hOpt⟩ := (relaxation_valid assembly ha G hn hN hf).2.2.1
  let k := marginExponent+3*L+2
  let a := inverseDyadic k
  let b := inverseDyadic (G.m+3)
  have ha0 : 0 < a := inverse_dyadic_pos _
  have ha1 : a ≤ 1 := inv_pow_le_one _
  have hb0 : 0 < b := inverse_dyadic_pos _
  have hb1 : b ≤ 1/2 := by
    have hh := inverse_dyadic_antitone (show 1 ≤ G.m+3 by omega)
    change inverseDyadic (G.m+3) ≤ (1 : ℝ)/2
    simpa only [inverseDyadic,pow_one,one_div] using hh
  have hbMass : (G.m : ℝ)*(2*b) ≤ 1 := by
    have hm : (G.m : ℝ) ≤ (2 : ℝ)^G.m := by exact_mod_cast (Nat.lt_two_pow_self (n := G.m)).le
    have he : b = ((2 : ℝ) ^ G.m)⁻¹ * (1/8) := by
      change inverseDyadic (G.m+3) = _
      rw [inv_pow_mul]
      norm_num [inverseDyadic]
    rw [he]
    have hPos : 0 < (2 : ℝ)^G.m := by positivity
    have h := (div_le_one hPos).mpr hm
    rw [div_eq_mul_inv] at h
    linarith only [h]
  let c : Fin (Dimension G) → ℝ :=
    Fin.addCases (fun e => if e ∈ G.fixedEdges then 1/2 else (1-a)*x e + a*(1-b))
      (fun _ => 1/2)
  refine ⟨c,fun v hv => ?_⟩
  have hR : inverseDyadic inner ≤ a*b :=
    (inverse_dyadic_antitone hEnough).trans_eq (inv_pow_mul k (G.m+3))
  have hOneMinusA := sub_nonneg.mpr ha1
  have hStep (i : Fin (Dimension G)) : |v i-c i| ≤ a*b :=
    (coord_close (inverse_dyadic_pos inner).le hv i).trans hR
  have hab : a*b ≤ 1/2 :=
    (mul_le_of_le_one_left hb0.le ha1).trans hb1
  have hBox : ∀ i,v i ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    have h := abs_le.mp (hStep i)
    refine Fin.addCases (m := G.m) (n := 2) (motive := fun i =>
      - (a*b) ≤ v i-c i ∧ v i-c i ≤ a*b → v i ∈ Set.Icc (0:ℝ) 1) ?_ ?_ i h
    · intro e he
      simp only [c,Fin.addCases_left] at he
      split at he
      · exact ⟨by linarith only [he.1,hab],by linarith only [he.2,hab]⟩
      · have hlo := mul_nonneg hOneMinusA (hx.1.1.1 e).1
        have hhi := mul_le_mul_of_nonneg_left (hx.1.1.1 e).2 hOneMinusA
        have hb := mul_le_mul_of_nonneg_left hb1 ha0.le
        exact ⟨by nlinarith only [he.1,hlo,hb,ha0],by nlinarith only [he.2,hhi]⟩
    · intro j hj
      simp only [c,Fin.addCases_right] at hj
      exact ⟨by linarith only [hj.1,hab],by linarith only [hj.2,hab]⟩
  let y : Point G := fun e => if e ∈ G.fixedEdges then 1 else
    (v (Fin.castAdd 2 e) - (1-a)*x e)/a
  have hY (e : E G) : 1-2*b ≤ y e ∧ y e ≤ 1 := by
    by_cases he : e ∈ G.fixedEdges
    · simp only [y,he,ite_true,le_refl,and_true]
      linarith only [hb0]
    · have h := abs_le.mp (hStep (Fin.castAdd 2 e))
      simp only [c,Fin.addCases_left,he,ite_false] at h
      simp only [y,he,ite_false,le_div_iff₀ ha0,div_le_iff₀ ha0]
      exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hYD : G.diamond assembly y := by
    refine G.diamond_of_missing_sum assembly ha hn hN hf (fun e => (hY e).2) (fun e he => by simp [y,he]) ?_
    calc
      ∑ e, (1-y e) ≤ ∑ _e : E G, 2*b := sum_le_sum fun e _ => by linarith only [(hY e).1]
      _ = (G.m : ℝ)*(2*b) := by simp
      _ ≤ 1 := hbMass
  have hProj : project G v = G.mix a x y := by
    funext e
    by_cases he : e ∈ G.fixedEdges
    · simp only [project,he,ite_true,mix,y,G.fixed_eq_one hx.1 hf he,mul_one,sub_add_cancel]
    · simp only [project,mix,y,he,ite_false]
      field_simp [ha0.ne']
      <;> ring
  refine ⟨hBox,?_,?_⟩
  · rw [hProj]
    exact G.diamond_mix assembly ha0.le ha1 hx hYD
  · rw [hProj,G.z_mix,hOpt]
    have hz : inverseDyadic L ≤ G.zDiamond assembly :=
      hOpt ▸ G.z_lower_of_paid hx.1 hFree (inverse_dyadic_pos _).le hPrice
    have hz0 : 0 ≤ G.zDiamond assembly := (inverse_dyadic_pos _).le.trans hz
    have hy := (G.z_le_full_of_boxed hYD.1.1).trans hFull
    have haFull : 2*a*(2 : ℝ)^(2*L) ≤ inverseDyadic marginExponent * inverseDyadic L := by
      have hk : k = (marginExponent+L)+(2*L+2) := by omega
      change 2*inverseDyadic k*(2 : ℝ)^(2*L) ≤ _
      rw [hk,inv_pow_mul,inv_pow_mul,inv_pow_mul]
      norm_num [inverseDyadic]
      have hB : 0 < (2 : ℝ)^(2*L) := by positivity
      have hC : 0 ≤ ((2 : ℝ)^marginExponent)⁻¹ * ((2 : ℝ)^L)⁻¹ := by positivity
      calc
        _ = (((2 : ℝ)^marginExponent)⁻¹ * ((2 : ℝ)^L)⁻¹)/2 := by field_simp [hB.ne']; ring
        _ ≤ _ := by linarith only [hC]
    have hGap := (haFull.trans (mul_le_mul_of_nonneg_left hz (inverse_dyadic_pos _).le)).trans
      (mul_le_mul_of_nonneg_right margin_exponent_spec hz0)
    have hOm := mul_le_mul_of_nonneg_right (show 1-a ≤ 1 by linarith only [ha0]) hz0
    have h1 := mul_le_mul_of_nonneg_left hOm oracleFactor_pos.le
    have h2 := mul_le_mul_of_nonneg_left hy ha0.le
    have h3 := mul_le_mul_of_nonneg_left h2 oracleFactor_pos.le
    have h4 := mul_le_mul_of_nonneg_right oracleFactor_le_two (show 0 ≤ a*(2 : ℝ)^(2*L) by positivity)
    linarith only [hGap,h1,h3,h4]

end WeightedECSS.Rounding
