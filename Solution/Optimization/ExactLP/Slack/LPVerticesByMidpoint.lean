module

public import Solution.Optimization.ExactLP.Slack.BoundedLPVertices
import all Solution.Optimization.ExactLP.Slack.BoundedLPVertices
import Solution.Optimization.ExactLP.Imports

/-! # Characterizing the vertices of a rational LP by midpoints -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open scoped Matrix

private def lpMidpoint {n : ℕ} (x y : Fin n → ℚ) : Fin n → ℚ :=
  (1 / 2 : ℚ) • (x + y)

private theorem matrix_lp_feasible_small_step {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (x d : Fin n → ℚ) (hx : matrixLPFeasible A b x)
    (hTight : ∀ i ∈ matrixLPTightRows A b x, A i ⬝ᵥ d = 0) :
    ∃ t : ℚ, 0 < t ∧ matrixLPFeasible A b (x + t • d) ∧ matrixLPFeasible A b (x + (-t) • d) := by
  classical
  let bound : Option (Fin m) → ℚ
    | none => 1
    | some i => if A i ⬝ᵥ d = 0 then 1 else (A i ⬝ᵥ x - b i) / |A i ⬝ᵥ d|
  have hPos (j : Option (Fin m)) : 0 < bound j := by
    cases j with
    | none => exact zero_lt_one
    | some i =>
      by_cases hn : A i ⬝ᵥ d = 0
      · simpa only [bound, ite_eq_left hn] using (zero_lt_one : (0 : ℚ) < 1)
      · have hSlack : b i < A i ⬝ᵥ x := by
          refine (hx i).lt_of_ne (fun he => hn (hTight i ?_))
          exact (mem_matrix_lp_tight_rows A b x i).mpr he.symm
        simpa only [bound, ite_eq_right hn] using div_pos (sub_pos.mpr hSlack) (abs_pos.mpr hn)
  obtain ⟨j, _, hMin⟩ := Finset.exists_min_image Finset.univ bound ⟨none, Finset.mem_univ _⟩
  let t := bound j
  have ht : 0 < t := hPos j
  have hStep (s : ℚ) (hs : |s| = t) : matrixLPFeasible A b (x + s • d) := by
    intro i
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_cases hn : A i ⬝ᵥ d = 0
    · simpa only [hn, mul_zero, add_zero] using hx i
    · have hBound : t ≤ (A i ⬝ᵥ x - b i) / |A i ⬝ᵥ d| := by
        simpa only [bound, ite_eq_right hn] using hMin (some i) (Finset.mem_univ _)
      have hAbs : |s * (A i ⬝ᵥ d)| ≤ A i ⬝ᵥ x - b i := by
        rw [abs_mul, hs]
        exact (le_div_iff₀ (abs_pos.mpr hn)).mp hBound
      have hlo := (abs_le.mp hAbs).1
      linarith
  exact ⟨t, ht, hStep t (abs_of_pos ht), hStep (-t) (by rw [abs_neg, abs_of_pos ht])⟩

private theorem matrix_lp_vertex_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (x : Fin n → ℚ) (hx : matrixLPFeasible A b x) :
    matrixLPDetermined A b x ↔
      ∀ y z, matrixLPFeasible A b y → matrixLPFeasible A b z → lpMidpoint y z = x → y = x := by
  constructor
  · intro hd y z hy hz hMid
    have hY : y - x = 0 := by
      apply hd
      intro i hi
      have hTight := (mem_matrix_lp_tight_rows A b x i).mp hi
      have hAverage : A i ⬝ᵥ x = (1 / 2 : ℚ) * ((A i ⬝ᵥ y) + (A i ⬝ᵥ z)) := by
        rw [← hMid, lpMidpoint, dotProduct_smul, smul_eq_mul, dotProduct_add]
      rw [dotProduct_sub]
      have hyi := hy i
      have hzi := hz i
      linarith
    exact sub_eq_zero.mp hY
  · intro hVertex d hTight
    obtain ⟨t, ht, hy, hz⟩ := matrix_lp_feasible_small_step A b x d hx hTight
    have hMid : lpMidpoint (x + t • d) (x + (-t) • d) = x := by
      funext i
      simp only [lpMidpoint, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have he := hVertex _ _ hy hz hMid
    funext i
    have hi : x i + t * d i = x i := congrFun he i
    have hm : t * d i = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_left ht.ne'

private def listedLPMidpoint (a b : List ℚ) : List ℚ :=
  List.zipWith (fun x y => (x + y) / 2) a b

private theorem listed_lp_midpoint_of_fn {n : ℕ} (a b : Fin n → ℚ) :
    listedLPMidpoint (List.ofFn a) (List.ofFn b) = List.ofFn (lpMidpoint a b) := by
  apply List.ext_getElem
  · simp only [listedLPMidpoint, List.length_zipWith, List.length_ofFn, min_self]
  · intro i hi hj
    simp only [listedLPMidpoint, List.getElem_zipWith, List.getElem_ofFn, lpMidpoint, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]
    ring

private def ListedLPVertex (lp : ListedRationalLP) (x : List ℚ) : Prop :=
  ListedLPFeasible lp x ∧ ∀ a b, ListedLPFeasible lp a → ListedLPFeasible lp b → listedLPMidpoint a b = x → a = x

private theorem listed_lp_vertex_iff (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (x : Fin lp.1.length → ℚ) (hx : ListedLPFeasible lp (List.ofFn x)) :
    ListedLPVertex lp (List.ofFn x) ↔ matrixLPDetermined (listedLPCoefficients lp hr) (listedLPRhs lp) x := by
  have hFeas := listed_lp_feasible_of_fn_iff lp hr
  have hVertex := matrix_lp_vertex_iff (listedLPCoefficients lp hr) (listedLPRhs lp) x ((hFeas x).mp hx)
  rw [hVertex]
  constructor
  · intro h a b ha hb he
    apply List.ofFn_injective
    apply h.2 _ _ ((hFeas a).mpr ha) ((hFeas b).mpr hb)
    rw [listed_lp_midpoint_of_fn, he]
  · intro h
    refine ⟨hx, ?_⟩
    intro a b ha hb
    obtain ⟨u, rfl, hu⟩ := listed_lp_vectorize_feasible lp hr a ha
    obtain ⟨v, rfl, hv⟩ := listed_lp_vectorize_feasible lp hr b hb
    rw [listed_lp_midpoint_of_fn, List.ofFn_inj]
    exact fun hEq => congrArg List.ofFn (h u v hu hv hEq)

end BoundedWeights.ExactLP
