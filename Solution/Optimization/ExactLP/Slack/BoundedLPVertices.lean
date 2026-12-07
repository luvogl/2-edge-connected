module

public import Solution.Optimization.ExactLP.Slack.OptimizationReduction
import all Solution.Optimization.ExactLP.Slack.OptimizationReduction
import Solution.Optimization.ExactLP.Imports
import Mathlib.Data.Matrix.Mul

/-! # Vertices of bounded rational linear programs -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open scoped Matrix

private def matrixLPFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (x : Fin n → ℚ) : Prop :=
  ∀ i, b i ≤ A i ⬝ᵥ x

private noncomputable def matrixLPTightRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (x : Fin n → ℚ) : Finset (Fin m) :=
  univ.filter fun i => A i ⬝ᵥ x = b i

private theorem mem_matrix_lp_tight_rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (x : Fin n → ℚ) (i : Fin m) :
    i ∈ matrixLPTightRows A b x ↔ A i ⬝ᵥ x = b i := by
  simp [matrixLPTightRows]

private def matrixLPDetermined {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (x : Fin n → ℚ) : Prop :=
  ∀ d : Fin n → ℚ, (∀ i ∈ matrixLPTightRows A b x, A i ⬝ᵥ d = 0) → d = 0

private theorem exists_limiting_lp_row {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (x d : Fin n → ℚ) (hx : matrixLPFeasible A b x) (hd : d ≠ 0)
    (bounded : ∃ B : ℚ, ∀ y, matrixLPFeasible A b y → ∀ j, |y j| ≤ B) :
    ∃ i, A i ⬝ᵥ d < 0 := by
  by_contra! h
  obtain ⟨B, hB⟩ := bounded
  have hj : ∃ j, d j ≠ 0 := by
    by_contra! hf
    exact hd (funext hf)
  obtain ⟨j, hj⟩ := hj
  have hB0 : 0 ≤ B := (abs_nonneg (x j)).trans (hB x hx j)
  let t := (B + |x j| + 1) / |d j|
  have ht : 0 ≤ t := div_nonneg (by positivity) (abs_nonneg _)
  let y := x + t • d
  have hy : matrixLPFeasible A b y := by
    intro i
    change b i ≤ A i ⬝ᵥ (x + t • d)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact (hx i).trans (le_add_of_nonneg_right (mul_nonneg ht (h i)))
  have hMagnitude : |t * d j| = B + |x j| + 1 := by
    rw [abs_mul, abs_of_nonneg ht]
    exact div_mul_cancel₀ _ (abs_ne_zero.mpr hj)
  have hDifference : t * d j = y j - x j := by
    change t * d j = x j + t * d j - x j
    ring
  have hBound := abs_sub (y j) (x j)
  rw [← hDifference, hMagnitude] at hBound
  linarith [hB y hy j]

/-- Move along a direction that fixes the tight rows, up to the first new tight row. -/
private theorem extend_lp_tight_rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (cost x d : Fin n → ℚ) (hx : matrixLPFeasible A b x) (hd : d ≠ 0)
    (hTight : ∀ i ∈ matrixLPTightRows A b x, A i ⬝ᵥ d = 0) (hCost : 0 ≤ cost ⬝ᵥ d)
    (bounded : ∃ B : ℚ, ∀ y, matrixLPFeasible A b y → ∀ j, |y j| ≤ B) :
    ∃ y, matrixLPFeasible A b y ∧ cost ⬝ᵥ x ≤ cost ⬝ᵥ y ∧
      matrixLPTightRows A b x ⊂ matrixLPTightRows A b y := by
  let limiting : Finset (Fin m) := univ.filter fun i => A i ⬝ᵥ d < 0
  let step (i : Fin m) := (A i ⬝ᵥ x - b i) / (-(A i ⬝ᵥ d))
  have hNonempty : limiting.Nonempty := by
    obtain ⟨i, hi⟩ := exists_limiting_lp_row A b x d hx hd bounded
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hMin⟩ := exists_min_image limiting step hNonempty
  have hj' : A j ⬝ᵥ d < 0 := (mem_filter.mp hj).2
  have ht : 0 ≤ step j := div_nonneg (sub_nonneg.mpr (hx j)) (neg_nonneg.mpr hj'.le)
  let y := x + step j • d
  have hEval (c : Fin n → ℚ) : c ⬝ᵥ y = c ⬝ᵥ x + step j * (c ⬝ᵥ d) := by
    simp only [y, dotProduct_add, dotProduct_smul, smul_eq_mul]
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    rw [hEval]
    by_cases hi : A i ⬝ᵥ d < 0
    · have hLe := hMin i (mem_filter.mpr ⟨mem_univ _, hi⟩)
      have hProd : step j * (-(A i ⬝ᵥ d)) ≤ A i ⬝ᵥ x - b i :=
        (le_div_iff₀ (neg_pos.mpr hi)).mp hLe
      linarith
    · exact (hx i).trans (le_add_of_nonneg_right (mul_nonneg ht (le_of_not_gt hi)))
  · rw [hEval]
    exact le_add_of_nonneg_right (mul_nonneg ht hCost)
  · apply ssubset_iff_subset_ne.mpr
    constructor
    · intro i hi
      apply (mem_matrix_lp_tight_rows A b y i).mpr
      rw [hEval, hTight i hi, mul_zero, add_zero]
      exact (mem_matrix_lp_tight_rows A b x i).mp hi
    · intro he
      have hjMem : j ∈ matrixLPTightRows A b y := by
        apply (mem_matrix_lp_tight_rows A b y j).mpr
        have hProduct : step j * (-(A j ⬝ᵥ d)) = A j ⬝ᵥ x - b j :=
          div_mul_cancel₀ _ (neg_ne_zero.mpr hj'.ne)
        rw [hEval]
        linarith
      have hZero := hTight j (he.symm ▸ hjMem)
      exact hj'.ne hZero

/-- Every feasible point can be matched or improved by a point uniquely
determined by its tight constraints. This includes lower-dimensional feasible sets. -/
private theorem matrix_lp_exists_determined_dominating {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (cost x : Fin n → ℚ) (hx : matrixLPFeasible A b x)
    (bounded : ∃ B : ℚ, ∀ y, matrixLPFeasible A b y → ∀ j, |y j| ≤ B) :
    ∃ y, matrixLPFeasible A b y ∧ cost ⬝ᵥ x ≤ cost ⬝ᵥ y ∧ matrixLPDetermined A b y := by
  classical
  let candidates := (range (m + 1)).filter fun k =>
    ∃ y, matrixLPFeasible A b y ∧ cost ⬝ᵥ x ≤ cost ⬝ᵥ y ∧ (matrixLPTightRows A b y).card = k
  have hCard (y : Fin n → ℚ) : (matrixLPTightRows A b y).card ∈ range (m + 1) := by
    apply mem_range.mpr
    simpa only [Fintype.card_fin] using Nat.lt_succ_of_le (card_le_univ (matrixLPTightRows A b y))
  have hNonempty : candidates.Nonempty :=
    ⟨_, mem_filter.mpr ⟨hCard x, x, hx, le_rfl, rfl⟩⟩
  obtain ⟨k, hk, hMax⟩ := exists_max_image candidates id hNonempty
  obtain ⟨y, hy, hCost, hTightCard⟩ := (mem_filter.mp hk).2
  refine ⟨y, hy, hCost, ?_⟩
  intro d hTight
  by_contra hd
  have escape (e : Fin n → ℚ) (he : e ≠ 0) (hRows : ∀ i ∈ matrixLPTightRows A b y, A i ⬝ᵥ e = 0)
      (hObj : 0 ≤ cost ⬝ᵥ e) : False := by
    obtain ⟨z, hz, hyz, hSubset⟩ := extend_lp_tight_rows A b cost y e hy he hRows hObj bounded
    have hMem : (matrixLPTightRows A b z).card ∈ candidates :=
      mem_filter.mpr ⟨hCard z, z, hz, hCost.trans hyz, rfl⟩
    have hBound : (matrixLPTightRows A b z).card ≤ k := hMax _ hMem
    exact (not_lt_of_ge (hTightCard ▸ hBound)) (card_lt_card hSubset)
  by_cases hSign : 0 ≤ cost ⬝ᵥ d
  · exact escape d hd hTight hSign
  · exact escape (-d) (neg_ne_zero.mpr hd) (fun i hi => by rw [dotProduct_neg, hTight i hi, neg_zero])
      (by rw [dotProduct_neg]; exact neg_nonneg.mpr (le_of_not_ge hSign))

/-- A nonempty bounded rational LP has an optimum determined by its tight rows. -/
private theorem matrix_lp_exists_determined_optimum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (cost : Fin n → ℚ) (feasible : ∃ x, matrixLPFeasible A b x)
    (bounded : ∃ B : ℚ, ∀ y, matrixLPFeasible A b y → ∀ j, |y j| ≤ B) :
    ∃ x, matrixLPFeasible A b x ∧ matrixLPDetermined A b x ∧
      ∀ y, matrixLPFeasible A b y → cost ⬝ᵥ y ≤ cost ⬝ᵥ x := by
  classical
  let vertices : Set (Fin n → ℚ) := {x | matrixLPFeasible A b x ∧ matrixLPDetermined A b x}
  have hInj : Set.InjOn (matrixLPTightRows A b) vertices := by
    intro x hx y hy he
    have hd : y - x = 0 := hx.2 (y - x) fun i hi => by
      have hi' : i ∈ matrixLPTightRows A b y := he ▸ hi
      rw [dotProduct_sub, (mem_matrix_lp_tight_rows A b y i).mp hi',
        (mem_matrix_lp_tight_rows A b x i).mp hi, sub_self]
    exact (sub_eq_zero.mp hd).symm
  have hFinite : vertices.Finite := Set.Finite.of_finite_image (Set.toFinite _) hInj
  obtain ⟨x, hx⟩ := feasible
  obtain ⟨y, hy, _, hy'⟩ := matrix_lp_exists_determined_dominating A b cost x hx bounded
  have hNonempty : hFinite.toFinset.Nonempty := ⟨y, hFinite.mem_toFinset.mpr ⟨hy, hy'⟩⟩
  obtain ⟨u, hu, hMax⟩ := exists_max_image hFinite.toFinset (fun w => cost ⬝ᵥ w) hNonempty
  have hVert : u ∈ vertices := hFinite.mem_toFinset.mp hu
  refine ⟨u, hVert.1, hVert.2, ?_⟩
  intro v hv
  obtain ⟨w, hw, hvw, hDet⟩ := matrix_lp_exists_determined_dominating A b cost v hv bounded
  exact hvw.trans (hMax w (hFinite.mem_toFinset.mpr ⟨hw, hDet⟩))

private def listedLPRhs (lp : ListedRationalLP) (i : Fin lp.2.length) : ℚ :=
  lp.2[i.val].1

private def listedLPCoefficients (lp : ListedRationalLP) (rectangular : ListedLPRectangular lp) :
    Matrix (Fin lp.2.length) (Fin lp.1.length) ℚ :=
  Matrix.of fun i j => (lp.2[i.val].2)[j.val]'(by
    rw [rectangular _ (List.getElem_mem i.isLt)]
    exact j.isLt)

private def listedLPObjective (lp : ListedRationalLP) (j : Fin lp.1.length) : ℚ :=
  lp.1[j.val]

private theorem listed_dot_of_fn {n : ℕ} (a x : Fin n → ℚ) :
    listedDot (List.ofFn a) (List.ofFn x) = a ⬝ᵥ x := by
  have hZip : List.zipWith (· * ·) (List.ofFn a) (List.ofFn x) = List.ofFn (fun j => a j * x j) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_zipWith, List.getElem_ofFn]
  rw [listedDot, hZip, List.sum_ofFn]
  rfl

private theorem listed_lp_row_coefficients (lp : ListedRationalLP) (h : ListedLPRectangular lp) (i : Fin lp.2.length) :
    List.ofFn (listedLPCoefficients lp h i) = lp.2[i.val].2 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, h _ (List.getElem_mem i.isLt)]
  · intro j hj hk
    simp only [List.getElem_ofFn, listedLPCoefficients, Matrix.of_apply]

private theorem listed_lp_feasible_of_fn_iff (lp : ListedRationalLP) (h : ListedLPRectangular lp)
    (x : Fin lp.1.length → ℚ) :
    ListedLPFeasible lp (List.ofFn x) ↔ matrixLPFeasible (listedLPCoefficients lp h) (listedLPRhs lp) x := by
  have hRow (i : Fin lp.2.length) : listedDot (lp.2[i.val].2) (List.ofFn x) = listedLPCoefficients lp h i ⬝ᵥ x := by
    rw [← listed_lp_row_coefficients lp h i, listed_dot_of_fn]
  constructor
  · intro hf i
    exact (hRow i) ▸ hf.2 _ (List.getElem_mem i.isLt)
  · intro hf
    refine ⟨List.length_ofFn, ?_⟩
    intro row hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [hRow ⟨i, hi⟩]
    exact hf ⟨i, hi⟩

private theorem listed_lp_objective_of_fn (lp : ListedRationalLP) (x : Fin lp.1.length → ℚ) :
    listedDot lp.1 (List.ofFn x) = listedLPObjective lp ⬝ᵥ x := by
  have h : List.ofFn (listedLPObjective lp) = lp.1 := List.ofFn_getElem
  rw [← listed_dot_of_fn, h]

private theorem listed_lp_vectorize_feasible (lp : ListedRationalLP) (h : ListedLPRectangular lp) (values : List ℚ)
    (hf : ListedLPFeasible lp values) :
    ∃ x : Fin lp.1.length → ℚ, values = List.ofFn x ∧
      matrixLPFeasible (listedLPCoefficients lp h) (listedLPRhs lp) x := by
  let x (j : Fin lp.1.length) := values[j.val]'(hf.1.symm ▸ j.isLt)
  have hList : values = List.ofFn x := by
    apply List.ext_getElem
    · rw [List.length_ofFn, hf.1]
    · intro i hi hi'
      simp only [List.getElem_ofFn, x]
  exact ⟨x, hList, (listed_lp_feasible_of_fn_iff lp h x).mp (hList ▸ hf)⟩

private theorem listed_lp_matrix_bounded (lp : ListedRationalLP) (h : ListedLPRectangular lp) (hb : ListedLPBounded lp) :
    ∃ B : ℚ, ∀ x, matrixLPFeasible (listedLPCoefficients lp h) (listedLPRhs lp) x → ∀ j, |x j| ≤ B := by
  obtain ⟨B, hB⟩ := hb
  exact ⟨B, fun x hx j => hB (List.ofFn x) ((listed_lp_feasible_of_fn_iff lp h x).mpr hx) _ (List.mem_ofFn.mpr ⟨j, rfl⟩)⟩

private theorem listed_lp_exists_determined_optimum (lp : ListedRationalLP) (h : ListedLPRectangular lp)
    (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    ∃ x, ListedLPOptimal lp (List.ofFn x) ∧ matrixLPDetermined (listedLPCoefficients lp h) (listedLPRhs lp) x := by
  obtain ⟨values, hValues⟩ := hf
  obtain ⟨v, _, hv⟩ := listed_lp_vectorize_feasible lp h values hValues
  obtain ⟨x, hx, hx', hBest⟩ := matrix_lp_exists_determined_optimum (listedLPCoefficients lp h) (listedLPRhs lp)
    (listedLPObjective lp) ⟨v, hv⟩ (listed_lp_matrix_bounded lp h hb)
  refine ⟨x, ⟨(listed_lp_feasible_of_fn_iff lp h x).mpr hx, ?_⟩, hx'⟩
  intro other hOther
  obtain ⟨y, rfl, hy⟩ := listed_lp_vectorize_feasible lp h other hOther
  simpa only [listed_lp_objective_of_fn] using hBest y hy

end BoundedWeights.ExactLP
