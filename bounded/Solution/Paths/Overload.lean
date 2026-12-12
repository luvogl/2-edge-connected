module

public import Model
import Solution.Graph.DegreeAccounting
import Solution.Paths.LayerMoments
import Solution.Paths.LayerStates
import Solution.Paths.LoadBanks
import Solution.Paths.LoadMeans
import Solution.Paths.Ports
import Solution.Paths.ResidualPrice
import Solution.Paths.TerminalLinks
import Solution.Probability.Expectation

/-! The expected overload of the layered fractional matching. -/

public section
noncomputable section
open Finset hiding expect
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

variable (G : Graph)

private def bankWeight {l : ℕ} (x : Point G) (i j : FreeComponent G) (d : Bool)
    (p q : Fin l × Bool) : ℝ := ∑ a ∈ neighborArcs G i j d, localArcWeight G x d a p q

private def bankMean (x : Point G) (i j : FreeComponent G) (d b : Bool) : ℝ :=
  ∑ a ∈ neighborArcs G i j d, x a.1 * portValue G (nearEndpoint G d a) d b

private def centeredBank {l : ℕ} (x : Point G) (i j : FreeComponent G) (d : Bool)
    (p q : Fin l × Bool) : ℝ := bankWeight G x i j d p q - bankMean G x i j d p.2

private lemma bankWeight_sum {l : ℕ} (x : Point G) (i j : FreeComponent G) (d : Bool) (p : Fin l × Bool) :
    (∑ q, bankWeight G x i j d p q) = 2*(l : ℝ) * bankMean G x i j d p.2 := by
  unfold bankWeight bankMean
  rw [sum_comm]
  simp only [localArcWeight_sum, mul_sum]

private lemma centeredBank_sum {l : ℕ} (x : Point G) (i j : FreeComponent G) (d : Bool) (p : Fin l × Bool) :
    (∑ q, centeredBank G x i j d p q) = 0 := by
  unfold centeredBank
  simp only [sum_sub_distrib, bankWeight_sum, sum_const, nsmul_eq_mul, card_univ, state_card_cast, sub_self]

private lemma load_deviation {l : ℕ} (x : Point G) (i : FreeComponent G) (d : Bool) (s : G.levelState l) :
    G.load s x i.val d - componentLoadMean G x i d (s i).2 =
      ∑ j ∈ (univ : Finset (FreeComponent G)).erase i, centeredBank G x i j d (s i) (s j) := by
  classical
  have hsum : G.load s x i.val d - componentLoadMean G x i d (s i).2 =
      ∑ j : FreeComponent G, centeredBank G x i j d (s i) (s j) := by
    rw [load_eq_componentArcs]
    unfold componentLoadMean
    rw [← sum_neighborArcs G i d (fun a => G.y s x a),
      ← sum_neighborArcs G i d (fun a => x a.1 * portValue G (nearEndpoint G d a) d (s i).2), ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold centeredBank bankWeight bankMean
    congr 1
    apply sum_congr rfl
    intro a ha
    obtain ⟨hlink,h₁,h₂⟩ := (mem_neighborArcs G).mp ha
    simpa only [h₁,h₂] using (localArcWeight_eq G x d a hlink s).symm
  rw [hsum]
  have hzero : centeredBank G x i i d (s i) (s i) = 0 := by
    simp [centeredBank, bankWeight, bankMean, neighborArcs_self]
  have he := sum_erase_add (univ : Finset (FreeComponent G)) (fun j => centeredBank G x i j d (s i) (s j))
    (mem_univ i)
  simpa only [hzero, add_zero] using he.symm

private lemma bank_variance (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    (w : List (G.levelState (layers K) × ℝ)) (hw : G.admissible w)
    (i j : FreeComponent G) (d : Bool) (hij : i ≠ j) :
    expect w (fun s => (centeredBank G x i j d (s i) (s j))^2) ≤
      16*(layers K : ℝ) * ∑ a ∈ neighborArcs G i j d, (x a.1)^2 := by
  classical
  let A := neighborArcs G i j d
  let mass := ∑ a ∈ A, x a.1
  let L : ℝ := layers K
  have hlN := layers_at_least_three hx.1.1
  have hl : 0 < layers K := by omega
  have hx₀ (a : Arc G) (ha : a ∈ A) : 0 ≤ x a.1 :=
    (cut_box G hx.1.2.2.2.2 ((lo_subset_links G) ((terminalLinks_subset G) ((mem_neighborArcs G).mp ha).1))).1
  have hmass : 0 ≤ mass := sum_nonneg hx₀
  have hcap : 0 ≤ 2*L*mass := by positivity
  have hweights (p q : Fin (layers K) × Bool) :
      0 ≤ bankWeight G x i j d p q ∧ bankWeight G x i j d p q ≤ 2*L*mass := by
    unfold bankWeight
    change 0 ≤ ∑ a ∈ A, _ ∧ _ ≤ _
    refine ⟨sum_nonneg fun a ha => (localArcWeight_bounds G x d a (hx₀ a ha) p q).1, ?_⟩
    unfold mass
    rw [mul_sum]
    exact sum_le_sum fun a ha => (localArcWeight_bounds G x d a (hx₀ a ha) p q).2
  have hmean (p : Fin (layers K) × Bool) : bankMean G x i j d p.2 ≤ mass :=
    sum_le_sum fun a ha => mul_le_of_le_one_right (hx₀ a ha)
      (portValue_nonneg_le_one G (nearEndpoint G d a) d p.2).2
  have hu := expect_pair_centered_sq_le G hl w hw hij (bankWeight G x i j d)
    (fun p => bankMean G x i j d p.2) (2*L*mass) mass hcap hweights hmean (bankWeight_sum G x i j d)
  have hcard := card_neighborArcs G K x hx i j d hij
  have hcard' : (A.card : ℝ) ≤ 8 := by
    change ((neighborArcs G i j d).card : ℝ) ≤ 8
    exact_mod_cast hcard
  have hmassSq : mass^2 ≤ (A.card : ℝ) * ∑ a ∈ A, (x a.1)^2 := by
    have ht := sum_sq_le_sum_mul_sum_of_sq_le_mul A (r := fun a => x a.1) (f := fun _ => (1:ℝ))
      (g := fun a => (x a.1)^2) (fun _ _ => zero_le_one) (fun a _ => sq_nonneg _) (fun a _ => by simp)
    simpa only [sum_const, nsmul_eq_mul, mul_one] using ht
  have hmassSq' := hmassSq.trans (mul_le_mul_of_nonneg_right hcard' (sum_nonneg fun _ _ => sq_nonneg _))
  refine hu.trans ?_
  have hh := mul_le_mul_of_nonneg_left hmassSq' (show 0 ≤ 2*L by positivity)
  change 2*L*mass*mass ≤ 16*L*∑ a ∈ A, (x a.1)^2
  linarith only [hh]

private def varianceBudget (K : ℚ) (x : Point G) (i : FreeComponent G) (d : Bool) : ℝ :=
  16*(layers K : ℝ) * ∑ a ∈ componentArcs G i d, (x a.1)^2

private lemma varianceBudget_nonneg (K : ℚ) (x : Point G) (i : FreeComponent G) (d : Bool) :
    0 ≤ varianceBudget G K x i d :=
  mul_nonneg (by positivity) (sum_nonneg fun a _ => sq_nonneg (x a.1))

private lemma load_variance (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    (w : List (G.levelState (layers K) × ℝ)) (hw : G.admissible w) (i : FreeComponent G) (d : Bool) :
    expect w (fun s => (G.load s x i.val d - componentLoadMean G x i d (s i).2)^2) ≤
      varianceBudget G K x i d := by
  classical
  simp only [load_deviation G]
  rw [expect_centered_sq_sum G w hw i (univ.erase i) (notMem_erase _ _) (fun j => centeredBank G x i j d)
    (fun j _ p => centeredBank_sum G x i j d p)]
  calc
    _ ≤ ∑ j ∈ univ.erase i, 16*(layers K : ℝ) * ∑ a ∈ neighborArcs G i j d, (x a.1)^2 := by
      apply sum_le_sum
      intro j hj
      exact bank_variance G K x hx w hw i j d (Ne.symm (mem_erase.mp hj).1)
    _ ≤ ∑ j : FreeComponent G, 16*(layers K : ℝ) * ∑ a ∈ neighborArcs G i j d, (x a.1)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        mul_nonneg (by positivity) (sum_nonneg fun a _ => sq_nonneg (x a.1)))
    _ = _ := by
      rw [← mul_sum, sum_neighborArcs G]
      rfl

private lemma varianceBudget_total (K : ℚ) (x : Point G) (hx : G.pathContext K x) :
    (∑ i : FreeComponent G, ∑ d : Bool, varianceBudget G K x i d) ≤
      64*(layers K : ℝ)*G.delta x*G.z x := by
  classical
  have hsum : (∑ i : FreeComponent G, ∑ d : Bool, ∑ a ∈ componentArcs G i d, (x a.1)^2) =
      4*∑ e ∈ G.terminalLinks, (x e)^2 := by
    rw [sum_comm]
    simp only [sum_componentArcs G]
    rw [Fintype.sum_bool, sum_product]
    simp only [Fintype.sum_bool, ← two_mul, ← mul_sum]
    ring
  have hmon : (∑ e ∈ G.terminalLinks, (x e)^2) ≤ ∑ e ∈ G.terminalLinks, (G.c e : ℝ)*(x e)^2 := by
    apply sum_le_sum
    intro e he
    have hc : (1 : ℝ) ≤ G.c e := by
      exact_mod_cast (hx.1.2.2.1.2.2.2 e (lo_subset_links G ((terminalLinks_subset G) he))).1
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (sq_nonneg (x e))
  have hq := square_price_le_delta G K x hx.1 G.terminalLinks ((terminalLinks_subset G).trans (lo_subset_links G))
  unfold varianceBudget
  simp_rw [← mul_sum]
  rw [hsum]
  have hscale : 0 ≤ 64*(layers K : ℝ) := by positivity
  have hbound := mul_le_mul_of_nonneg_left (hmon.trans hq) hscale
  linarith only [hbound]

private lemma varianceBudget_sqrt_total (K : ℚ) (x : Point G) (hx : G.pathContext K x) :
    (∑ i : FreeComponent G, ∑ d : Bool, Real.sqrt (varianceBudget G K x i d)) ≤
      12*Real.sqrt (G.k*(layers K : ℝ)*G.delta x*G.z x) := by
  classical
  let A := FreeComponent G × Bool
  let B (a : A) := varianceBudget G K x a.1 a.2
  have hB (a : A) : 0 ≤ B a := varianceBudget_nonneg G K x a.1 a.2
  have hcard : (Fintype.card A : ℝ) = 2*G.k := by
    simp [A, FreeComponent, Fintype.card_prod, Graph.k, mul_comm]
  have hBtot : (∑ a : A, B a) ≤ 64*(layers K : ℝ)*G.delta x*G.z x := by
    rw [Fintype.sum_prod_type]
    exact varianceBudget_total G K x hx
  have hbase : 0 ≤ G.k*(layers K : ℝ)*G.delta x*G.z x := by
    have hq : 0 ≤ G.delta x * G.z x := by
      simpa using (square_price_le_delta G K x hx.1 ∅ (empty_subset _))
    rw [mul_assoc ((G.k : ℝ) * (layers K : ℝ))]
    exact mul_nonneg (by positivity) hq
  have hsq : (∑ a : A, Real.sqrt (B a))^2 ≤ (2*G.k) * ∑ a : A, B a := by
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset A)
      (r := fun a => Real.sqrt (B a)) (f := fun _ => (1:ℝ)) (g := B)
      (fun _ _ => zero_le_one) (fun a _ => hB a)
      (fun a _ => by rw [Real.sq_sqrt (hB a), one_mul])
    simpa only [sum_const, nsmul_eq_mul, card_univ, mul_one, hcard] using h
  rw [← Fintype.sum_prod_type (fun a : A => Real.sqrt (B a))]
  change (∑ a : A, Real.sqrt (B a)) ≤ _
  apply (sq_le_sq₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hbase]
  have hprod := mul_le_mul_of_nonneg_left hBtot (show 0 ≤ 2*(G.k:ℝ) by positivity)
  linarith only [hsq, hprod, hbase]

/-- lem:overload -/
theorem overload_bound (G : Graph) (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    (w : List (G.levelState (layers K) × ℝ)) (hw : G.admissible w) :
    expect w (fun s => G.overload s x) ≤ 2*G.slack x + 12*Real.sqrt (G.k*(layers K : ℝ)*G.delta x*G.z x) := by
  classical
  let μ (s : G.levelState (layers K)) (i : FreeComponent G) (d : Bool) := componentLoadMean G x i d (s i).2
  let fluct (s : G.levelState (layers K)) (i : FreeComponent G) (d : Bool) := G.load s x i.val d - μ s i d
  have h_abs (i : FreeComponent G) (d : Bool) : expect w (fun s => |fluct s i d|) ≤
        Real.sqrt (varianceBudget G K x i d) := by
    apply Real.le_sqrt_of_sq_le
    have h := expect_sq_le w hw.1 hw.2.1 (fun s => |fluct s i d|)
    simp only [sq_abs] at h
    exact h.trans (load_variance G K x hx w hw i d)
  have hpoint (s : G.levelState (layers K)) : G.overload s x ≤ 2*G.slack x +
      ∑ i : FreeComponent G, ∑ d : Bool, |fluct s i d| := by
    have ho : G.overload s x = ∑ i : FreeComponent G, ∑ d : Bool, max 0 (G.load s x i.val d - 1) := by
      unfold overload
      simp only [Fintype.sum_bool, univ_eq_attach]
      exact (sum_attach _ (fun C => max 0 (G.load s x C true - 1) + max 0 (G.load s x C false - 1))).symm
    rw [ho]
    have hh : (∑ i : FreeComponent G, ∑ d : Bool, max 0 (G.load s x i.val d - 1)) ≤
        ∑ i : FreeComponent G, ∑ d : Bool, (max 0 (μ s i d - 1) + |fluct s i d|) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro d _
      apply max_le
      · exact add_nonneg (le_max_left _ _) (abs_nonneg _)
      · have h := le_abs_self (fluct s i d)
        have hm := le_max_right (0 : ℝ) (μ s i d - 1)
        unfold fluct at h
        linarith only [h,hm]
    simp only [sum_add_distrib] at hh
    exact hh.trans (add_le_add_left (sum_loadMean_excess G K x hx (fun i => (s i).2)) _)
  calc
    _ ≤ expect w (fun s => 2*G.slack x + ∑ i : FreeComponent G, ∑ d : Bool, |fluct s i d|) :=
      expect_mono w hw.1 fun a _ => hpoint a.1
    _ = 2*G.slack x + ∑ i : FreeComponent G, ∑ d : Bool, expect w (fun s => |fluct s i d|) := by
      rw [expect_add, expect_const w hw.2.1, expect_finset_sum]
      simp only [expect_finset_sum]
    _ ≤ 2*G.slack x + ∑ i : FreeComponent G, ∑ d : Bool, Real.sqrt (varianceBudget G K x i d) :=
      add_le_add_right (sum_le_sum fun i _ => sum_le_sum fun d _ => h_abs i d) _
    _ ≤ _ := add_le_add_right (varianceBudget_sqrt_total G K x hx) _

end BoundedWeights
