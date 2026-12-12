module

public import Model
import Solution.Graph.Connectivity

/-! Degree accounting for the cut relaxation. -/

public section
noncomputable section
open scoped BigOperators
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

variable (G : Graph)

theorem lo_subset_links : G.lo ⊆ G.links := by
  classical
  exact filter_subset _ _

theorem sum_singleton_cut (A : Edges G) (w : E G → ℝ)
    (h : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) :
    (∑ v : V G, ∑ e ∈ G.cut A {v}, w e) = 2 * ∑ e ∈ A, w e := by
  classical
  have hsum (v : V G) : (∑ e ∈ G.cut A {v}, w e) =
      ∑ e ∈ A, if ¬ ((G.ends e).1 = v ↔ (G.ends e).2 = v) then w e else 0 := by
    simp only [cut, sum_filter, mem_singleton]
  simp only [hsum, sum_comm (s := (univ : Shore G)) (t := A), mul_sum]
  apply sum_congr rfl
  intro e he
  let u := (G.ends e).1
  let v := (G.ends e).2
  have hne : u ≠ v := h e he
  have hfilter : univ.filter (fun a : V G => ¬ (u = a ↔ v = a)) = {u,v} := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    by_cases hu : a = u
    · subst a
      simp [hne.symm]
    · by_cases hv : a = v
      · subst a
        simp [hne]
      · simp [hu, hv, Ne.symm hu, Ne.symm hv]
  change (∑ a : V G, if ¬ (u = a ↔ v = a) then w e else 0) = _
  rw [← sum_filter, hfilter, sum_pair hne, two_mul]

theorem cut_box {x : Point G} (hx : G.cutFeasible x) {e : E G}
    (he : e ∈ G.links) : 0 ≤ x e ∧ x e ≤ 1 := by
  classical
  have hl := hx (.lower e) he
  have hu := hx (.upper e) he
  constructor
  · simpa [rowHolds, rhs, coeff, ite_mul, he] using hl
  · simpa [rowHolds, rhs, coeff, ite_mul, he] using hu

theorem spend_nonneg_of_links {A : Edges G} {x : Point G} (hx : G.cutFeasible x) (hA : A ⊆ G.links) :
    0 ≤ G.spend x A :=
  sum_nonneg fun e he => mul_nonneg (by exact_mod_cast G.nonneg e) (cut_box G hx (hA he)).1

theorem spend_le_z {A : Edges G} {x : Point G} (hx : G.cutFeasible x) (hA : A ⊆ G.links) :
    G.spend x A ≤ G.z x :=
  sum_le_sum_of_subset_of_nonneg hA fun e he _ =>
    mul_nonneg (by exact_mod_cast G.nonneg e) (cut_box G hx he).1

private theorem cut_lower {x : Point G} (hx : G.cutFeasible x) (S : Shore G)
    (hS : G.proper S) :
    2 - ((G.cut G.free S).card : ℝ) ≤ ∑ e ∈ G.cut G.links S, x e := by
  classical
  have h := hx (.cut S) hS
  simp only [rowHolds, rhs, coeff, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast,
    Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul] at h
  exact h.trans_eq (by rw [← sum_filter]; congr 1; ext e; simp [mem_cut_iff])

theorem cutFeasible_iff_capacity (x : Point G) :
    G.cutFeasible x ↔
      (∀ e ∈ G.links, 0 ≤ x e ∧ x e ≤ 1) ∧
      ∀ S, G.proper S → 2 ≤ (G.cut G.free S).card + ∑ e ∈ G.cut G.links S, x e := by
  classical
  refine ⟨fun hx => ⟨fun _ he => cut_box G hx he,fun S hS => ?_⟩,?_⟩
  · have h := cut_lower G hx S hS
    linarith
  · rintro ⟨hbox,hcap⟩ row hrow
    cases row with
    | cut S =>
      have h := hcap S hrow
      simp only [rowHolds, rhs, coeff, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast,
        Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, ← sum_filter]
      have hset : G.links.filter (· ∈ G.cut G.links S) = G.cut G.links S := by
        ext e
        simp [mem_cut_iff]
      rw [hset]
      linarith
    | lower e =>
      simp only [rowHolds, rhs, coeff, Int.cast_zero, Int.cast_ite, Int.cast_one, ite_mul,
        one_mul, zero_mul, sum_ite_eq', show e ∈ G.links from hrow, ite_true]
      exact (hbox e hrow).1
    | upper e =>
      simp only [rowHolds, rhs, coeff, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ite,
        ite_mul, neg_mul, one_mul, zero_mul, sum_ite_eq', show e ∈ G.links from hrow, ite_true]
      exact neg_le_neg (hbox e hrow).2

private theorem singleton_proper (hn : 2 ≤ G.n) (v : V G) : G.proper {v} := by
  refine ⟨singleton_nonempty _, fun h => ?_⟩
  have hc := congrArg Finset.card h
  simp at hc
  omega

theorem demand_lower {x : Point G} (hx : G.cutFeasible x) (hn : 2 ≤ G.n)
    (v : V G) : (G.demand v : ℝ) ≤ ∑ e ∈ G.cut G.links {v}, x e := by
  have hcut := cut_lower G hx {v} (singleton_proper G hn v)
  have hnon : 0 ≤ ∑ e ∈ G.cut G.links {v}, x e :=
    sum_nonneg fun e he => (cut_box G hx ((mem_cut_iff G _ _ _).mp he).1).1
  by_cases h : G.degree G.free v ≤ 2
  · unfold demand
    rw [Nat.cast_sub h]
    exact hcut
  · have hz : G.demand v = 0 := by unfold demand; omega
    simpa [hz] using hnon

private theorem demand_identity (hforest : G.forest G.free)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) :
    (∑ v : V G, (G.demand v : ℝ)) =
      2 * G.k + ∑ v : V G, ((G.degree G.free v - 2 : ℕ) : ℝ) := by
  have heuler := forest_card G G.free hforest
  have heuler' : (G.free.card : ℝ) + (G.k : ℝ) = G.n := by
    exact_mod_cast heuler
  have hdeg : (∑ v : V G, (G.degree G.free v : ℝ)) = 2 * G.free.card := by
    simpa [degree] using sum_singleton_cut G G.free (fun _ => 1) (fun e _ => hloop e)
  have hlocal (v : V G) : (G.demand v : ℝ) + G.degree G.free v =
      2 + ((G.degree G.free v - 2 : ℕ) : ℝ) := by
    have hnat : G.demand v + G.degree G.free v = 2 + (G.degree G.free v - 2) := by
      unfold demand
      omega
    exact_mod_cast hnat
  have hsum := sum_congr (s₁ := (univ : Shore G)) rfl (fun v _ => hlocal v)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [hdeg] at hsum
  linarith

/-- lem:degree -/
theorem degree_accounting (G : Graph) (K : ℚ) (x : Point G) (hx : G.context K x) :
    let mass := ∑ e ∈ G.links, x e
    let demand := ∑ v : V G, (G.demand v : ℝ)
    let branch := ∑ v : V G, ((G.degree G.free v - 2 : ℕ) : ℝ)
    (∑ v : V G, ∑ e ∈ G.cut G.links {v}, x e) = 2*mass ∧ demand ≤ 2*mass ∧
      demand = 2*G.k + branch ∧ 0 ≤ G.slack x ∧ branch ≤ 2*G.slack x ∧
      1 ≤ G.k ∧ G.k ≤ mass ∧ mass ≤ G.z x ∧
      (∑ e ∈ G.links \ G.lo, x e) ≤ G.internalPrice x ∧
      G.slack x / G.z x ∈ Set.Icc (0:ℝ) 1 ∧ G.delta x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨_, hn, ⟨hforest, hloop, _, hcost⟩, _, hcut⟩ := hx
  dsimp only
  have hdouble := sum_singleton_cut G G.links x (fun e _ => hloop e)
  have hdemand : (∑ v : V G, (G.demand v : ℝ)) ≤ 2 * ∑ e ∈ G.links, x e := by
    rw [← hdouble]
    exact sum_le_sum fun v _ => demand_lower G hcut hn v
  have hidentity := demand_identity G hforest hloop
  have hbranch : 0 ≤ ∑ v : V G, ((G.degree G.free v - 2 : ℕ) : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hmass : (G.k : ℝ) ≤ ∑ e ∈ G.links, x e := by linarith
  have hslack : 0 ≤ G.slack x := sub_nonneg.mpr hmass
  have hslack_branch : (∑ v : V G, ((G.degree G.free v - 2 : ℕ) : ℝ)) ≤ 2 * G.slack x := by
    unfold slack
    linarith
  let u : V G := ⟨0, by omega⟩
  have hk : 1 ≤ G.k := card_pos.mpr ⟨G.component G.free u, mem_image_of_mem _ (mem_univ u)⟩
  have hprice (A : Edges G) (hA : A ⊆ G.links) : (∑ e ∈ A, x e) ≤ G.spend x A := by
    apply sum_le_sum
    intro e he
    have hc : (1 : ℝ) ≤ G.c e := by exact_mod_cast (hcost e (hA he)).1
    simpa using mul_le_mul_of_nonneg_right hc (cut_box G hcut (hA he)).1
  have hz := hprice G.links (Subset.rfl)
  have hi := hprice (G.links \ G.lo) sdiff_subset
  have hz' : 0 < G.z x := by
    have hk' : (1 : ℝ) ≤ G.k := by exact_mod_cast hk
    change _ ≤ G.z x at hz
    linarith
  have hsdiv : G.slack x / G.z x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hslack hz'.le, (div_le_one hz').mpr (by
      have hk' : (0 : ℝ) ≤ G.k := Nat.cast_nonneg _
      unfold slack
      exact (sub_le_self _ hk').trans hz)⟩
  have hinternal : 0 ≤ G.internalPrice x := by
    unfold internalPrice spend
    exact sum_nonneg fun e he => mul_nonneg (by exact_mod_cast G.nonneg e)
      (cut_box G hcut (mem_sdiff.mp he).1).1
  have hquad_nonneg : 0 ≤ ∑ e ∈ G.lo, (G.c e : ℝ) * (x e)^2 :=
    sum_nonneg fun e _ => mul_nonneg (by exact_mod_cast G.nonneg e) (sq_nonneg _)
  have hquad : (∑ e ∈ G.lo, (G.c e : ℝ) * (x e)^2) ≤ G.spend x G.lo := by
    apply sum_le_sum
    intro e he
    have hb := cut_box G hcut (lo_subset_links G he)
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast G.nonneg e)
    nlinarith only [mul_nonneg hb.1 (sub_nonneg.mpr hb.2)]
  have hsplit : G.internalPrice x + G.spend x G.lo = G.z x :=
    sum_sdiff (lo_subset_links G)
  have hdelta : G.delta x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (add_nonneg hinternal hquad_nonneg) hz'.le,
      (div_le_one hz').mpr ((add_le_add_right hquad _).trans_eq hsplit)⟩
  exact ⟨hdouble, hdemand, hidentity, hslack, hslack_branch, hk, hmass, hz,
    hi, hsdiv, hdelta⟩

end BoundedWeights
