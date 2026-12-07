module

public import Solution.Optimization.ExactLP.Model
public import Mathlib.Analysis.Convex.Hull
import Solution.Optimization.ExactLP.Imports

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

/-!
Partial formalization of the forest augmentation challenge. The proofs cover
feasibility, parity separation, contraction, and parts of the rounding analysis.
-/

private theorem edgeCut_installed (G : Instance) (A : Purchase G) (U : Shore G) :
    G.edgeCut (G.installed A) U = (G.cutFree U).disjSum (G.cutLinks U ∩ A) := by
  classical
  ext e
  rw [Instance.edgeCut, mem_filter]
  cases e <;> simp [Instance.installed, Instance.ends, Instance.cutFree,
    Instance.cutLinks, and_comm]

private theorem edgeCut_erase (G : Instance) (E : Finset (Edge G)) (e : Edge G)
    (U : Shore G) :
    G.edgeCut (E.erase e) U = (G.edgeCut E U).erase e := by
  classical
  ext f
  simp [Instance.edgeCut, and_assoc]

theorem augmentation_iff_connected_bridgeless (G : Instance) (A : Purchase G) :
    G.Augments A ↔ G.Connected (G.installed A) ∧
      ∀ e ∈ G.installed A, G.Connected ((G.installed A).erase e) := by
  classical
  have cutCard (U : Shore G) : (G.edgeCut (G.installed A) U).card =
      (G.cutFree U).card + (G.cutLinks U ∩ A).card := by
    rw [edgeCut_installed, card_disjSum]
  constructor
  · intro ha
    constructor
    · intro U hU
      apply card_pos.mp
      rw [cutCard]
      exact lt_of_lt_of_le (by decide) (ha U hU)
    · intro e _ U hU
      rw [edgeCut_erase]
      apply card_pos.mp
      have h := ha U hU
      rw [← cutCard] at h
      by_cases he : e ∈ G.edgeCut (G.installed A) U
      · rw [card_erase_of_mem he]
        omega
      · rw [erase_eq_of_notMem he]
        omega
  · rintro ⟨hc, hd⟩ U hU
    rw [← cutCard]
    obtain ⟨e, he⟩ := hc U hU
    have he' : e ∈ G.installed A := (mem_filter.mp he).1
    have hn := card_pos.mpr (hd e he' U hU)
    rw [edgeCut_erase, card_erase_of_mem he] at hn
    omega

theorem feasibility_test (G : Instance) :
    (∃ A, G.Augments A) ↔ G.Augments Finset.univ := by
  constructor
  · rintro ⟨A, hA⟩ U hU
    have hm : G.cutLinks U ∩ A ⊆ G.cutLinks U ∩ univ :=
      fun _ he => mem_inter.mpr ⟨(mem_inter.mp he).1, mem_univ _⟩
    exact (hA U hU).trans (Nat.add_le_add_left (card_le_card hm) _)
  · exact fun h => ⟨univ, h⟩

private theorem base_boxes_over {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : Instance) (x : Fin G.m → K) (hx : ∀ i, G.validIndex i → (G.baseRow i).Holds x)
    (e : Fin G.m) : 0 ≤ x e ∧ x e ≤ 1 := by
  have h₀ := hx (.lower e) trivial
  have h₁ := hx (.upper e) trivial
  simp [Row.Holds, Instance.baseRow] at h₀ h₁
  exact ⟨h₀,h₁⟩

private theorem base_cut_over {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : Instance) (x : Fin G.m → K) (hx : ∀ i, G.validIndex i → (G.baseRow i).Holds x)
    (U : Shore G) (hU : G.Proper U) :
    2 ≤ (G.cutFree U).card + (∑ e ∈ G.cutLinks U, x e) := by
  have h := hx (.cut U) hU
  simp only [Row.Holds, Instance.baseRow, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast,
    Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul] at h
  rw [← sum_filter, filter_mem_eq_inter, univ_inter] at h
  change 2 - (G.cutFree U).card ≤ (∑ e ∈ G.cutLinks U, x e) at h
  linarith

private theorem base_boxes (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (e : Fin G.m) : 0 ≤ x e ∧ x e ≤ 1 :=
  base_boxes_over G x hx e

private theorem base_cut (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (U : Shore G) (hU : G.Proper U) :
    2 ≤ (G.cutFree U).card + G.mass x (G.cutLinks U) :=
  base_cut_over G x hx U hU

private theorem row_incidence (G : Instance) (A : Purchase G) (r : Row G) :
    r.Holds (G.incidence A) ↔ r.rhs ≤ ∑ e ∈ A, r.coeff e := by
  simp only [Row.Holds, Instance.incidence, mul_ite, mul_one, mul_zero, ← sum_filter,
    filter_mem_eq_inter, univ_inter, ← Int.cast_sum, Int.cast_le]

private theorem halfCeil_mono' {a b : ℤ} (h : a ≤ b) : halfCeil a ≤ halfCeil b := by
  unfold halfCeil
  omega

private theorem halfCeil_double (a : ℤ) : halfCeil (2 * a) = a := by
  unfold halfCeil
  omega

private theorem integral_base (G : Instance) (A : Purchase G) (hA : G.Augments A)
    (i : RowIndex G) (hi : G.validIndex i) : (G.baseRow i).Holds (G.incidence A) := by
  classical
  rw [row_incidence]
  cases i with
  | cut U =>
    have h := hA U hi
    simp only [Instance.baseRow, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have heq : A.filter (fun e => e ∈ G.cutLinks U) = G.cutLinks U ∩ A := by
      ext e
      simp [and_comm]
    rw [heq]
    omega
  | lower e =>
    exact sum_nonneg fun j _ => by
      simp only [Instance.baseRow]
      split <;> omega
  | upper e =>
    simp only [Instance.baseRow, ← sum_filter]
    by_cases he : e ∈ A
    · rw [show A.filter (fun j => j = e) = {e} by
        ext j
        by_cases hj : j = e <;> simp_all]
      simp
    · rw [show A.filter (fun j => j = e) = ∅ by
        ext j
        by_cases hj : j = e <;> simp_all]
      simp

theorem integral_validity (G : Instance) (A : Purchase G) (hA : G.Augments A) :
    G.HalfFeasible (G.incidence A) := by
  intro r hr
  rcases hr with ⟨i, hi, rfl⟩ | ⟨I, hI, rfl⟩
  · exact integral_base G A hA i hi
  · rw [row_incidence]
    have hSum : (∑ i ∈ I, (G.baseRow i).rhs) ≤
        ∑ e ∈ A, ∑ i ∈ I, (G.baseRow i).coeff e := by
      rw [sum_comm]
      exact sum_le_sum fun i hi => (row_incidence G A _).mp (integral_base G A hA i (hI i hi))
    have hRound : (∑ e ∈ A, ∑ i ∈ I, (G.baseRow i).coeff e) ≤
        ∑ e ∈ A, 2 * halfCeil (∑ i ∈ I, (G.baseRow i).coeff e) := by
      apply sum_le_sum
      intro e _
      unfold halfCeil
      omega
    rw [← mul_sum] at hRound
    change halfCeil (∑ i ∈ I, (G.baseRow i).rhs) ≤
      ∑ e ∈ A, halfCeil (∑ i ∈ I, (G.baseRow i).coeff e)
    simpa only [halfCeil_double] using halfCeil_mono' (hSum.trans hRound)

theorem lp_lower_bound (G : Instance) (x : Point G) (hx : G.Optimal x)
    (hG : ∃ B, G.Augments B) :
    (∃ A, G.Augments A ∧ A.card = G.opt) ∧ G.cost x ≤ (G.opt : ℚ) := by
  have hopt : G.opt ∈ {t : ℕ | ∃ A : Purchase G, G.Augments A ∧ A.card = t} :=
    Nat.sInf_mem (let ⟨A, hA⟩ := hG; ⟨A.card, A, hA, rfl⟩)
  obtain ⟨A, hA, hcard⟩ := hopt
  refine ⟨⟨A, hA, hcard⟩, ?_⟩
  let y : Fin G.m → ℝ := fun e => (G.incidence A e : ℝ)
  have hy : G.HalfPolytope y := by
    intro r hr
    have h := integral_validity G A hA r hr
    simpa [Row.Holds, y] using (Rat.cast_le (K := ℝ)).mpr (show (r.rhs : ℚ) ≤ ∑ e, (r.coeff e : ℚ) * G.incidence A e from h)
  have h := hx.2 y hy
  have hsum : (∑ e, y e) = (A.card : ℝ) := by
    simp [y, Instance.incidence, apply_ite]
  rw [hsum, hcard] at h
  exact_mod_cast h

private theorem half_base_over {K : Type*} [Field K] [LinearOrder K]
    (G : Instance) (x : Fin G.m → K) (hx : G.HalfPolytope x) :
    ∀ i, G.validIndex i → (G.baseRow i).Holds x :=
  fun i hi => hx (G.baseRow i) (Or.inl ⟨i,hi,rfl⟩)

private theorem half_base (G : Instance) (x : Point G) (hx : G.HalfFeasible x) :
    G.BaseFeasible x :=
  fun i hi => hx (G.baseRow i) (Or.inl ⟨i, hi, rfl⟩)

private theorem cutUpper_valid (G : Instance) (D : Finset (Shore G))
    (hD : G.admissibleFamily D) (B : Purchase G) :
    ∀ i ∈ D.image RowIndex.cut ∪ B.image RowIndex.upper, G.validIndex i := by
  intro i hi
  rcases mem_union.mp hi with hi | hi
  · obtain ⟨U, hU, rfl⟩ := mem_image.mp hi
    exact hD U hU
  · obtain ⟨e, _, rfl⟩ := mem_image.mp hi
    trivial

theorem halfFeasible_iff_cutUpper (G : Instance) (x : Point G) (hx : G.BaseFeasible x) :
    G.HalfFeasible x ↔
      ∀ D : Finset (Shore G), G.admissibleFamily D →
        ∀ B : Finset (Fin G.m), G.CutUpperHalfHolds x D B := by
  classical
  constructor
  · intro h D hD B
    exact h _ (Or.inr ⟨_, cutUpper_valid G D hD B, rfl⟩)
  · intro h r hr
    rcases hr with ⟨i, hi, rfl⟩ | ⟨I, hI, rfl⟩
    · exact hx i hi
    let D : Finset (Shore G) := univ.filter (fun U => RowIndex.cut U ∈ I)
    let B : Purchase G := univ.filter (fun e => RowIndex.upper e ∈ I)
    let J : Finset (RowIndex G) := D.image RowIndex.cut ∪ B.image RowIndex.upper
    have hD : G.admissibleFamily D :=
      fun U hU => hI _ (mem_filter.mp hU).2
    have hJ : ∀ i, i ∈ J ↔ i ∈ I ∧ (∀ e, i ≠ RowIndex.lower e) := by
      intro i
      cases i <;> simp [J, D, B]
    have hsub : J ⊆ I := fun i hi => ((hJ i).mp hi).1
    have hlower : ∀ i ∈ I, i ∉ J → ∃ e, i = RowIndex.lower e := by
      intro i hi hni
      simpa [hJ, hi] using hni
    have hrhs : (G.halfRow J).rhs = (G.halfRow I).rhs := by
      change halfCeil (∑ i ∈ J, (G.baseRow i).rhs) =
        halfCeil (∑ i ∈ I, (G.baseRow i).rhs)
      congr 1
      apply sum_subset hsub
      intro i hi hni
      obtain ⟨e, rfl⟩ := hlower i hi hni
      rfl
    have hcoef : ∀ e, (G.halfRow J).coeff e ≤ (G.halfRow I).coeff e := by
      intro e
      apply halfCeil_mono'
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro i hi hni
      obtain ⟨j, rfl⟩ := hlower i hi hni
      simp only [Instance.baseRow]
      split <;> omega
    have hrow : (G.halfRow J).Holds x := h D hD B
    unfold Row.Holds at hrow ⊢
    rw [hrhs] at hrow
    refine hrow.trans (sum_le_sum fun e _ => ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcoef e) (base_boxes G x hx e).1

section
set_option allowUnsafeReducibility true in
attribute [local reducible] threeLeafStar

private def starFree (U : Finset (Fin 4)) : Finset (Fin 3) :=
  univ.filter (fun i : Fin 3 => decide ((0 : Fin 4) ∈ U) ≠ decide (i.succ ∈ U))

private def starLinks (U : Finset (Fin 4)) : Finset (Fin 3) :=
  univ.filter (fun i : Fin 3 => decide (i.succ ∈ U) ≠ decide ((i + 1).succ ∈ U))

private theorem starFree_eq (U : Shore threeLeafStar) : threeLeafStar.cutFree U = starFree U := by
  classical
  ext i
  rw [Instance.cutFree, starFree, mem_filter, mem_filter]
  change (i ∈ (univ : Finset (Fin 3)) ∧ crossesShore U (0, i.succ)) ↔ _
  by_cases h₀ : (0 : Fin 4) ∈ U <;> by_cases hi : (i : Fin 3).succ ∈ U <;>
    simp [crossesShore, h₀, hi]

private theorem starLinks_eq (U : Shore threeLeafStar) : threeLeafStar.cutLinks U = starLinks U := by
  classical
  ext i
  rw [Instance.cutLinks, starLinks, mem_filter, mem_filter]
  change (i ∈ (univ : Finset (Fin 3)) ∧ crossesShore U (i.succ, (i + 1 : Fin 3).succ)) ↔ _
  by_cases h₀ : (i : Fin 3).succ ∈ U <;> by_cases hi : (i + 1 : Fin 3).succ ∈ U <;>
    simp [crossesShore, h₀, hi]

private theorem star_cut_counts :
    ∀ U : Finset (Fin 4), U.Nonempty → U ≠ univ →
      4 ≤ 2 * (starFree U).card + (starLinks U).card := by
  decide +kernel

theorem three_leaf_star :
    let G := threeLeafStar
    let x : Point G := fun _ => 1 / 2
    let r := G.halfRow (Finset.univ.image fun i : Fin 3 => RowIndex.cut {i.succ})
    G.BaseFeasible x ∧ (∀ e, r.coeff e = 1) ∧ r.rhs = 2 ∧ ¬ G.HalfFeasible x := by
  dsimp only
  let rowIndex : Fin 3 → RowIndex threeLeafStar := fun i => .cut {i.succ}
  have hvalid : ∀ i, threeLeafStar.validIndex (rowIndex i) := by
    intro i
    refine ⟨singleton_nonempty _, ?_⟩
    intro heq
    have h₀ : (0 : Fin 4) ∈ ({i.succ} : Finset (Fin 4)) := heq ▸ mem_univ _
    exact (Fin.succ_ne_zero i) ((mem_singleton.mp h₀).symm)
  have hinj : Function.Injective rowIndex := by
    intro a b h
    have hs : ({a.succ} : Finset (Fin 4)) = {b.succ} := RowIndex.cut.inj h
    exact Fin.succ_injective _ (singleton_injective hs)
  have hcoeff (e : Fin threeLeafStar.m) :
      (threeLeafStar.halfRow (univ.image rowIndex)).coeff e = 1 := by
    change halfCeil (∑ i ∈ univ.image rowIndex, (threeLeafStar.baseRow i).coeff e) = 1
    rw [sum_image (fun _ _ _ _ h => hinj h)]
    simp only [rowIndex, Instance.baseRow, starLinks_eq]
    change halfCeil (∑ i : Fin 3, (if (e : Fin 3) ∈ starLinks {i.succ} then 1 else 0 : ℤ)) = 1
    have h : ∀ e : Fin 3, (∑ i : Fin 3, (if e ∈ starLinks {i.succ} then 1 else 0 : ℤ)) = 2 := by
      decide +kernel
    rw [h]
    rfl
  have hrhs : (threeLeafStar.halfRow (univ.image rowIndex)).rhs = 2 := by
    change halfCeil (∑ i ∈ univ.image rowIndex, (threeLeafStar.baseRow i).rhs) = 2
    rw [sum_image (fun _ _ _ _ h => hinj h)]
    simp only [rowIndex, Instance.baseRow, starFree_eq]
    change halfCeil (∑ i : Fin 3, (2 - ((starFree {i.succ}).card : ℤ))) = 2
    have h : (∑ i : Fin 3, (2 - ((starFree {i.succ}).card : ℤ))) = 3 := by
      decide +kernel
    rw [h]
    rfl
  refine ⟨?_, hcoeff, hrhs, ?_⟩
  · intro i hi
    cases i with
    | lower e => simp [Row.Holds, Instance.baseRow]
    | upper e => simp [Row.Holds, Instance.baseRow]; grind
    | cut U =>
      have h := star_cut_counts U hi.1 hi.2
      simp only [Row.Holds, Instance.baseRow, starFree_eq, starLinks_eq, Int.cast_sub,
        Int.cast_ofNat, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul,
        one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
      rw [univ_inter]
      have h' : (4 : ℚ) ≤ 2 * ((starFree U).card : ℚ) + (starLinks U).card := by
        exact_mod_cast h
      grind
  · intro h
    have hh := h (threeLeafStar.halfRow (univ.image rowIndex))
      (Or.inr ⟨univ.image rowIndex, fun i hi => by
        obtain ⟨j, _, rfl⟩ := mem_image.mp hi
        exact hvalid j, rfl⟩)
    simp only [Row.Holds, hcoeff, hrhs, Int.cast_ofNat, Int.cast_one, one_mul, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    change (2 : ℚ) ≤ 3 * (1 / 2) at hh
    grind

end

theorem gadget_realizes_box_rows (G : Instance) (U : Shore G) (B : Finset (Fin G.m)) :
    ∃ Y : Finset G.GadgetVertex, G.originalShore Y = U ∧ G.firstPathCut Y = B := by
  classical
  let Y : Finset G.GadgetVertex :=
    univ.filter (Sum.elim (fun v => v ∈ U) (fun e => ((G.link e).1 ∈ U) ≠ (e ∈ B)))
  refine ⟨Y, ?_, ?_⟩
  · ext v
    simp [Instance.originalShore, Y]
  · ext e
    by_cases h₁ : (G.link e).1 ∈ U <;> by_cases h₂ : e ∈ B <;>
      simp [Instance.firstPathCut, Y, h₁, h₂]

private theorem sum_mod_two {α : Type} (s : Finset α) (f g : α → ℕ)
    (h : ∀ a ∈ s, f a % 2 = g a % 2) :
    (∑ a ∈ s, f a) % 2 = (∑ a ∈ s, g a) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, Nat.add_mod (f a), Nat.add_mod (g a),
      h a (mem_insert_self a s), ih (fun b hb => h b (mem_insert_of_mem hb))]

private theorem card_mod_sum {α : Type} [Fintype α] [DecidableEq α] (Y : Finset α) (d : α → ℕ) :
    ((univ.filter (fun v => d v % 2 = 1)) ∩ Y).card % 2 =
      (∑ v ∈ Y, d v) % 2 := by
  have heq : (univ.filter (fun v => d v % 2 = 1)) ∩ Y =
      Y.filter (fun v => d v % 2 = 1) := by
    ext v
    simp [and_comm]
  have hs : (∑ v ∈ Y, (if d v % 2 = 1 then 1 else 0 : ℕ)) =
      (Y.filter (fun v => d v % 2 = 1)).card := by
    simp
  rw [heq, ← hs]
  apply sum_mod_two
  intro v _
  split <;> omega

private def firstGadgetEnds (G : Instance) (e : Edge G) :
    G.GadgetVertex × G.GadgetVertex :=
  match e with
  | .inl i => (.inl (G.free i).1, .inl (G.free i).2)
  | .inr i => (.inl (G.link i).1, .inr i)

private theorem firstGadget_degree (G : Instance) (v : G.GadgetVertex) :
    G.terminalDegree v = ∑ e : Edge G,
      ((if (firstGadgetEnds G e).1 = v then 1 else 0 : ℕ) +
       (if (firstGadgetEnds G e).2 = v then 1 else 0 : ℕ)) := by
  rw [Fintype.sum_sum_type]
  cases v with
  | inl v =>
    simp [Instance.terminalDegree, firstGadgetEnds, sum_add_distrib, sum_boole]
  | inr i =>
    simp [Instance.terminalDegree, firstGadgetEnds]

private theorem firstGadget_degreeSum (G : Instance) (Y : Finset G.GadgetVertex) :
    (∑ v ∈ Y, G.terminalDegree v) = ∑ e : Edge G,
      ((if (firstGadgetEnds G e).1 ∈ Y then 1 else 0 : ℕ) +
       (if (firstGadgetEnds G e).2 ∈ Y then 1 else 0 : ℕ)) := by
  simp only [firstGadget_degree]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp [sum_add_distrib, eq_comm]

private theorem firstGadget_parity (G : Instance) (Y : Finset G.GadgetVertex) :
    (G.parityTerminals ∩ Y).card % 2 =
      ((G.cutFree (G.originalShore Y)).card + (G.firstPathCut Y).card) % 2 := by
  classical
  rw [Instance.parityTerminals, card_mod_sum, firstGadget_degreeSum]
  let crosses : Edge G → Prop := fun e =>
    decide ((firstGadgetEnds G e).1 ∈ Y) ≠ decide ((firstGadgetEnds G e).2 ∈ Y)
  have hmod := sum_mod_two univ
    (fun e : Edge G => (if (firstGadgetEnds G e).1 ∈ Y then 1 else 0) +
      (if (firstGadgetEnds G e).2 ∈ Y then 1 else 0))
    (fun e => if crosses e then 1 else 0) (by
      intro e _
      by_cases h₁ : (firstGadgetEnds G e).1 ∈ Y <;>
        by_cases h₂ : (firstGadgetEnds G e).2 ∈ Y <;> simp [crosses, h₁, h₂])
  rw [hmod, Fintype.sum_sum_type, sum_boole, sum_boole]
  congr 2
  · apply congrArg Finset.card
    ext i
    rw [Instance.cutFree, mem_filter, mem_filter]
    by_cases h₁ : Sum.inl (G.free i).1 ∈ Y <;> by_cases h₂ : Sum.inl (G.free i).2 ∈ Y <;>
      simp [crosses, firstGadgetEnds, Instance.crosses, crossesShore, Instance.originalShore, h₁, h₂]

theorem gadget_capacity_and_parity (G : Instance) (x : Point G) (Y : Finset G.GadgetVertex) :
    let U := G.originalShore Y
    let B := G.firstPathCut Y
    let C := G.cutLinks U
    G.secondPathCut Y = ((C \ B) ∪ (B \ C)) ∧
    G.pathCutCapacity x Y = (∑ e ∈ B, (1 - x e)) + G.mass x ((C \ B) ∪ (B \ C)) ∧
    G.parityTerminals.card % 2 = 0 ∧
    (G.parityTerminals ∩ Y).card % 2 = ((G.cutFree U).card + B.card) % 2 := by
  classical
  dsimp only
  have hcut : G.secondPathCut Y =
      (G.cutLinks (G.originalShore Y) \ G.firstPathCut Y) ∪
      (G.firstPathCut Y \ G.cutLinks (G.originalShore Y)) := by
    ext e
    simp only [mem_union, mem_sdiff]
    unfold Instance.cutLinks
    rw [mem_filter]
    by_cases h₁ : Sum.inl (G.link e).1 ∈ Y <;>
      by_cases h₂ : Sum.inl (G.link e).2 ∈ Y <;>
      by_cases he : Sum.inr e ∈ Y <;>
      simp [Instance.secondPathCut, Instance.firstPathCut, Instance.originalShore,
        Instance.crosses, crossesShore, h₁, h₂, he]
  refine ⟨hcut, by rw [Instance.pathCutCapacity, hcut], ?_, firstGadget_parity G Y⟩
  have hfull : G.originalShore univ = univ := by
    ext v
    simp [Instance.originalShore]
  have hf : G.cutFree univ = ∅ := by
    ext i
    rw [Instance.cutFree, mem_filter]
    simp [Instance.crosses, crossesShore]
  have hb : G.firstPathCut univ = ∅ := by
    ext e
    simp [Instance.firstPathCut]
  simpa [hfull, hf, hb] using firstGadget_parity G univ

private theorem sum_indicator_nat {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ a ∈ s, (if p a then 1 else 0 : ℕ)) = (s.filter p).card := by
  simp

noncomputable section
open Classical

private def crossingCount (G : Instance) (D : Finset (Shore G))
    (ends : Fin G.n × Fin G.n) : ℕ :=
  (D.filter fun W => G.crosses W ends).card

private theorem crossingCount_parity (G : Instance) (D : Finset (Shore G))
    (ends : Fin G.n × Fin G.n) :
    crossingCount G D ends % 2 = if G.crosses (G.parityShore D) ends then 1 else 0 := by
  classical
  unfold crossingCount
  rw [← sum_indicator_nat]
  let f := fun W : Shore G => if ends.1 ∈ W then (1 : ℕ) else 0
  let g := fun W : Shore G => if ends.2 ∈ W then (1 : ℕ) else 0
  have hm := sum_mod_two D (fun W => if G.crosses W ends then 1 else 0)
    (fun W => f W + g W) (by
      intro W _
      by_cases h₁ : ends.1 ∈ W <;> by_cases h₂ : ends.2 ∈ W <;>
        simp [Instance.crosses, crossesShore, f, g, h₁, h₂])
  rw [hm, sum_add_distrib]
  dsimp [f, g]
  rw [sum_indicator_nat, sum_indicator_nat]
  let a := (D.filter fun W => ends.1 ∈ W).card
  let b := (D.filter fun W => ends.2 ∈ W).card
  change (a + b) % 2 = _
  simp only [Instance.crosses, crossesShore, Instance.parityShore, mem_filter, mem_univ, true_and]
  change (a + b) % 2 = if a % 2 = 1 ∧ b % 2 ≠ 1 ∨ b % 2 = 1 ∧ a % 2 ≠ 1 then 1 else 0
  split <;> omega

private theorem cutFree_sum_parity (G : Instance) (D : Finset (Shore G)) :
    (∑ W ∈ D, (G.cutFree W).card) % 2 = (G.cutFree (G.parityShore D)).card % 2 := by
  classical
  have hc (W : Shore G) :
      (G.cutFree W).card = ∑ i : Fin G.f, (if G.crosses W (G.free i) then 1 else 0 : ℕ) := by
    unfold Instance.cutFree
    rw [sum_indicator_nat]
  simp only [hc]
  rw [sum_comm]
  apply sum_mod_two
  intro i _
  rw [sum_indicator_nat]
  have h := crossingCount_parity G D (G.free i)
  change (D.filter fun W => G.crosses W (G.free i)).card % 2 = _ at h
  simpa only [show ∀ p : Prop, ∀ [Decidable p], (if p then 1 else 0 : ℕ) % 2 =
    (if p then 1 else 0 : ℕ) from fun p _ => by split <;> decide] using h

private theorem cutUpper_sum {M : Type} [AddCommMonoid M] (G : Instance)
    (D : Finset (Shore G)) (B : Purchase G) (f : RowIndex G → M) :
    (∑ i ∈ D.image RowIndex.cut ∪ B.image RowIndex.upper, f i) =
      (∑ U ∈ D, f (.cut U)) + ∑ e ∈ B, f (.upper e) := by
  have hd : Disjoint (D.image RowIndex.cut) (B.image RowIndex.upper) := by
    rw [disjoint_left]
    intro i hD hB
    obtain ⟨U, _, rfl⟩ := mem_image.mp hD
    obtain ⟨e, _, he⟩ := mem_image.mp hB
    cases he
  rw [sum_union hd, sum_image, sum_image]
  · intro a _ b _ h
    exact RowIndex.upper.inj h
  · intro a _ b _ h
    exact RowIndex.cut.inj h

private theorem twice_halfCeil (a : ℤ) : 2 * halfCeil a = a + a % 2 := by
  unfold halfCeil
  omega

private theorem base_cut_slack (G : Instance) (x : Point G) (U : Shore G) (hU : G.Proper U) :
    (∑ e, ((G.baseRow (.cut U)).coeff e : ℚ) * x e) -
      ((G.baseRow (.cut U)).rhs : ℚ) = G.cutSlack x U := by
  classical
  simp only [Instance.cutSlack, ite_eq_left hU, Instance.baseRow, Int.cast_sub,
    Int.cast_ofNat, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero,
    ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, Instance.mass]
  ring

theorem halfRow_violation_iff (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (D : Finset (Shore G)) (hD : G.admissibleFamily D) (B : Finset (Fin G.m)) :
    let U := G.parityShore D
    let C := G.cutLinks U
    ¬ G.CutUpperHalfHolds x D B ↔
      ((G.cutFree U).card + B.card) % 2 = 1 ∧
        G.familySlack x D + (∑ e ∈ B, (1 - x e)) + G.mass x ((C \ B) ∪ (B \ C)) < 1 := by
  classical
  dsimp only
  let U := G.parityShore D
  let C := G.cutLinks U
  let S := (C \ B) ∪ (B \ C)
  let I := D.image RowIndex.cut ∪ B.image RowIndex.upper
  let a := fun e => ∑ i ∈ I, (G.baseRow i).coeff e
  let b := ∑ i ∈ I, (G.baseRow i).rhs
  have hsum : (∑ e, (a e : ℚ) * x e) - (b : ℚ) =
      G.familySlack x D + ∑ e ∈ B, (1 - x e) := by
    have heq : (∑ e, (a e : ℚ) * x e) - (b : ℚ) =
        ∑ i ∈ I, ((∑ e, ((G.baseRow i).coeff e : ℚ) * x e) - ((G.baseRow i).rhs : ℚ)) := by
      unfold a b
      push_cast
      simp only [sum_mul, sum_sub_distrib]
      rw [sum_comm]
    rw [heq, cutUpper_sum G D B, Instance.familySlack]
    congr 1
    · exact sum_congr rfl fun W hW => base_cut_slack G x W (hD W hW)
    · apply sum_congr rfl
      intro e _
      simp [Instance.baseRow]
      ring
  have ha (e : Fin G.m) :
      a e = (crossingCount G D (G.link e) : ℤ) - (if e ∈ B then 1 else 0) := by
    unfold a I
    rw [cutUpper_sum]
    simp only [Instance.baseRow]
    have hcut : (∑ W ∈ D, (if e ∈ G.cutLinks W then 1 else 0 : ℤ)) =
        (crossingCount G D (G.link e) : ℤ) := by
      rw [sum_boole, crossingCount]
      have hset : D.filter (fun W => e ∈ G.cutLinks W) =
          D.filter (fun W => G.crosses W (G.link e)) := by
        ext W
        rw [mem_filter, mem_filter, Instance.cutLinks, mem_filter]
        simp
      rw [hset]
    rw [hcut]
    by_cases h : e ∈ B <;> simp [h, sub_eq_add_neg]
  have hb : b = 2 * (D.card : ℤ) -
      ((∑ W ∈ D, (G.cutFree W).card : ℕ) : ℤ) - (B.card : ℤ) := by
    unfold b I
    rw [cutUpper_sum]
    simp [Instance.baseRow, sum_add_distrib, mul_comm, sub_eq_add_neg]
  have hodd : b % 2 = ↑(((G.cutFree U).card + B.card) % 2) := by
    have hp := cutFree_sum_parity G D
    change (∑ W ∈ D, (G.cutFree W).card) % 2 = (G.cutFree U).card % 2 at hp
    rw [hb]
    omega
  have hodd_coeff (e : Fin G.m) : a e % 2 = if e ∈ S then 1 else 0 := by
    have hp := crossingCount_parity G D (G.link e)
    have hc : e ∈ C ↔ G.crosses U (G.link e) := by
      unfold C Instance.cutLinks
      rw [mem_filter]
      simp
    rw [← hc] at hp
    rw [ha]
    by_cases h₁ : e ∈ C <;> by_cases h₂ : e ∈ B <;>
      simp [S, h₁, h₂] at hp ⊢ <;> omega
  have hround :
      2 * (∑ e, (halfCeil (a e) : ℚ) * x e) =
      (∑ e, (a e : ℚ) * x e) + G.mass x S := by
    have hmass : G.mass x S = ∑ e, if e ∈ S then x e else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rfl
    rw [mul_sum, hmass, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have h := twice_halfCeil (a e)
    rw [hodd_coeff] at h
    have h' : 2 * (halfCeil (a e) : ℚ) = (a e : ℚ) + if e ∈ S then 1 else 0 := by
      by_cases he : e ∈ S
      · simp only [ite_eq_left he] at h ⊢
        exact_mod_cast h
      · simp only [ite_eq_right he] at h ⊢
        exact_mod_cast h
    rw [← mul_assoc, h', add_mul]
    split <;> simp_all
  have hrhs : 2 * (halfCeil b : ℚ) =
      (b : ℚ) + ((((G.cutFree U).card + B.card) % 2 : ℕ) : ℚ) := by
    have h := (twice_halfCeil b).trans (congrArg (b + ·) hodd)
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℚ)) h
  have hnonneg :
      0 ≤ G.familySlack x D + (∑ e ∈ B, (1 - x e)) + G.mass x S := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact sum_nonneg fun W hW => by
        have h := base_cut G x hx W (hD W hW)
        simp only [Instance.cutSlack, ite_eq_left (hD W hW)]
        grind
    · exact sum_nonneg fun e _ => sub_nonneg.mpr (base_boxes G x hx e).2
    · exact sum_nonneg fun e _ => (base_boxes G x hx e).1
  change ¬ (halfCeil b : ℚ) ≤ ∑ e, (halfCeil (a e) : ℚ) * x e ↔
    ((G.cutFree U).card + B.card) % 2 = 1 ∧
      G.familySlack x D + (∑ e ∈ B, (1 - x e)) + G.mass x S < 1
  rw [not_le, ← mul_lt_mul_iff_right₀ (show (0 : ℚ) < 2 by grind)]
  have hrow : 2 * (∑ e, (halfCeil (a e) : ℚ) * x e) - 2 * (halfCeil b : ℚ) =
      G.familySlack x D + (∑ e ∈ B, (1 - x e)) + G.mass x S -
        ((((G.cutFree U).card + B.card) % 2 : ℕ) : ℚ) := by
    rw [hround, hrhs]
    linarith
  have hpar : ((G.cutFree U).card + B.card) % 2 = 0 ∨
      ((G.cutFree U).card + B.card) % 2 = 1 := by omega
  rcases hpar with h | h <;> rw [h] at hrow ⊢ <;> push_cast at hrow <;> grind

private theorem parityShore_empty (G : Instance) : G.parityShore ∅ = ∅ := by
  ext v
  simp [Instance.parityShore]

private theorem parityShore_singleton (G : Instance) (U : Shore G) :
    G.parityShore {U} = U := by
  ext v
  simp only [Instance.parityShore, mem_filter, mem_univ, true_and]
  rw [filter_singleton]
  by_cases h : v ∈ U <;> simp [h]

private theorem leastSlack_attained (G : Instance) (x : Point G) (U : Shore G) :
    (∃ D : Finset (Shore G), G.admissibleFamily D ∧ G.sameCutParity D U ∧
      G.familySlack x D = G.leastSlack x U) ∧
    (∀ D : Finset (Shore G), G.admissibleFamily D → G.sameCutParity D U →
      G.leastSlack x U ≤ G.familySlack x D) := by
  classical
  let families := (univ : Finset (Finset (Shore G))).filter
    (fun D => G.admissibleFamily D ∧ G.sameCutParity D U)
  let costs := families.image (G.familySlack x)
  have hfamily : families.Nonempty := by
    by_cases hU : G.Proper U
    · refine ⟨{U}, ?_⟩
      simp only [families, mem_filter, mem_univ, true_and]
      exact ⟨fun W hW => (mem_singleton.mp hW).symm ▸ hU,
        Or.inl (parityShore_singleton G U)⟩
    · refine ⟨∅, ?_⟩
      simp only [families, mem_filter, mem_univ, true_and]
      refine ⟨fun W hW => (notMem_empty W hW).elim, ?_⟩
      rw [Instance.Proper, not_and_or, not_not, not_nonempty_iff_eq_empty] at hU
      rw [Instance.sameCutParity, parityShore_empty]
      rcases hU with rfl | rfl <;> simp
  have hc : costs.Nonempty := hfamily.image _
  have hmin : G.leastSlack x U = costs.min' hc := by
    unfold Instance.leastSlack
    exact dite_eq_left hc
  constructor
  · obtain ⟨D, hD, heq⟩ := mem_image.mp (min'_mem costs hc)
    have ⟨hadm, hpar⟩ := (mem_filter.mp hD).2
    exact ⟨D, hadm, hpar, heq.trans hmin.symm⟩
  · intro D hD hpar
    rw [hmin]
    exact min'_le costs _ (mem_image.mpr ⟨D, mem_filter.mpr ⟨mem_univ _, hD, hpar⟩, rfl⟩)

private theorem crosses_compl (G : Instance) (U : Shore G) (ends : Fin G.n × Fin G.n) :
    G.crosses (univ \ U) ends ↔ G.crosses U ends := by
  by_cases h₁ : ends.1 ∈ U <;> by_cases h₂ : ends.2 ∈ U <;>
    simp [Instance.crosses, crossesShore, h₁, h₂]

private theorem cutFree_compl (G : Instance) (U : Shore G) :
    G.cutFree (univ \ U) = G.cutFree U := by
  classical
  ext e
  rw [Instance.cutFree, Instance.cutFree, mem_filter, mem_filter, crosses_compl]

private theorem cutLinks_compl (G : Instance) (U : Shore G) :
    G.cutLinks (univ \ U) = G.cutLinks U := by
  classical
  ext e
  rw [Instance.cutLinks, Instance.cutLinks, mem_filter, mem_filter, crosses_compl]

theorem recover_violated_halfRow (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (Y : Finset G.GadgetVertex) (hodd : (G.parityTerminals ∩ Y).card % 2 = 1)
    (hcost : G.gadgetObjective x Y < 1) :
    ∃ D : Finset (Shore G), G.admissibleFamily D ∧ G.sameCutParity D (G.originalShore Y) ∧
      G.familySlack x D = G.leastSlack x (G.originalShore Y) ∧
      ¬ G.CutUpperHalfHolds x D (G.firstPathCut Y) := by
  let U := G.originalShore Y
  let B := G.firstPathCut Y
  obtain ⟨D, hD, hpar, hc⟩ := (leastSlack_attained G x U).1
  obtain ⟨_, hcap, _, hparity⟩ := gadget_capacity_and_parity G x Y
  have hfree : G.cutFree (G.parityShore D) = G.cutFree U := by
    rcases hpar with he | he
    · rw [he]
    · rw [he, cutFree_compl]
  have hlinks : G.cutLinks (G.parityShore D) = G.cutLinks U := by
    rcases hpar with he | he
    · rw [he]
    · rw [he, cutLinks_compl]
  refine ⟨D, hD, hpar, hc, (halfRow_violation_iff G x hx D hD B).2 ?_⟩
  rw [hfree, hlinks, hc, ← hparity]
  constructor
  · exact hodd
  · unfold Instance.gadgetObjective at hcost
    rw [hcap] at hcost
    simpa only [add_assoc] using hcost

theorem halfFeasible_iff_oddTerminalCuts (G : Instance) (x : Point G) (hx : G.BaseFeasible x) :
    G.HalfFeasible x ↔ ∀ Y : Finset G.GadgetVertex,
      (G.parityTerminals ∩ Y).card % 2 = 1 → 1 ≤ G.gadgetObjective x Y := by
  rw [halfFeasible_iff_cutUpper G x hx]
  constructor
  · intro h Y hodd
    by_contra! hcost
    obtain ⟨D, hD, _, _, hv⟩ := recover_violated_halfRow G x hx Y hodd hcost
    exact hv (h D hD _)
  · intro h D hD B
    by_contra hn
    have ⟨hodd, hcost⟩ := (halfRow_violation_iff G x hx D hD B).1 hn
    let U := G.parityShore D
    obtain ⟨Y, hY, hB⟩ := gadget_realizes_box_rows G U B
    obtain ⟨_, hcap, _, hparity⟩ := gadget_capacity_and_parity G x Y
    rw [hY, hB] at hparity hcap
    have hl := (leastSlack_attained G x U).2 D hD (Or.inl rfl)
    have hg := h Y (hparity.trans hodd)
    rw [Instance.gadgetObjective, hY, hcap] at hg
    linarith


private theorem freeConnected_refl (G : Instance) {F : Finset (Fin G.f)} (v : Fin G.n) :
    G.freeConnected F v v :=
  fun _ h nh => (nh h).elim

private theorem freeConnected_symm (G : Instance) {F : Finset (Fin G.f)} {a b : Fin G.n}
    (h : G.freeConnected F a b) : G.freeConnected F b a := by
  intro U hb ha
  have hh := h (univ \ U) (by simp [ha]) (by simp [hb])
  rwa [cutFree_compl] at hh

private theorem freeConnected_trans (G : Instance) {F : Finset (Fin G.f)} {a b c : Fin G.n}
    (hab : G.freeConnected F a b) (hbc : G.freeConnected F b c) :
    G.freeConnected F a c := by
  intro U ha hc
  by_cases hb : b ∈ U
  · exact hbc U hb hc
  · exact hab U ha hb

private def freeComponent (G : Instance) (v : Fin G.n) : Shore G :=
  univ.filter (G.freeConnected univ v)

private theorem freeComponent_mem (G : Instance) (v : Fin G.n) :
    freeComponent G v ∈ G.components := by
  unfold Instance.components
  exact mem_image.mpr ⟨v, mem_univ _, rfl⟩

private theorem freeComponent_self (G : Instance) (v : Fin G.n) :
    v ∈ freeComponent G v :=
  mem_filter.mpr ⟨mem_univ _, freeConnected_refl G v⟩

private theorem freeComponent_eq_iff (G : Instance) (a b : Fin G.n) :
    freeComponent G a = freeComponent G b ↔ G.freeConnected univ a b := by
  constructor
  · intro h
    have hb := freeComponent_self G b
    rw [← h] at hb
    exact (mem_filter.mp hb).2
  · intro h
    ext v
    simp only [freeComponent, mem_filter, mem_univ, true_and]
    exact ⟨freeConnected_trans G (freeConnected_symm G h), freeConnected_trans G h⟩

private theorem component_mem_iff (G : Instance) (C : Shore G) (hC : C ∈ G.components)
    (v : Fin G.n) : v ∈ C ↔ C = freeComponent G v := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp hC
  simp only [freeComponent, mem_filter, mem_univ, true_and]
  exact (freeComponent_eq_iff G a v).symm

private theorem freeComponent_cut_empty (G : Instance) (C : Shore G) (hC : C ∈ G.components) :
    G.cutFree C = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  intro i hi
  have hconn : G.freeConnected univ (G.free i).1 (G.free i).2 := by
    intro U h₁ h₂
    exact ⟨i, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl ⟨h₁, h₂⟩⟩, mem_univ _⟩⟩
  have heq := (freeComponent_eq_iff G _ _).mpr hconn
  have hcross := (mem_filter.mp hi).2
  rw [Instance.crosses, crossesShore, component_mem_iff G C hC, component_mem_iff G C hC, heq]
    at hcross
  exact hcross.elim (fun h => h.2 h.1) (fun h => h.2 h.1)

private theorem component_proper (G : Instance) (hk : 2 ≤ G.components.card)
    (C : Shore G) (hC : C ∈ G.components) : G.Proper C := by
  obtain ⟨v, _, hm⟩ := mem_image.mp hC
  change freeComponent G v = C at hm
  refine ⟨⟨v, hm ▸ freeComponent_self G v⟩, ?_⟩
  intro hfull
  have hs : G.components ⊆ {C} := by
    intro D hD
    obtain ⟨w, _, rfl⟩ := mem_image.mp hD
    have hw : w ∈ C := hfull ▸ mem_univ _
    exact mem_singleton.mpr ((component_mem_iff G C hC w).mp hw).symm
  have hh := card_le_card hs
  rw [card_singleton] at hh
  omega

theorem leaf_exterior_mass (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (hk : 2 ≤ G.components.card) :
    (∀ C ∈ G.components, 2 ≤ G.mass x (G.cutLinks C)) ∧
    (∑ C ∈ G.components, G.mass x (G.cutLinks C)) = 2 * G.mass x G.external ∧
    0 ≤ G.leafExteriorExcess x := by
  classical
  have hmass (C : Shore G) (hC : C ∈ G.components) : 2 ≤ G.mass x (G.cutLinks C) := by
    simpa [freeComponent_cut_empty G C hC] using base_cut G x hx C (component_proper G hk C hC)
  have hhits (e : Fin G.m) :
      (G.components.filter (fun C => e ∈ G.cutLinks C)).card =
        if e ∈ G.external then 2 else 0 := by
    let C₁ := freeComponent G (G.link e).1
    let C₂ := freeComponent G (G.link e).2
    have hExt : e ∈ G.external ↔ C₁ ≠ C₂ := by
      rw [Instance.external, mem_filter]
      simp [C₁, C₂, freeComponent_eq_iff]
    have hCross (C : Shore G) (hC : C ∈ G.components) :
        e ∈ G.cutLinks C ↔ (C = C₁ ∧ C ≠ C₂) ∨ (C = C₂ ∧ C ≠ C₁) := by
      rw [Instance.cutLinks, mem_filter]
      simp only [mem_univ, true_and, Instance.crosses, crossesShore,
        component_mem_iff G C hC, C₁, C₂]
    rw [if_congr hExt rfl rfl]
    by_cases h : C₁ = C₂
    · rw [show G.components.filter (fun C => e ∈ G.cutLinks C) = ∅ by
        ext C
        by_cases hc : C ∈ G.components
        · simp [hc, hCross C hc, h]
        · simp [hc]]
      simp [h]
    · rw [show G.components.filter (fun C => e ∈ G.cutLinks C) = {C₁, C₂} by
        ext C
        by_cases hc : C ∈ G.components
        · rw [mem_filter, hCross C hc]
          by_cases h₁ : C = C₁ <;> by_cases h₂ : C = C₂ <;> simp_all
        · have hn₁ : C ≠ C₁ := fun h => hc (h ▸ freeComponent_mem G _)
          have hn₂ : C ≠ C₂ := fun h => hc (h ▸ freeComponent_mem G _)
          simp [hc, hn₁, hn₂]]
      simp [h]
  have htotal : (∑ C ∈ G.components, G.mass x (G.cutLinks C)) = 2 * G.mass x G.external := by
    have hfilter (C : Shore G) :
        G.mass x (G.cutLinks C) = ∑ e, if e ∈ G.cutLinks C then x e else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rfl
    simp only [hfilter]
    rw [sum_comm]
    unfold Instance.mass
    have rhs : 2 * (∑ e ∈ G.external, x e) =
        ∑ e, if e ∈ G.external then 2 * x e else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]
    rw [rhs]
    apply sum_congr rfl
    intro e _
    rw [← sum_filter, sum_const, nsmul_eq_mul, hhits]
    split <;> simp
  refine ⟨hmass, htotal, ?_⟩
  have hsum : (∑ C ∈ G.components, (2 : ℚ)) ≤
      ∑ C ∈ G.components, G.mass x (G.cutLinks C) :=
    sum_le_sum hmass
  rw [htotal, sum_const, nsmul_eq_mul] at hsum
  unfold Instance.leafExteriorExcess
  linarith

private theorem leaf_mem_iff (G : Instance) (C : Shore G) (v : Fin G.n) :
    v ∈ G.leaves C ↔ v ∈ C ∧ v ∈ G.allFreeLeaves := by
  simp [Instance.leaves, Instance.allFreeLeaves]

theorem internalNonleafMassPartition (G : Instance) (x : Point G) :
    G.leafInternalNonleafMass x = G.noLeafMass x + G.anchoredOneMass x + G.anchorlessOneMass x := by
  classical
  unfold Instance.leafInternalNonleafMass Instance.noLeafMass Instance.anchoredOneMass
    Instance.anchorlessOneMass
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro C _
  simp only [Instance.treeInternalNonleafMass, Instance.noLeafLinks, Instance.oneLeafMass,
    Instance.mass, sum_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have h₁C := (mem_filter.mp he).2.1
  have h₂C := (mem_filter.mp he).2.2
  let a := (G.link e).1
  let b := (G.link e).2
  let L := G.allFreeLeaves
  let K := G.anchorlessLeaves x C
  have hab : a ≠ b := G.link_loopless e
  have hfilter (a' b' : Fin G.n) (ha' : a' ∈ L) (hb' : b' ∉ L) :
      ({a', b'} : Shore G) ∩ L = {a'} := by
    ext v
    by_cases hva : v = a' <;> by_cases hvb : v = b' <;> simp_all
  change (if ¬ ({a, b} : Shore G) ⊆ L then x e else 0) =
    (if Disjoint ({a, b} : Shore G) L then x e else 0) +
    (if (({a, b} : Shore G) ∩ L).card = 1 ∧ ({a, b} : Shore G) ∩ L ⊆ G.leaves C \ K then x e else 0) +
    (if (({a, b} : Shore G) ∩ L).card = 1 ∧ ({a, b} : Shore G) ∩ L ⊆ K then x e else 0)
  by_cases ha : a ∈ L <;> by_cases hb : b ∈ L
  · have hsub : ({a, b} : Shore G) ⊆ L := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ha
      · exact (mem_singleton.mp hv).symm ▸ hb
    simp [hsub, card_pair hab, disjoint_iff_inter_eq_empty]
  · have hleaf : a ∈ G.leaves C := (leaf_mem_iff G C a).mpr ⟨h₁C, ha⟩
    rw [hfilter a b ha hb]
    have hn : ¬ ({a, b} : Shore G) ⊆ L := fun h => hb (h (by simp))
    by_cases hK : a ∈ K <;> simp [hn, hleaf, hK, disjoint_iff_inter_eq_empty, hfilter a b ha hb]
  · have hleaf : b ∈ G.leaves C := (leaf_mem_iff G C b).mpr ⟨h₂C, hb⟩
    have hi : ({a, b} : Shore G) ∩ L = {b} := by
      rw [pair_comm]
      exact hfilter b a hb ha
    rw [hi]
    have hn : ¬ ({a, b} : Shore G) ⊆ L := fun h => ha (h (by simp))
    by_cases hK : b ∈ K <;> simp [hn, hleaf, hK, disjoint_iff_inter_eq_empty, hi]
  · have hi : ({a, b} : Shore G) ∩ L = ∅ := by
      ext v
      by_cases hva : v = a <;> by_cases hvb : v = b <;> simp_all
    have hn : ¬ ({a, b} : Shore G) ⊆ L := fun h => ha (h (by simp))
    simp [hn, hi, disjoint_iff_inter_eq_empty]


private def shorePreimage {G H : Instance} (π : Fin G.n → Fin H.n) (U : Shore H) :
    Shore G :=
  univ.filter fun v => π v ∈ U

private theorem shorePreimage_injective {G H : Instance} {π : Fin G.n → Fin H.n}
    (onto : Function.Surjective π) : Function.Injective (shorePreimage π (G := G) (H := H)) := by
  intro U W h
  ext v
  obtain ⟨a, rfl⟩ := onto v
  have hh : a ∈ shorePreimage π U ↔ a ∈ shorePreimage π W := by rw [h]
  simpa [shorePreimage] using hh

private theorem cross_shorePreimage (G H : Instance) (π : Fin G.n → Fin H.n) (U : Shore H)
    (endsG : Fin G.n × Fin G.n) (endsH : Fin H.n × Fin H.n)
    (h : projectsEnds π endsG endsH) :
    G.crosses (shorePreimage π U) endsG ↔ H.crosses U endsH := by
  rcases h with he | he
  · rw [← he]
    simp [Instance.crosses, crossesShore, shorePreimage]
  · rw [← he]
    simp [Instance.crosses, crossesShore, shorePreimage, or_comm]

private theorem contraction_cut (G H : Instance) (π : Fin G.n → Fin H.n)
    {n m : ℕ} (label : Fin n ↪ Fin m)
    (endsG : Fin m → Fin G.n × Fin G.n) (endsH : Fin n → Fin H.n × Fin H.n)
    (hends : ∀ i, projectsEnds π (endsG (label i)) (endsH i))
    (hall : ∀ e, π (endsG e).1 ≠ π (endsG e).2 → ∃ i, label i = e)
    (U : Shore H) :
    (univ.filter fun e => G.crosses (shorePreimage π U) (endsG e)) =
      (univ.filter fun i => H.crosses U (endsH i)).map label := by
  ext e
  simp only [mem_filter, mem_univ, true_and, mem_map]
  constructor
  · intro hc
    have hne : π (endsG e).1 ≠ π (endsG e).2 := by
      intro he
      simp [Instance.crosses, crossesShore, shorePreimage, he] at hc
    obtain ⟨i, rfl⟩ := hall e hne
    exact ⟨i, (cross_shorePreimage G H π U _ _ (hends i)).mp hc, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact (cross_shorePreimage G H π U _ _ (hends i)).mpr hi

private theorem eval_lifted_row (G H : Instance) (ι : Fin H.m ↪ Fin G.m)
    (x : Point G) (rG : Row G) (rH : Row H) (hrhs : rG.rhs = rH.rhs)
    (hcoeff : ∀ i, rG.coeff (ι i) = rH.coeff i)
    (hzero : ∀ e, (∀ i, ι i ≠ e) → rG.coeff e = 0) :
    rG.Holds x → rH.Holds (fun i => x (ι i)) := by
  intro h
  unfold Row.Holds at h ⊢
  rw [hrhs] at h
  have hs : (∑ e ∈ (univ : Finset (Fin H.m)).map ι, (rG.coeff e : ℚ) * x e) =
      ∑ e, (rG.coeff e : ℚ) * x e := by
    apply sum_subset (subset_univ _)
    intro e _ he
    rw [hzero e (fun i hi => he (mem_map.mpr ⟨i, mem_univ _, hi⟩))]
    simp
  rw [← hs, sum_map] at h
  simpa only [hcoeff] using h

theorem free_contraction_lifts_rows (G H : Instance) (π : Fin G.n → Fin H.n)
    (κ : Fin H.f → Fin G.f) (ι : Fin H.m → Fin G.m) (h : FreeContraction G H π κ ι) :
    (∀ I : Finset (RowIndex H), (∀ i ∈ I, H.validIndex i) →
      let L := I.image (liftContractionIndex π ι)
      (∀ i ∈ L, G.validIndex i) ∧ (G.halfRow L).rhs = (H.halfRow I).rhs ∧
      (∀ i, (G.halfRow L).coeff (ι i) = (H.halfRow I).coeff i) ∧
      ∀ e, (∀ i, ι i ≠ e) → (G.halfRow L).coeff e = 0) ∧
    (∀ x : Point G, G.BaseFeasible x → H.BaseFeasible (fun i => x (ι i))) ∧
    (∀ x : Point G, G.HalfFeasible x → H.HalfFeasible (fun i => x (ι i))) := by
  let k : Fin H.f ↪ Fin G.f := ⟨κ, h.freeInj⟩
  let l : Fin H.m ↪ Fin G.m := ⟨ι, h.linkInj⟩
  let lift := liftContractionIndex π ι
  have kCut (U : Shore H) : G.cutFree (shorePreimage π U) = (H.cutFree U).map k :=
    contraction_cut G H π k G.free H.free h.freeEnds h.allFree U
  have lCut (U : Shore H) : G.cutLinks (shorePreimage π U) = (H.cutLinks U).map l :=
    contraction_cut G H π l G.link H.link h.linkEnds h.allLinks U
  have hlift : Function.Injective lift := by
    intro i j hij
    cases i <;> cases j <;> simp only [lift, liftContractionIndex, RowIndex.cut.injEq,
      RowIndex.lower.injEq, RowIndex.upper.injEq, reduceCtorEq] at hij ⊢
    · exact shorePreimage_injective h.onto hij
    · exact h.linkInj hij
    · exact h.linkInj hij
  have hvalid (i : RowIndex H) (hi : H.validIndex i) : G.validIndex (lift i) := by
    cases i with
    | cut U =>
      change G.Proper (shorePreimage π U)
      obtain ⟨v, hv⟩ := hi.1
      obtain ⟨u, rfl⟩ := h.onto v
      refine ⟨⟨u, by simp [shorePreimage, hv]⟩, ?_⟩
      intro heq
      apply hi.2
      apply shorePreimage_injective (H := H) h.onto
      rw [heq]
      simp [shorePreimage]
    | lower e => trivial
    | upper e => trivial
  have hrhs (i : RowIndex H) : (G.baseRow (lift i)).rhs = (H.baseRow i).rhs := by
    cases i with
    | cut U =>
      change 2 - ((G.cutFree (shorePreimage π U)).card : ℤ) = 2 - ((H.cutFree U).card : ℤ)
      rw [kCut, card_map]
    | lower e => rfl
    | upper e => rfl
  have hcoeff (i : RowIndex H) (e : Fin H.m) :
      (G.baseRow (lift i)).coeff (ι e) = (H.baseRow i).coeff e := by
    cases i with
    | cut U =>
      change (if ι e ∈ G.cutLinks (shorePreimage π U) then 1 else 0 : ℤ) =
        (if e ∈ H.cutLinks U then 1 else 0)
      rw [lCut]
      exact ite_congr (propext (show ι e ∈ (H.cutLinks U).map l ↔ e ∈ H.cutLinks U from mem_map' l))
        (fun _ => rfl) (fun _ => rfl)
    | lower j =>
      have he : ι e = ι j ↔ e = j := h.linkInj.eq_iff
      simp [lift, liftContractionIndex, Instance.baseRow, he]
    | upper j =>
      have he : ι e = ι j ↔ e = j := h.linkInj.eq_iff
      simp [lift, liftContractionIndex, Instance.baseRow, he]
  have hzero (i : RowIndex H) (e : Fin G.m) (he : ∀ j, ι j ≠ e) :
      (G.baseRow (lift i)).coeff e = 0 := by
    cases i with
    | cut U =>
      change (if e ∈ G.cutLinks (shorePreimage π U) then 1 else 0 : ℤ) = 0
      rw [lCut]
      have hn : e ∉ (H.cutLinks U).map l := by
        intro hm
        obtain ⟨j, _, rfl⟩ := mem_map.mp hm
        exact he j rfl
      simp [hn]
    | lower j =>
      simp [lift, liftContractionIndex, Instance.baseRow, Ne.symm (he j)]
    | upper j =>
      simp [lift, liftContractionIndex, Instance.baseRow, Ne.symm (he j)]
  have hhalf (I : Finset (RowIndex H)) (hI : ∀ i ∈ I, H.validIndex i) :
      let L := I.image lift
      (∀ i ∈ L, G.validIndex i) ∧ (G.halfRow L).rhs = (H.halfRow I).rhs ∧
      (∀ i, (G.halfRow L).coeff (ι i) = (H.halfRow I).coeff i) ∧
      ∀ e, (∀ i, ι i ≠ e) → (G.halfRow L).coeff e = 0 := by
    dsimp only
    have hsum (f : RowIndex G → ℤ) :
        (∑ i ∈ I.image lift, f i) = ∑ j ∈ I, f (lift j) :=
      sum_image (fun _ _ _ _ hh => hlift hh)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact hvalid j (hI j hj)
    · change halfCeil (∑ i ∈ I.image lift, (G.baseRow i).rhs) =
        halfCeil (∑ i ∈ I, (H.baseRow i).rhs)
      rw [hsum]
      simp only [hrhs]
    · intro e
      change halfCeil (∑ i ∈ I.image lift, (G.baseRow i).coeff (ι e)) =
        halfCeil (∑ i ∈ I, (H.baseRow i).coeff e)
      rw [hsum]
      simp only [hcoeff]
    · intro e he
      change halfCeil (∑ i ∈ I.image lift, (G.baseRow i).coeff e) = 0
      rw [hsum]
      simp [fun i => hzero i e he, halfCeil]
  refine ⟨hhalf, ?_, ?_⟩
  · intro x hx i hi
    exact eval_lifted_row G H l x _ _ (hrhs i) (hcoeff i) (hzero i) (hx _ (hvalid i hi))
  · intro x hx r hr
    rcases hr with ⟨i, hi, rfl⟩ | ⟨I, hI, rfl⟩
    · exact eval_lifted_row G H l x _ _ (hrhs i) (hcoeff i) (hzero i)
        (hx _ (Or.inl ⟨_, hvalid i hi, rfl⟩))
    · obtain ⟨hL, hR, hC, hZ⟩ := hhalf I hI
      exact eval_lifted_row G H l x _ _ hR hC hZ
        (hx _ (Or.inr ⟨I.image lift, hL, rfl⟩))


private theorem singleton_proper (G : Instance) (v : Fin G.n) : G.Proper {v} := by
  refine ⟨singleton_nonempty v, ?_⟩
  intro h
  have hc := congrArg Finset.card h
  simp only [card_singleton, card_univ, Fintype.card_fin] at hc
  have := G.two_vertices
  omega

private theorem cutLinks_singleton_mem (G : Instance) (v : Fin G.n) (e : Fin G.m) :
    e ∈ G.cutLinks {v} ↔ v ∈ G.linkEnds e := by
  classical
  rw [Instance.cutLinks, mem_filter]
  have hne := G.link_loopless e
  by_cases h₁ : (G.link e).1 = v <;> by_cases h₂ : (G.link e).2 = v <;>
    simp_all [Instance.crosses, crossesShore, Instance.linkEnds, eq_comm]

private theorem matching_sum_univ_indicator {E K : Type*} [Fintype E] [DecidableEq E] [AddCommMonoid K]
    (A : Finset E) (x : E → K) :
    (∑ e ∈ A, x e) = ∑ e, if e ∈ A then x e else 0 := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

private theorem mass_as_sum (G : Instance) (x : Point G) (A : Purchase G) :
    G.mass x A = ∑ e, if e ∈ A then x e else 0 :=
  matching_sum_univ_indicator A x

private theorem singleton_link_filter (G : Instance) (U : Shore G) (e : Fin G.m) :
    U.filter (fun v => e ∈ G.cutLinks {v}) = U ∩ G.linkEnds e := by
  ext v
  simp [cutLinks_singleton_mem]

private theorem sum_singleton_link_mass (G : Instance) (x : Point G) (U : Shore G) :
    (∑ v ∈ U, G.mass x (G.cutLinks {v})) =
      ∑ e, ((U ∩ G.linkEnds e).card : ℚ) * x e := by
  classical
  simp_rw [mass_as_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter, sum_const, nsmul_eq_mul, singleton_link_filter]

theorem leaf_component_mass (G : Instance) (x : Point G) (hx : G.HalfFeasible x)
    (hk : 2 ≤ G.components.card) (C : Shore G) (hC : C ∈ G.components) :
    0 ≤ G.leafSurplus x C ∧
    (Odd (G.leaves C).card →
      ((G.leaves C).card + 3 : ℚ) / 2 ≤ G.mass x (G.internal C) + G.mass x (G.cutLinks C)) := by
  classical
  let L := G.leaves C
  let d := fun e => (L ∩ G.linkEnds e).card
  let p := fun e => if e ∈ G.internal C then (1 : ℕ) else 0
  let q := fun e => if e ∈ G.cutLinks C then (1 : ℕ) else 0
  have hb := half_base G x hx
  have hCproper := component_proper G hk C hC
  have hfreeC := freeComponent_cut_empty G C hC
  have hleave (v : Fin G.n) (hv : v ∈ L) : (G.cutFree {v}).card = 1 :=
    (mem_filter.mp hv).2
  have hleafCut (v : Fin G.n) (hv : v ∈ L) : 1 ≤ G.mass x (G.cutLinks {v}) := by
    have h := base_cut G x hb {v} (singleton_proper G v)
    rw [hleave v hv] at h
    grind
  have hd (e : Fin G.m) : d e ≤ 2 * p e + q e ∧ p e + q e ≤ 1 := by
    let a := (G.link e).1
    let b := (G.link e).2
    have hp : e ∈ G.internal C ↔ a ∈ C ∧ b ∈ C := by
      simp [Instance.internal, a, b]
    have hq : e ∈ G.cutLinks C ↔ (a ∈ C ∧ b ∉ C) ∨ (b ∈ C ∧ a ∉ C) := by
      rw [Instance.cutLinks, mem_filter]
      simp [Instance.crosses, crossesShore, a, b]
    have hsub : L ⊆ C := filter_subset _ _
    have hbound (A : Shore G) (hA : L ∩ G.linkEnds e ⊆ A) : d e ≤ A.card := card_le_card hA
    by_cases ha : a ∈ C <;> by_cases hb' : b ∈ C
    · have hh := hbound (G.linkEnds e) inter_subset_right
      have he : (G.linkEnds e).card = 2 := by
        change ({a, b} : Shore G).card = 2
        exact card_pair (G.link_loopless e)
      simp [p, q, hp, hq, ha, hb', he] at hh ⊢
      exact hh
    · have hh := hbound {a} (by
        intro v hv
        have hv' : v ∈ ({a,b} : Shore G) := (mem_inter.mp hv).2
        rcases mem_insert.mp hv' with rfl | hv'
        · exact mem_singleton_self _
        · obtain rfl := mem_singleton.mp hv'
          exact (hb' (hsub (mem_inter.mp hv).1)).elim)
      simpa [p, q, hp, hq, ha, hb'] using hh
    · have hh := hbound {b} (by
        intro v hv
        have hv' : v ∈ ({a,b} : Shore G) := (mem_inter.mp hv).2
        rcases mem_insert.mp hv' with rfl | hv'
        · exact (ha (hsub (mem_inter.mp hv).1)).elim
        · exact hv')
      simpa [p, q, hp, hq, ha, hb'] using hh
    · have hh := hbound ∅ (by
        intro v hv
        have hv' : v ∈ ({a,b} : Shore G) := (mem_inter.mp hv).2
        rcases mem_insert.mp hv' with rfl | hv'
        · exact (ha (hsub (mem_inter.mp hv).1)).elim
        · obtain rfl := mem_singleton.mp hv'
          exact (hb' (hsub (mem_inter.mp hv).1)).elim)
      simpa [p, q, hp, hq, ha, hb'] using hh
  have hsumLeaves := sum_singleton_link_mass G x L
  have hpSum : (∑ e, (p e : ℚ) * x e) = G.mass x (G.internal C) := by
    simp [p, ite_mul, mass_as_sum]
  have hqSum : (∑ e, (q e : ℚ) * x e) = G.mass x (G.cutLinks C) := by
    simp [q, ite_mul, mass_as_sum]
  constructor
  · have hh : (L.card : ℚ) ≤ ∑ e, (d e : ℚ) * x e := by
      rw [← hsumLeaves, card_eq_sum_ones L]
      exact_mod_cast (sum_le_sum hleafCut : (∑ v ∈ L, (1 : ℚ)) ≤ _)
    have hmax : (∑ e, (d e : ℚ) * x e) ≤ 2 * G.mass x (G.internal C) + G.mass x (G.cutLinks C) := by
      rw [← hpSum, ← hqSum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro e _
      rw [← mul_assoc, ← add_mul]
      apply mul_le_mul_of_nonneg_right _ (base_boxes G x hb e).1
      exact_mod_cast (hd e).1
    change 0 ≤ 2 * G.mass x (G.internal C) + G.mass x (G.cutLinks C) - L.card
    linarith [hh.trans hmax]
  · intro hodd
    let D := insert C (L.image fun v => ({v} : Shore G))
    have hCnew : C ∉ L.image (fun v => ({v} : Shore G)) := by
      intro hc
      obtain ⟨v, hv, he⟩ := mem_image.mp hc
      rw [← he] at hfreeC
      have hc := congrArg Finset.card hfreeC
      rw [hleave v hv, card_empty] at hc
      omega
    have hD : G.admissibleFamily D := by
      intro U hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hCproper
      · obtain ⟨v, _, rfl⟩ := mem_image.mp hu
        exact singleton_proper G v
    have hsumD (f : Shore G → ℤ) : (∑ U ∈ D, f U) = f C + ∑ v ∈ L, f {v} := by
      unfold D
      rw [sum_insert hCnew, sum_image (fun _ _ _ _ h => singleton_injective h)]
    have hsumIndex (f : RowIndex G → ℤ) :
        (∑ i ∈ D.image RowIndex.cut, f i) = f (.cut C) + ∑ v ∈ L, f (.cut {v}) := by
      rw [sum_image (fun _ _ _ _ h => RowIndex.cut.inj h), hsumD]
    have hrow := hx (G.halfRow (D.image RowIndex.cut))
      (Or.inr ⟨D.image RowIndex.cut, fun i hi => by
        obtain ⟨U, hU, rfl⟩ := mem_image.mp hi
        exact hD U hU, rfl⟩)
    have hrhs : (G.halfRow (D.image RowIndex.cut)).rhs = halfCeil ((L.card : ℤ) + 2) := by
      change halfCeil (∑ i ∈ D.image RowIndex.cut, (G.baseRow i).rhs) = _
      rw [hsumIndex]
      have hv (v : Fin G.n) (hv : v ∈ L) : (G.baseRow (.cut {v})).rhs = 1 := by
        simp [Instance.baseRow, hleave v hv]
      rw [sum_congr rfl hv]
      simp [Instance.baseRow, hfreeC, add_comm]
    have hcoef (e : Fin G.m) : (G.halfRow (D.image RowIndex.cut)).coeff e =
        halfCeil ((d e : ℤ) + (q e : ℤ)) := by
      change halfCeil (∑ i ∈ D.image RowIndex.cut, (G.baseRow i).coeff e) = _
      rw [hsumIndex]
      simp only [Instance.baseRow, sum_boole, singleton_link_filter, d, q, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [add_comm]
    have hcoefBound (e : Fin G.m) : halfCeil ((d e : ℤ) + (q e : ℤ)) ≤ (p e : ℤ) + (q e : ℤ) := by
      have he := (hd e).1
      unfold halfCeil
      omega
    have hright : (∑ e, ((G.halfRow (D.image RowIndex.cut)).coeff e : ℚ) * x e) ≤
        G.mass x (G.internal C) + G.mass x (G.cutLinks C) := by
      rw [← hpSum, ← hqSum, ← sum_add_distrib]
      apply sum_le_sum
      intro e _
      rw [hcoef, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcoefBound e) (base_boxes G x hb e).1
    have hleft : (2 : ℚ) * (halfCeil ((L.card : ℤ) + 2) : ℚ) = (L.card : ℚ) + 3 := by
      obtain ⟨j, hj⟩ := hodd
      change L.card = 2 * j + 1 at hj
      have hh : 2 * halfCeil ((L.card : ℤ) + 2) = (L.card : ℤ) + 3 := by
        unfold halfCeil
        omega
      exact_mod_cast hh
    unfold Row.Holds at hrow
    rw [hrhs] at hrow
    linarith [hrow.trans hright]

private theorem free_loopless (G : Instance) (i : Fin G.f) :
    (G.free i).1 ≠ (G.free i).2 := by
  intro he
  obtain ⟨U, hU⟩ := G.forest i
  have hc := (hU i).mpr rfl
  simp [crossesShore, he] at hc

private theorem cutFree_mem_crosses (G : Instance) (U : Shore G) (i : Fin G.f) :
    i ∈ G.cutFree U ↔ G.crosses U (G.free i) := by
  classical
  rw [Instance.cutFree, mem_filter]
  simp

private theorem crosses_iff_mem_disagrees (G : Instance) (U : Shore G)
    (p : Fin G.n × Fin G.n) :
    G.crosses U p ↔ ¬ (p.1 ∈ U ↔ p.2 ∈ U) := by
  by_cases ha : p.1 ∈ U <;> by_cases hb : p.2 ∈ U <;>
    simp [Instance.crosses, crossesShore, ha, hb]

private def separatesEndpoints {V : Type*} (U : Finset V) (p : V × V) : Prop :=
  (p.1 ∈ U ∧ p.2 ∉ U) ∨ (p.2 ∈ U ∧ p.1 ∉ U)

private theorem freeLabel_connects (G : Instance) (F : Finset (Fin G.f)) (i : Fin G.f) (hi : i ∈ F) :
    G.freeConnected F (G.free i).1 (G.free i).2 := by
  intro U ha hb
  exact ⟨i,mem_inter.mpr ⟨(cutFree_mem_crosses G U i).mpr (Or.inl ⟨ha,hb⟩),hi⟩⟩

private theorem inflationary_finset_iteration_fixed {V : Type*} [Fintype V] [DecidableEq V]
    (step : Finset V → Finset V) (hstep : ∀ A, A ⊆ step A)
    (fuel : ℕ) (A : Finset V) (hfuel : Fintype.card V ≤ A.card + fuel) :
    step (step^[fuel] A) = step^[fuel] A := by
  induction fuel generalizing A with
  | zero =>
    change step A = A
    exact (eq_of_subset_of_card_le (hstep A) ((card_le_univ _).trans (by simpa using hfuel))).symm
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    by_cases he : step A = A
    · have hiter (k : ℕ) : step^[k] A = A := by
        induction k with
        | zero => rfl
        | succ k ih => simpa only [Function.iterate_succ_apply, he] using ih
      rw [he, hiter, he]
    · have hstrict := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hstep A, Ne.symm he⟩)
      exact ih _ (by omega)

end

end BoundedWeights.ExactLP
