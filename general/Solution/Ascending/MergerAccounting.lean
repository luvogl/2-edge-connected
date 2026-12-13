module

public import Solution.Ascending.Hierarchy
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic

/-! The account of a component consists of its cut slack and the suffix
mass internal to the component. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

namespace Graph

variable (G : Graph)

theorem halfSlack_nonneg {x : Point G} (hx : G.boxed x) (C : Shore G) (hne : C.Nonempty) :
    0 ≤ G.halfSlack x C := by
  by_cases h : C = univ
  · simp [halfSlack,h]
  · have hh := hx.2 C ⟨hne,h⟩
    rw [halfSlack, ite_eq_right h]
    linarith

theorem mass_cut_eq_halfSlack (x : Point G) {C : Shore G} (h : C ≠ univ) :
    G.mass x (G.cut univ C) = 2 * G.halfSlack x C + 2 := by
  rw [halfSlack, ite_eq_right h]
  ring

namespace Climb

variable {G : Graph} (a : Climb G)

private theorem crossing_subset (i : ℕ) :
    G.crossingLabels (univ \ a.rest i) ⊆ a.rest i := by
  intro e he
  by_contra hn
  exact (G.mem_crossingLabels _ _).mp he
    (joined_of_mem G (mem_sdiff.mpr ⟨mem_univ _,hn⟩))

theorem sum_accounts_le_excess (i : ℕ) :
    (∑ v ∈ a.parts i, a.account i v) ≤ G.bandExcess a.d a.p a.x i := by
  let A := univ \ a.rest i
  let B := G.components A
  let P := G.crossingLabels A
  let R := a.rest i
  have ht := G.sum_component_cuts A univ B Subset.rfl a.x
  have hB : B.biUnion id = univ := G.components_biUnion A
  rw [hB, inter_univ, show G.internal P univ = P by simp [internal],
    show G.cut univ (univ : Shore G) = ∅ by simp [cut], show G.mass a.x ∅ = 0 by simp [mass],
    add_zero] at ht
  have he : (∑ C ∈ B, G.halfSlack a.x C) ≤ G.mass a.x P - B.card + 1 := by
    have hh (C : Shore G) : G.halfSlack a.x C =
        G.mass a.x (G.cut univ C) / 2 - 1 + (if C = univ then 1 else 0) := by
      by_cases h : C = univ
      · subst C
        simp [halfSlack,cut,mass]
      · simp [halfSlack,h]
    have hsum : (∑ C ∈ B, G.halfSlack a.x C) =
        (∑ C ∈ B, G.mass a.x (G.cut univ C)) / 2 - B.card +
          (if (univ : Shore G) ∈ B then 1 else 0) := by
      simp only [hh,sum_add_distrib,sum_sub_distrib,sum_div,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq']
    rw [hsum,ht]
    split <;> linarith
  have hsplit : G.mass a.x (R \ P) + G.mass a.x P = G.mass a.x R :=
    sum_sdiff (a.crossing_subset i)
  change ((∑ v ∈ B, (G.halfSlack a.x v + G.mass a.x (G.internal R v))) ≤ G.mass a.x R - B.card + 1)
  rw [sum_add_distrib,G.sum_internal_components A R a.x]
  linarith only [he,hsplit]

theorem kid_proper (i : ℕ) (C : Shore G)
    (hcount : 2 ≤ (a.kids i C).card) (v : Shore G) (hv : v ∈ a.kids i C) : G.proper v := by
  let A := univ \ a.rest i
  have hvA : v ∈ G.components A := (mem_filter.mp hv).1
  refine ⟨G.components_nonempty A hvA,?_⟩
  intro hU
  have hsingleton : a.kids i C ⊆ {v} := by
    intro w hw
    apply mem_singleton.mpr
    by_contra hne
    have hwA : w ∈ G.components A := (mem_filter.mp hw).1
    obtain ⟨u,hu⟩ := G.components_nonempty A hwA
    exact (disjoint_left.mp (G.components_disjoint A w hwA v hvA hne)) hu
      (hU.symm ▸ mem_univ u)
  have hc := card_le_card hsingleton
  rw [card_singleton] at hc
  omega

theorem sum_kid_cuts (ha : a.valid) (i : ℕ) (C : Shore G) (hC : C ∈ a.parts (i+1))
    (P : Edges G) :
    (∑ v ∈ a.kids i C, G.mass a.x (G.cut P v)) =
      2 * G.mass a.x (G.internal (G.crossingLabels (univ \ a.rest i) ∩ P) C) +
        G.mass a.x (G.cut P C) := by
  have hsub : a.kids i C ⊆ G.components (univ \ a.rest i) := filter_subset _ _
  rw [G.sum_component_cuts _ P (a.kids i C) hsub a.x, a.kids_biUnion ha i C hC]

private theorem crossing_internal_split (ha : a.valid) (i : ℕ)
    (C : Shore G) (hC : C ∈ a.parts (i+1)) :
    G.internal (G.crossingLabels (univ \ a.rest i)) C ⊆
      a.external i C ∪ G.internal (a.rest (i+1)) C := by
  let A := univ \ a.rest i
  intro e he
  obtain ⟨heX,heL,heR⟩ := mem_filter.mp he
  by_cases hb : e ∈ a.rest (i+1)
  · exact mem_union_right _ (mem_filter.mpr ⟨hb,heL,heR⟩)
  · apply mem_union_left
    have hnow : e ∈ a.now i := by
      rw [a.band_eq_rest_diff]
      exact mem_sdiff.mpr ⟨a.crossing_subset i heX,hb⟩
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨hnow,heL,heR⟩, ?_⟩
    have hcov := a.kids_biUnion ha i C hC
    obtain ⟨v,hv,hev⟩ := mem_biUnion.mp (hcov.symm ▸ heL)
    refine ⟨v,hv,(G.mem_cut_iff univ v e).mpr ⟨mem_univ _,fun h => ?_⟩⟩
    have hvA : v ∈ G.components A := (mem_filter.mp hv).1
    obtain ⟨u,rfl⟩ := (mem_components_iff G A v).mp hvA
    exact (G.mem_crossingLabels A e).mp heX (joined_trans G
      (joined_symm G ((mem_component_iff G A _ _).mp hev))
      ((mem_component_iff G A _ _).mp (h.mp hev)))

theorem mass_crossing_internal_le (ha : a.valid) (i : ℕ) (C : Shore G) (hC : C ∈ a.parts (i+1)) :
    G.mass a.x (G.internal (G.crossingLabels (univ \ a.rest i)) C) ≤
      G.mass a.x (a.external i C) + a.insideMass (i+1) C := by
  have h := a.crossing_internal_split ha i C hC
  have hx : ∀ e, 0 ≤ a.x e := fun e => (ha.1.2.2.2.1.1.1 e).1
  have hm := sum_le_sum_of_subset_of_nonneg h (fun e _ _ => hx e)
  have hd : Disjoint (a.external i C) (G.internal (a.rest (i+1)) C) := by
    apply disjoint_left.mpr
    intro e he h'
    have hnow : e ∈ a.now i := (mem_filter.mp (mem_filter.mp he).1).1
    rw [a.band_eq_rest_diff] at hnow
    exact (mem_sdiff.mp hnow).2 (mem_filter.mp h').1
  exact hm.trans_eq (sum_union hd)

end Climb
end Graph

/-- Component accounting before and after the merger, and the lower bound
on the exterior mass of the current band. -/
theorem merger_accounting (G : Graph) (a : Climb G) (ha : a.valid) (i : ℕ) (_hi : i < a.p.count) :
    (∑ v ∈ a.parts i, a.account i v) ≤ G.bandExcess a.d a.p a.x i ∧
    (∑ C ∈ a.parts (i+1), a.account (i+1) C) ≤ G.bandExcess a.d a.p a.x (i+1) ∧
    ∀ C ∈ a.parts (i+1), 2 ≤ (a.kids i C).card →
      (a.kids i C).card + (∑ v ∈ a.kids i C, G.halfSlack a.x v) -
        G.mass a.x (G.cut univ C)/2 - a.insideMass (i+1) C ≤ G.mass a.x (a.external i C) := by
  refine ⟨a.sum_accounts_le_excess i, a.sum_accounts_le_excess (i+1), ?_⟩
  intro C hC hcount
  have hcur := a.mass_crossing_internal_le ha i C hC
  have hcut := a.sum_kid_cuts ha i C hC univ
  rw [inter_univ] at hcut
  have hslack : (∑ v ∈ a.kids i C, G.mass a.x (G.cut univ v)) =
      2 * (∑ v ∈ a.kids i C, G.halfSlack a.x v) + 2 * ((a.kids i C).card : ℝ) := by
    have hconst : (∑ _ ∈ a.kids i C, (2 : ℝ)) = 2 * ((a.kids i C).card : ℝ) := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [mul_sum, ← hconst, ← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    exact G.mass_cut_eq_halfSlack a.x (a.kid_proper i C hcount v hv).2
  rw [hslack] at hcut
  linarith only [hcur,hcut]

end WeightedECSS
