module

public import Solution.Ascending.WorkingSplits
import Solution.Parameters
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic

/-! Charge temporary splits to the merger account and certify sufficient
current exterior incidence at every eligible leaf. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

namespace Graph
namespace Climb

variable {G : Graph} (a : Climb G)

theorem split_merger {i : ℕ} (ha : a.valid) {A : Edges G} (hA : a.prefixOK i A)
    {j : ℕ} (hj : j ≤ periodB) {flags : Finset (Shore G)}
    (hinv : a.invariant i A j flags) {C : Shore G} :
    ∃ R ⊆ G.internal (G.exposedBridges a.x A (a.reserve i A)) C,
      (R.card : ℝ) ≤ 4 * a.U i C ∧ ∀ v ∈ a.kids i C,
        (G.internal R v).card ≤ (a.leaves i A v).card - 2 ∧ a.onPaths i A v R := by
  let W := a.kids i C
  have hpart (v : Shore G) (hv : v ∈ W) : v ∈ a.parts i := (mem_filter.mp hv).1
  let piece (v : Shore G) : Edges G :=
    if h : v ∈ W then (a.split_working_labels hA (hpart v h)).choose else ∅
  have hp (v : Shore G) (hv : v ∈ W) :
      piece v ⊆ a.workingLabels i A v ∧ (piece v).card ≤ (a.leaves i A v).card - 2 ∧
        a.onPaths i A v (piece v) := by
    simpa only [piece,dite_eq_left hv] using (a.split_working_labels hA (hpart v hv)).choose_spec
  let R := W.biUnion piece
  have hc : R ⊆ G.internal (G.exposedBridges a.x A (a.reserve i A)) C := by
    intro e he
    obtain ⟨v,hv,he⟩ := mem_biUnion.mp he
    have hvc := (mem_filter.mp hv).2
    obtain ⟨he,hL,hR⟩ := mem_filter.mp ((hp v hv).1 he)
    exact mem_filter.mpr ⟨he,hvc hL,hvc hR⟩
  have hprice (v : Shore G) (hv : v ∈ W) : ((piece v).card : ℝ) ≤ 4 * a.account i v := by
    by_cases h : 3 ≤ (a.leaves i A v).card
    · obtain ⟨h₁,h₂⟩ := a.leaves_charge ha hA hj hinv (hpart v hv) h
      have hh : ((piece v).card : ℝ) ≤ (((a.leaves i A v).card - 2 : ℕ) : ℝ) := by
        exact_mod_cast (hp v hv).2.1
      rw [Nat.cast_sub (by omega : 2 ≤ (a.leaves i A v).card),Nat.cast_ofNat] at hh
      linarith only [h₁,h₂,hh]
    · have hzero : (piece v).card = 0 := by
        have hh := (hp v hv).2.1
        omega
      have hbox := ha.1.2.2.2.1.1
      have hn := G.halfSlack_nonneg hbox v (G.components_nonempty _ (hpart v hv))
      have hI : 0 ≤ a.insideMass i v := G.mass_nonneg (fun e => (hbox.1 e).1) _
      rw [hzero,Nat.cast_zero,account]
      linarith only [hn,hI]
  refine ⟨R,hc,?_,fun v hv => ?_⟩
  · have hcount : (R.card : ℝ) ≤ ∑ v ∈ W, ((piece v).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    exact hcount.trans (by rw [U,mul_sum]; exact sum_le_sum hprice)
  · have hver : G.internal R v = piece v := by
      ext e
      constructor
      · intro he
        obtain ⟨he,hend,_⟩ := mem_filter.mp he
        obtain ⟨u,hu,he⟩ := mem_biUnion.mp he
        by_cases hq : u = v
        · exact hq ▸ he
        · exact (disjoint_left.mp (G.components_disjoint _ u (hpart u hu) v (hpart v hv) hq)
            (mem_filter.mp ((hp u hu).1 he)).2.1 hend).elim
      · intro he
        have hend := (mem_filter.mp ((hp v hv).1 he)).2
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,hv,he⟩,hend⟩
    refine ⟨by rw [hver]; exact (hp v hv).2.1,fun B hB => ?_⟩
    have hsub : A \ R ⊆ A \ piece v := by
      intro e he
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,
        fun h => (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨v,hv,h⟩)⟩
    exact (card_le_card (G.cut_mono hsub B)).trans ((hp v hv).2.2 B hB)

theorem eligible_onPaths {i : ℕ} (ha : a.valid) {A : Edges G} (hA : a.prefixOK i A)
    {j : ℕ} (hj : j ≤ periodB) {flags : Finset (Shore G)}
    (hinv : a.invariant i A j flags) {v : Shore G}
    (hv : v ∈ a.parts i) (he : a.eligibleChild i v) : a.onPaths i A v ∅ := by
  obtain ⟨R,_,hcard,h⟩ := a.split_working_labels hA hv
  have hcount := a.eligible_leaf_count ha hA hj hinv hv he
  rw [card_eq_zero.mp (by omega : R.card = 0)] at h
  exact h

theorem leaf_exterior_loss {i : ℕ} {A : Edges G} (ha : a.valid)
    {C v B : Shore G} (hC : C ∈ a.parts (i+1)) (hv : v ∈ a.kids i C) (hB : B ∈ a.leaves i A v) :
    G.mass a.x (G.cut (a.rest i) B) ≤
      G.mass a.x (G.cut (a.external i C) B) + a.insideMass i v +
        G.mass a.x (G.cut (a.rest (i+1)) v) := by
  let X := G.cut (a.external i C) B
  let I := G.internal (a.rest i) v
  let Q := G.cut (a.rest (i+1)) v
  have hx (e : E G) : 0 ≤ a.x e := (ha.1.2.2.2.1.1.1 e).1
  have hBv := (mem_filter.mp (mem_filter.mp hB).1).2
  have hvC := (mem_filter.mp hv).2
  have hsub : G.cut (a.rest i) B ⊆ (X ∪ I) ∪ Q := by
    intro e he
    obtain ⟨heR,hcross⟩ := (mem_cut_iff G _ _ _).mp he
    by_cases h : ((G.ends e).1 ∈ v) ∧ ((G.ends e).2 ∈ v)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨heR,h⟩))
    · have hn : ¬ ((G.ends e).1 ∈ v ↔ (G.ends e).2 ∈ v) := by
        intro hh
        by_cases hL : (G.ends e).1 ∈ B
        · exact h ⟨hBv hL,hh.mp (hBv hL)⟩
        · have hR : (G.ends e).2 ∈ B := by by_contra ht; exact hcross (iff_of_false hL ht)
          exact h ⟨hh.mpr (hBv hR),hBv hR⟩
      by_cases hq : e ∈ a.rest (i+1)
      · exact mem_union_right _ ((mem_cut_iff G _ _ _).mpr ⟨hq,hn⟩)
      · have hb : e ∈ a.now i := by
          rw [a.band_eq_rest_diff]
          exact mem_sdiff.mpr ⟨heR,hq⟩
        have hend := G.componentEnds hC (mem_sdiff.mpr ⟨mem_univ _,hq⟩)
        have hinside : (G.ends e).1 ∈ C ∧ (G.ends e).2 ∈ C := by
          by_cases hL : (G.ends e).1 ∈ B
          · exact ⟨hvC (hBv hL),hend.mp (hvC (hBv hL))⟩
          · have hR : (G.ends e).2 ∈ B := by by_contra ht; exact hcross (iff_of_false hL ht)
            exact ⟨hend.mpr (hvC (hBv hR)),hvC (hBv hR)⟩
        have hE : e ∈ a.external i C := mem_filter.mpr
          ⟨mem_filter.mpr ⟨hb,hinside⟩,v,hv,(mem_cut_iff G _ _ _).mpr ⟨mem_univ _,hn⟩⟩
        exact mem_union_left _ (mem_union_left _ ((mem_cut_iff G _ _ _).mpr ⟨hE,hcross⟩))
  have massUnion (P R : Edges G) : G.mass a.x (P ∪ R) ≤ G.mass a.x P + G.mass a.x R := by
    have h := sum_union_inter (f := a.x) (s₁ := P) (s₂ := R)
    have hn := G.mass_nonneg hx (P ∩ R)
    unfold mass at hn ⊢
    linarith only [h,hn]
  calc
    _ ≤ G.mass a.x ((X ∪ I) ∪ Q) := sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx e)
    _ ≤ G.mass a.x (X ∪ I) + G.mass a.x Q := massUnion _ _
    _ ≤ _ := add_le_add_left (massUnion X I) _

end Climb
end Graph

/-- Temporary branching splits use at most four times the merger account.
An eligible child already consists of a path or a point. -/
theorem leaves_and_splitting (G : Graph) (a : Climb G) (ha : a.valid) (i : ℕ) (_hi : i < a.p.count)
    (A : Edges G) (hA : a.prefixOK i A) (j : ℕ) (hj : j ≤ periodB)
    (flags : Finset (Shore G)) (hinv : a.invariant i A j flags) :
    let b := penaltyBound periodB True
    (∀ v ∈ a.parts i,
      let l := (a.leaves i A v).card
      3 ≤ l → ((l : ℝ)-2)/2 ≤ (1-b)*l-2 ∧ (1-b)*l-2 ≤ 2 * a.account i v) ∧
    ∀ C ∈ a.parts (i+1), 2 ≤ (a.kids i C).card →
      (∃ R ⊆ G.internal (G.exposedBridges a.x A (a.reserve i A)) C,
        (R.card : ℝ) ≤ 4 * a.U i C ∧ ∀ v ∈ a.kids i C,
          (G.internal R v).card ≤ (a.leaves i A v).card - 2 ∧ a.onPaths i A v R) ∧
      ∀ v ∈ a.kids i C, a.eligibleChild i v → a.onPaths i A v ∅ ∧
        ∀ B ∈ a.leaves i A v, 4/5 < 1-b-1/20 ∧
          1-b-1/20 ≤ G.mass a.x (G.cut (a.external i C) B) := by
  refine ⟨fun v hv hl => a.leaves_charge ha hA hj hinv hv hl,fun C hC _ => ?_⟩
  refine ⟨a.split_merger ha hA hj hinv,fun v hv he => ?_⟩
  have hv' : v ∈ a.parts i := (mem_filter.mp hv).1
  refine ⟨a.eligible_onPaths ha hA hj hinv hv' he,fun B hB => ?_⟩
  have ht := a.leaf_unprocessed_bound ha hA hj hinv hv' hB
  have hL := a.leaf_exterior_loss ha hC hv hB
  have hI : 0 ≤ a.insideMass i v := G.mass_nonneg (fun e => (ha.1.2.2.2.1.1.1 e).1) _
  exact ⟨by linarith only [maximal_penalty_small],by linarith only [ht,hL,hI,he.2]⟩

end WeightedECSS
