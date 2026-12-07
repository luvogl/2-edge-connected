module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Rounding.Phi
import Solution.ThinSets.Ratio

/-! Termination, coverage, and price of every relative greedy execution. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

lemma reference_subset {T : Edges G} {r : V G} {U W : Finset (Edges G)}
    (hU : G.reference T r U) (hW : W ⊆ U) (hn : W.Nonempty) : G.reference T r W :=
  ⟨hn, fun P hP => hU.2.1 P (hW hP), fun P hP Q hQ => hU.2.2 P (hW hP) Q (hW hQ)⟩

private lemma reference_card_le_tree {T : Edges G} {r : V G} {U : Finset (Edges G)}
    (hU : G.reference T r U) : U.card ≤ T.card := by
  classical
  have hsub : U.biUnion id ⊆ T := by
    intro f hf
    obtain ⟨P, hP, hfP⟩ := mem_biUnion.mp hf
    obtain ⟨u, v, h⟩ := (hU.2.1 P hP).1.2.1
    rw [h] at hfP
    exact (mem_filter.mp hfP).1
  have hdisj : (U : Set (Edges G)).PairwiseDisjoint id :=
    fun P hP Q hQ hpq => hU.2.2 P hP Q hQ hpq
  have hsum : U.card ≤ ∑ P ∈ U, P.card := by
    simpa using sum_le_sum (s := U) (f := fun _ => (1 : ℕ)) (g := Finset.card)
      (fun P hP => card_pos.mpr (hU.2.1 P hP).1.1)
  exact hsum.trans ((card_biUnion hdisj).ge.trans (card_le_card hsub))

lemma greedy_remaining_lt {T : Edges G} {b : ℕ} {U C : Finset (Edges G)}
    (h : G.eligible T b U C) : U \ G.drop U C ⊂ U := by
  obtain ⟨P, hP⟩ := drop_nonempty_of_eligible G h
  refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun he => ?_⟩
  have hmem : P ∈ U \ G.drop U C := he.symm ▸ drop_subset G U C hP
  exact (mem_sdiff.mp hmem).2 hP

private lemma greedy_exists (K : ℚ) (x : Point G) (T : Edges G) (r : V G)
    (hK : 1 ≤ K) (U : Finset (Edges G)) (hU : U.Nonempty → G.reference T r U) :
    ∃ n out, Greedy G K x T U n out := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hn
    · exact ⟨0, .inr ∅, Greedy.done⟩
    by_cases hrow : G.thinRow K x T U
    · obtain ⟨C, hC, hr, _, _⟩ := h_attained G (hU hn) (thinness_pos hK)
      have hproviders (P : Edges G) : P ∈ C → ∃ e ∈ G.providers T P,
          G.c e = G.shadowPrice T P := fun hP => shadowPrice_attained G (hC.1.1 P hP).2.2
      obtain ⟨P, hP⟩ := drop_nonempty_of_eligible G hC
      have hd := (drop_spec G).mp hP
      obtain ⟨f, hf⟩ := ((hU hn).2.1 P hd.1).1.1
      obtain ⟨S, hS, _⟩ := mem_biUnion.mp (hd.2 hf)
      obtain ⟨fallback, _, _⟩ := hproviders S hS
      let buy (A : Edges G) := if hm : A ∈ C then Classical.choose (hproviders A hm) else fallback
      have hbuy (A : Edges G) (hA : A ∈ C) :
          buy A ∈ G.providers T A ∧ G.c (buy A) = G.shadowPrice T A := by
        have hh := Classical.choose_spec (hproviders A hA)
        simpa only [buy, dite_eq_left hA] using hh
      obtain ⟨n, out, hrun⟩ := ih _ (greedy_remaining_lt G hC)
        (fun hrest => reference_subset G (hU hn) sdiff_subset hrest)
      exact ⟨_, _, Greedy.step buy hrow hC hr hbuy hrun⟩
    · exact ⟨1, .inl U, Greedy.reject hn hrow⟩

lemma price_union_le (A B : Edges G) : G.price (A ∪ B) ≤ G.price A + G.price B := by
  have hs := sum_union_inter (s₁ := A) (s₂ := B) (f := G.c)
  have hn : 0 ≤ ∑ e ∈ A ∩ B, G.c e := sum_nonneg fun e _ => G.nonneg e
  unfold price
  linarith

private lemma image_price_le {T : Edges G} {C : Finset (Edges G)} {buy : Edges G → E G}
    (hbuy : ∀ P ∈ C, buy P ∈ G.providers T P ∧ G.c (buy P) = G.shadowPrice T P) :
    G.price (C.image buy) ≤ G.familyPrice T C := by
  unfold price familyPrice
  exact (sum_image_le_of_nonneg (fun e _ => G.nonneg e)).trans_eq
    (sum_congr rfl fun P hP => (hbuy P hP).2)

private lemma greedy_step_cost {K : ℚ} {T : Edges G} {U C : Finset (Edges G)} {a : ℝ}
    (ha : 0 ≤ a) (hC : G.eligible T (thinness K) U C)
    (hr : G.ratio T U C = G.h T (thinness K) U) (h₁ : G.h T (thinness K) U ≤ 1)
    (h₂ : (G.h T (thinness K) U : ℝ) * G.familyPrice T U ≤ a) :
    (G.familyPrice T C : ℝ) ≤ phi a (G.familyPrice T U) -
      phi a (G.familyPrice T (U \ G.drop U C)) := by
  have hsub := drop_subset G U C
  have hv' : (0 : ℝ) ≤ G.familyPrice T (U \ G.drop U C) := by
    exact_mod_cast familyPrice_nonneg G T (U \ G.drop U C)
  have hv : (G.familyPrice T (U \ G.drop U C) : ℝ) ≤ G.familyPrice T U := by
    exact_mod_cast familyPrice_mono G (T := T) (sdiff_subset : U \ G.drop U C ⊆ U)
  have hr₁ : (G.h T (thinness K) U : ℝ) ≤ 1 := by exact_mod_cast h₁
  have hstep := phi_step a _ _ _ ha hv' hv hr₁ h₂
  have hsplit : G.familyPrice T (U \ G.drop U C) + G.familyPrice T (G.drop U C) =
      G.familyPrice T U := sum_sdiff hsub
  have hdrop : (G.familyPrice T U : ℝ) - G.familyPrice T (U \ G.drop U C) =
      G.familyPrice T (G.drop U C) := by
    exact_mod_cast (eq_sub_of_add_eq' hsplit).symm
  have hCprice : G.h T (thinness K) U * G.familyPrice T (G.drop U C) = G.familyPrice T C :=
    (eq_div_iff hC.2.ne').mp hr.symm
  rw [hdrop, ← Rat.cast_mul, hCprice] at hstep
  exact hstep

private lemma greedy_run_spec {K : ℚ} {x : Point G} {T : Edges G} {r : V G} {a : ℝ}
    (hK : 1 ≤ K) (ha : 0 ≤ a)
    (hrow_bound : ∀ U, G.thinRow K x T U → (G.h T (thinness K) U : ℝ) * G.familyPrice T U ≤ a)
    {U : Finset (Edges G)} {n : ℕ} {out : Sum (Finset (Edges G)) (Edges G)}
    (hrun : Greedy G K x T U n out) (hU : U.Nonempty → G.reference T r U) :
    n ≤ U.card ∧ match out with
    | .inl W => G.reference T r W ∧ ¬ G.thinRow K x T W
    | .inr H => H ⊆ G.links \ T ∧
        (∀ P ∈ U, ∀ f ∈ P, ∃ e ∈ H, f ∈ G.route T e) ∧
        (G.price H : ℝ) ≤ phi a (G.familyPrice T U) := by
  classical
  induction hrun with
  | done =>
    simp [price, familyPrice, phi, ha]
  | reject hn hbad =>
    exact ⟨card_pos.mpr hn, hU hn, hbad⟩
  | @step U C n out buy hrow hC hr hbuy hrun ih =>
    have hlt := greedy_remaining_lt G hC
    have hn : U.Nonempty := (drop_nonempty_of_eligible G hC).mono (drop_subset G U C)
    obtain ⟨hcount, hrest⟩ := ih (fun hn' => reference_subset G (hU hn) sdiff_subset hn')
    refine ⟨Nat.succ_le_of_lt (hcount.trans_lt (card_lt_card hlt)), ?_⟩
    cases out with
    | inl W => exact hrest
    | inr H =>
      obtain ⟨hH, hcover, hcost⟩ := hrest
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases mem_union.mp he with he | he
        · exact hH he
        · obtain ⟨P, hP, rfl⟩ := mem_image.mp he
          exact (provider_spec G (hbuy P hP).1).1
      · intro P hP f hf
        by_cases hd : P ∈ G.drop U C
        · obtain ⟨S, hS, hfS⟩ := mem_biUnion.mp (((drop_spec G).mp hd).2 hf)
          exact ⟨buy S, mem_union_right _ (mem_image_of_mem _ hS),
            (provider_spec G (hbuy S hS).1).2 hfS⟩
        · obtain ⟨e, he, hf'⟩ := hcover P (mem_sdiff.mpr ⟨hP, hd⟩) f hf
          exact ⟨e, mem_union_left _ he, hf'⟩
      · obtain ⟨_, _, _, _, h₁⟩ := h_attained G (hU hn) (thinness_pos hK)
        have hstep := greedy_step_cost G ha hC hr h₁ (hrow_bound U hrow)
        have himage : (G.price (C.image buy) : ℝ) ≤ G.familyPrice T C := by
          exact_mod_cast image_price_le G hbuy
        have hsum : (G.price (H ∪ C.image buy) : ℝ) ≤ (G.price H : ℝ) + G.price (C.image buy) := by
          exact_mod_cast price_union_le G H (C.image buy)
        linarith only [hcost, hstep, himage, hsum]

/-- lem:greedy. All tie choices are covered. Both exhaustion and a violated
row are terminal outcomes of the execution relation. -/
theorem relative_greedy (G : Graph) (K : ℚ) (x : Point G) (hx : G.context K x)
    (r : V G) (D : Pair G) (Q : Edges G) (U : Finset (Edges G))
    (_hD : G.packedPair r D) (hQ : G.connects D Q) (hU : G.initial D Q r U) :
    let T := G.free ∪ Q
    (∃ n out, Greedy G K x T U n out) ∧ ∀ n out, Greedy G K x T U n out →
      n ≤ G.n-1 ∧ match out with
      | .inl W => G.reference T r W ∧ ¬ G.thinRow K x T W
      | .inr H => G.purchase (Q ∪ H) ∧ (G.price H : ℝ) ≤
          phi ((G.z x - G.spend x Q)/(1-eta K)) (G.familyPrice T U) := by
  classical
  let T := G.free ∪ Q
  let a : ℝ := (G.z x - G.spend x Q)/(1-eta K)
  have hQL : Q ⊆ G.links := fun e he => lo_subset_links G (hQ.1 he)
  have hsplit : G.spend x (G.links \ Q) + G.spend x Q = G.z x := sum_sdiff hQL
  have hT : G.links \ T = G.links \ Q := by
    ext e
    simp only [T, mem_sdiff, mem_union, not_or]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (mem_sdiff.mp h.1).2, h.2⟩⟩
  have hva : 0 ≤ G.spend x (G.links \ Q) :=
    sum_nonneg fun e he => mul_nonneg (by exact_mod_cast G.nonneg e)
      (cut_box G hx.2.2.2.2 (mem_sdiff.mp he).1).1
  have heta : 0 < 1 - (eta K : ℝ) := sub_pos.mpr (by exact_mod_cast eta_lt_one hx.1)
  have ha : 0 ≤ a := div_nonneg (by linarith) heta.le
  have hrow (W : Finset (Edges G)) (hr : G.thinRow K x T W) :
      (G.h T (thinness K) W : ℝ) * G.familyPrice T W ≤ a := by
    have hcast : (1 - (eta K : ℝ)) * G.familyPrice T W * G.h T (thinness K) W ≤
        G.spend x (G.links \ T) := by
      exact_mod_cast hr
    rw [hT] at hcast
    apply (le_div_iff₀ heta).mpr
    linarith only [hcast, hsplit]
  refine ⟨greedy_exists G K x T r hx.1 U (fun _ => hU.1), ?_⟩
  intro n out hrun
  obtain ⟨hn, hs⟩ := greedy_run_spec G (r := r) hx.1 ha hrow hrun (fun _ => hU.1)
  have htree : G.tree T := hQ.2.2
  refine ⟨hn.trans ((reference_card_le_tree G hU.1).trans_eq (tree_card G htree (by have := hx.2.1; omega))), ?_⟩
  cases out with
  | inl W => exact hs
  | inr H =>
    obtain ⟨hHL, hc, hcost⟩ := hs
    refine ⟨⟨union_subset hQL (fun _ he => (mem_sdiff.mp (hHL he)).1), ?_⟩, hcost⟩
    rw [← union_assoc]
    apply feasible_of_route_cover G htree
    intro f hf
    obtain ⟨P, hP, hfP⟩ := mem_biUnion.mp (hU.2.1 hf)
    obtain ⟨e, he, hf'⟩ := hc P hP f hfP
    exact ⟨e, he, (mem_sdiff.mp (hHL he)).2, hf'⟩

end BoundedWeights
