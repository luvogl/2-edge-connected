module

public import Solution.Optimization.ExactLP.Separation.SlackShoreMultiplicity
public import Solution.Optimization.ExactLP.Separation.SlackShoreRows
import all Solution.Optimization.ExactLP.Separation.SlackShoreMultiplicity
import all Solution.Optimization.ExactLP.Separation.SlackShoreRows
import all Solution.Optimization.ExactLP.Slack.FlowLP

/-! # Bounded optimal dual multipliers for least slack -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def slackShoreRowBound (G : Instance) : ℕ :=
  G.n + 2 * Fintype.card (SlackNetworkArc G)

private def slackDualMultiplierBound (G : Instance) : ℕ :=
  G.n ^ 2 * (slackShoreRowBound G + 1) + 1

private theorem slack_shore_rows_length (G : Instance) (U : Shore G) (pair : SlackFlowPair G) :
    (slackShoreRows G U pair).length ≤ slackShoreRowBound G := by
  have hn : (univ \ U).card ≤ G.n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have h (p : SlackNetworkArc G → Prop) [DecidablePred p] :
      (univ.filter p).card ≤ Fintype.card (SlackNetworkArc G) := card_le_univ _
  simp only [slackShoreRows, List.length_append, List.length_map, length_toList, slackShoreRowBound]
  have hi := h fun a => slackNetworkTail G pair.val.2 a ∉ U ∧ slackNetworkHead G pair.val.1 a ∈ U
  have ho := h fun a => slackNetworkHead G pair.val.1 a ∉ U ∧ slackNetworkTail G pair.val.2 a ∈ U
  omega

private theorem slack_shore_pair_exists (G : Instance) (U : Shore G) (hU : G.Proper U) :
    ∃ pair : SlackFlowPair G, pair.val.1 ∈ U ∧ pair.val.2 ∉ U := by
  obtain ⟨z, hz⟩ := hU.1
  obtain ⟨s, hs⟩ : ∃ s, s ∉ U := by
    by_contra! hall
    exact hU.2 (Subset.antisymm (subset_univ _) (fun v _ => hall v))
  refine ⟨⟨(z, s), ?_⟩, hz, hs⟩
  intro h
  change s = z at h
  exact hs (h.symm ▸ hz)

private theorem slack_balance_row_gap (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ)
    (b : Bool) :
    slackRowGap G x X (.inr (.inl b)) =
      if b then -(∑ v : Fin G.n, (X (.inl (v, false)) - X (.inl (v, true))))
      else ∑ v : Fin G.n, (X (.inl (v, false)) - X (.inl (v, true))) := by
  cases b <;> simp [slackRowGap, slackLPRow, slackLPSigned, slackLPPotential, slackLPPrice,
    LinearMap.sum_apply]

private theorem sum_mapped_flatMap {α β : Type*} (s : List α) (l : α → List β) (g : β → ℚ) :
    ((s.flatMap l).map g).sum = (s.map fun a => ((l a).map g).sum).sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Each least-slack optimum comes from a polynomial number of copies of
the flow LP inequalities. The extra copies of the balance row cancel
the uniform overlap in the attaining shore family. -/
private theorem least_slack_row_combination (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (U : Shore G) :
    ∃ rows : List (SlackFlowRow G), rows.length ≤ slackDualMultiplierBound G ∧
      ∀ X : SlackFlowColumn G → ℚ, (rows.map (slackRowGap G x X)).sum =
        G.leastSlack x U - ∑ v ∈ U, (X (.inl (v, false)) - X (.inl (v, true))) := by
  classical
  by_cases hU : G.Proper U
  · obtain ⟨D, k, hAdm, hValue, hk, hCard, hSum⟩ := least_slack_uniform_shore_certificate G x hx U hU
    let rows (W : Shore G) : List (SlackFlowRow G) :=
      if h : G.Proper W then slackShoreRows G W (slack_shore_pair_exists G W h).choose else []
    have hLen (W : Shore G) : (rows W).length ≤ slackShoreRowBound G := by
      by_cases h : G.Proper W
      · simpa only [rows, dite_eq_left h] using
          slack_shore_rows_length G W (slack_shore_pair_exists G W h).choose
      · simp [rows, h]
    refine ⟨D.toList.flatMap rows ++ List.replicate k (.inr (.inl false)), ?_, ?_⟩
    · rw [List.length_append, List.length_flatMap, List.length_replicate, sum_map_toList]
      have hn (W : Shore G) : W.card ≤ G.n := (card_le_univ W).trans_eq (Fintype.card_fin _)
      have hD : D.card ≤ G.n ^ 2 := hCard.trans (by
        simpa only [pow_two] using (Nat.mul_le_mul (hn U) (hn (univ \ U))))
      calc
        (∑ W ∈ D, (rows W).length) + k ≤ (∑ _ ∈ D, slackShoreRowBound G) + D.card :=
          Nat.add_le_add (sum_le_sum fun W _ => hLen W) hk
        _ = D.card * (slackShoreRowBound G + 1) := by simp [Nat.mul_add]
        _ ≤ slackDualMultiplierBound G :=
          (Nat.mul_le_mul_right _ hD).trans (Nat.le_succ _)
    · intro X
      let p (v : Fin G.n) : ℚ := X (.inl (v, false)) - X (.inl (v, true))
      have hRows (W : Shore G) (hW : W ∈ D) :
          ((rows W).map (slackRowGap G x X)).sum = G.cutSlack x W - ∑ v ∈ W, p v := by
        let pair := (slack_shore_pair_exists G W (hAdm W hW)).choose
        have hp := (slack_shore_pair_exists G W (hAdm W hW)).choose_spec
        simpa only [rows, dite_eq_left (hAdm W hW)] using
          slack_shore_rows_sum G x W pair hp.1 hp.2 X
      rw [List.map_append, List.sum_append, sum_mapped_flatMap, sum_map_toList, List.map_replicate,
        List.sum_replicate, nsmul_eq_mul, slack_balance_row_gap]
      rw [sum_congr rfl hRows, sum_sub_distrib, hSum p]
      change G.familySlack x D - ((k : ℚ) * (∑ v, p v) + ∑ v ∈ U, p v) +
        (k : ℚ) * (∑ v, p v) = _
      rw [hValue]
      change _ = G.leastSlack x U - ∑ v ∈ U, p v
      ring
  · have hCases : U = ∅ ∨ U = univ := by
      simpa only [Instance.Proper, not_and_or, not_not, not_nonempty_iff_eq_empty] using hU
    rcases hCases with rfl | rfl
    · obtain ⟨p, _, hp⟩ := (leastSlack_min_max G x hx (∅ : Shore G)).2.2.1
      have hZero : G.leastSlack x ∅ = 0 := by simpa using hp.symm
      exact ⟨[], Nat.zero_le _, fun _ => by simp [hZero]⟩
    · obtain ⟨p, hp, he⟩ := (leastSlack_min_max G x hx (univ : Shore G)).2.2.1
      have hZero : G.leastSlack x univ = 0 := he.symm.trans hp.1
      refine ⟨[.inr (.inl true)], Nat.succ_le_succ (Nat.zero_le _), fun X => ?_⟩
      simp [slack_balance_row_gap, hZero]

private theorem row_sum_by_count {R : Type*} [Fintype R] [DecidableEq R] [BEq R] [LawfulBEq R]
    (rows : List R) (f : R → ℚ) :
    (∑ r, (rows.count r : ℚ) * f r) = (rows.map f).sum := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    have h (a : R) :
        (((r :: rows).count a : ℕ) : ℚ) * f a =
          (rows.count a : ℚ) * f a + if a = r then f a else 0 := by
      by_cases ha : a = r
      · subst a
        simp [add_mul]
      · simp [ha, List.count_cons_of_ne (Ne.symm ha)]
    simp only [h, sum_add_distrib, ih, sum_ite_eq', mem_univ, ite_true, List.map_cons, List.sum_cons]
    exact add_comm _ _

private theorem boxed_slack_dual_multipliers (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (U : Shore G) :
    ∃ μ : BoxedSlackRow G → ℚ,
      (∀ r, 0 ≤ μ r ∧ μ r ≤ (slackDualMultiplierBound G : ℚ)) ∧
      (∀ a, slackLPObjectiveVector G U a + ∑ r, μ r * boxedSlackLPMatrix G x r a = 0) ∧
      -(∑ r, μ r * boxedSlackLPRhs G x r) = G.leastSlack x U := by
  classical
  obtain ⟨rows, hLen, hRows⟩ := least_slack_row_combination G x hx U
  let count (r : SlackFlowRow G) : ℚ := rows.count r
  let μ : BoxedSlackRow G → ℚ := Sum.elim count (fun _ => 0)
  have hGap (X : SlackFlowColumn G → ℚ) :
      (∑ r, count r * slackRowGap G x X r) =
        G.leastSlack x U - slackLPObjective G U X := by
    calc
      _ = (rows.map (slackRowGap G x X)).sum := row_sum_by_count rows (slackRowGap G x X)
      _ = _ := by
        rw [hRows, linear_form_dot_product (slackLPObjective G U), ← slack_lp_dot_objective_eq G U X]
        rfl
  have hRhs : -(∑ r, count r * (slackLPRow G x r).2) = G.leastSlack x U := by
    have h := hGap 0
    simpa only [slackRowGap, map_zero, zero_sub, mul_neg, sum_neg_distrib, sub_zero] using h
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro r
    rcases r with r | r
    · change 0 ≤ (rows.count r : ℚ) ∧ (rows.count r : ℚ) ≤ (slackDualMultiplierBound G : ℚ)
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast (List.count_le_length.trans hLen : rows.count r ≤ _)⟩
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · intro a
    have h := hGap (Pi.single a 1)
    simp only [slackRowGap, mul_sub, sum_sub_distrib] at h
    rw [Fintype.sum_sum_type]
    simp only [μ, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, add_zero, boxedSlackLPMatrix,
      slackLPMatrix, slackLPObjectiveVector]
    linarith only [h, hRhs]
  · rw [Fintype.sum_sum_type]
    simpa only [μ, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, add_zero, boxedSlackLPRhs] using hRhs

end BoundedWeights.ExactLP
