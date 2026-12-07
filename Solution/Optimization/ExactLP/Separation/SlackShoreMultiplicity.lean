module

public import Solution.Optimization.ExactLP.Slack.Duality
import all Solution.Optimization.ExactLP.Slack.Duality

/-! # Least-slack certificates as bounded sums of shore inequalities -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

/-- The attaining family for a proper shore covers every vertex the same
number of times plus one extra occurrence on the given shore. This identity
holds for arbitrary vertex prices, before imposing the zero-total row. -/
private theorem least_slack_uniform_shore_certificate (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (U : Shore G) (hU : G.Proper U) :
    ∃ (D : Finset (Shore G)) (k : ℕ),
      G.admissibleFamily D ∧ G.familySlack x D = G.leastSlack x U ∧
      k ≤ D.card ∧ D.card ≤ U.card * (univ \ U).card ∧
      ∀ p : Fin G.n → ℚ,
        (∑ W ∈ D, ∑ v ∈ W, p v) = (k : ℚ) * (∑ v, p v) + ∑ v ∈ U, p v := by
  obtain ⟨p, hp, _, hSep, _⟩ := potential_with_nested_tight_separators G x hx U U Subset.rfl
  obtain ⟨M, hM⟩ := least_pair_shore_table_exists U (slackTightShores G x p) hSep
    (slack_tight_shores_closed G x hx p hp)
  let D := (recoverSlackCutFamily U M).toFinset
  have hSpec := recover_slack_cut_family_spec U (slackTightShores G x p) M hM
    (slack_tight_shores_closed G x hx p hp)
  obtain ⟨_, _, _, hSeparates, hEssential, hNoncrossing⟩ := hSpec
  obtain ⟨_, hCard, hAdm, _, hSlack, hUpper⟩ :=
    recovered_slack_family_attains G x hx p hp U M hM
  have hValue : (∑ v ∈ U, p v) = G.leastSlack x U := by
    have hMinMax := (leastSlack_min_max G x hx U).2.2
    obtain ⟨q, hq, he⟩ := hMinMax.1
    exact le_antisymm (hMinMax.2 p hp) (he.symm.trans_le (hUpper q hq))
  obtain ⟨i, hi⟩ := hU.1
  obtain ⟨j, hj⟩ : ∃ j, j ∉ U := by
    by_contra! hall
    exact hU.2 (Subset.antisymm (subset_univ _) (fun v _ => hall v))
  let k := (D.filter (fun W => j ∈ W)).card
  have hCount (v : Fin G.n) : (D.filter (fun W => v ∈ W)).card = k + if v ∈ U then 1 else 0 :=
    separating_uniform_multiplicity U D hSeparates hEssential hNoncrossing i j hi hj v
  have hk : k ≤ D.card := card_le_card (filter_subset _ _)
  exact ⟨D, k, hAdm, hSlack.trans hValue, hk, hCard, sum_shore_prices_of_multiplicity U D k hCount⟩

end BoundedWeights.ExactLP
