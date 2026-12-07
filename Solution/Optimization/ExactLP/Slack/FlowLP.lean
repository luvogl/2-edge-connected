module

public import Solution.Optimization.ExactLP.Flow.Residual
public import Solution.Optimization.ExactLP.Slack.Duality
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Flow.Residual
import all Solution.Optimization.ExactLP.Slack.Duality

/-! # The explicit flow LP for least slack and its size bounds -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private abbrev SlackNetworkArc (G : Instance) := Arc G ⊕ (Fin G.n × Bool)

private def slackNetworkTail (G : Instance) (outside : Fin G.n) : SlackNetworkArc G → Fin G.n :=
  Sum.elim (fun a => (G.arcEnds a).1) (fun a => if a.2 then outside else a.1)

private def slackNetworkHead (G : Instance) (inside : Fin G.n) : SlackNetworkArc G → Fin G.n :=
  Sum.elim (fun a => (G.arcEnds a).2) (fun a => if a.2 then a.1 else inside)

private def splitSlackNetworkCapacity (G : Instance) (x : Point G) (pPlus pMinus : Fin G.n → ℚ)
    (outside : Fin G.n) : SlackNetworkArc G → ℚ :=
  Sum.elim (rootedArcPoint G x outside) (fun a => if a.2 then pMinus a.1 else pPlus a.1)

private theorem split_slack_network_cut_value (G : Instance) (x : Point G)
    (pPlus pMinus : Fin G.n → ℚ)
    (inside outside : Fin G.n) (U : Shore G) (hi : inside ∈ U) (ho : outside ∉ U) :
    directedCutValue (slackNetworkTail G outside) (slackNetworkHead G inside)
      (splitSlackNetworkCapacity G x pPlus pMinus outside) U =
      G.cutSlack x U - (∑ v ∈ U, (pPlus v - pMinus v)) + (2 + ∑ v, pPlus v) := by
  classical
  have hproper : G.Proper U := ⟨⟨inside, hi⟩, fun h => ho (h.symm ▸ mem_univ outside)⟩
  unfold directedCutValue
  rw [Fintype.sum_sum_type]
  simp only [slackNetworkTail, slackNetworkHead, splitSlackNetworkCapacity, Sum.elim_inl, Sum.elim_inr]
  have hbase : (∑ a : Arc G, if (G.arcEnds a).1 ∉ U ∧ (G.arcEnds a).2 ∈ U
      then rootedArcPoint G x outside a else 0) =
      (G.cutFree U).card + G.mass x (G.cutLinks U) := by
    change directedCutValue _ _ _ _ = _
    rw [directedCutValue_arcEnds]
    exact rootedArcPoint_entering_sum G x outside U ho
  erw [hbase]
  rw [Fintype.sum_prod_type]
  have hcap (v : Fin G.n) :
      (∑ b : Bool, if (if b = true then outside else v) ∉ U ∧
          (if b = true then v else inside) ∈ U then
        (if b = true then pMinus v else pPlus v) else 0) =
          pPlus v - if v ∈ U then pPlus v - pMinus v else 0 := by
    rw [show (univ : Finset Bool) = {false, true} by decide]
    by_cases hv : v ∈ U
    · simp [hi, ho, hv]
    · simp [hi, ho, hv]
  simp_rw [hcap]
  rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter]
  simp only [Instance.cutSlack, hproper, ite_true]
  ring

private theorem split_slack_network_nonneg (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (pPlus pMinus : Fin G.n → ℚ) (hp : ∀ v, 0 ≤ pPlus v ∧ 0 ≤ pMinus v)
    (s : Fin G.n) (a : SlackNetworkArc G) :
    0 ≤ splitSlackNetworkCapacity G x pPlus pMinus s a := by
  cases a with
  | inl a => exact (rootedArcPoint_boxes G x hx s a).1
  | inr a =>
    obtain ⟨v, b⟩ := a
    cases b
    · exact (hp v).1
    · exact (hp v).2

private theorem positive_minus_negative (p : ℚ) : max 0 p - max 0 (-p) = p := by
  by_cases hp : 0 ≤ p
  · rw [max_eq_right hp, max_eq_left (neg_nonpos.mpr hp), sub_zero]
  · have hn : p ≤ 0 := le_of_not_ge hp
    rw [max_eq_left hn, max_eq_right (neg_nonneg.mpr hn), zero_sub, neg_neg]

private def slackNetworkCapacity (G : Instance) (x : Point G) (p : Fin G.n → ℚ)
    (outside : Fin G.n) : SlackNetworkArc G → ℚ :=
  splitSlackNetworkCapacity G x (fun v => max 0 (p v)) (fun v => max 0 (-p v)) outside

private theorem slack_network_nonneg (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (p : Fin G.n → ℚ) (outside : Fin G.n) (a : SlackNetworkArc G) :
    0 ≤ slackNetworkCapacity G x p outside a := by
  cases a with
  | inl a => exact (rootedArcPoint_boxes G x hx outside a).1
  | inr a =>
    rcases a with ⟨v, b⟩
    cases b <;> exact le_max_left _ _

/-- The directed cut capacity differs from the potential's slack by a
constant. Positive terms enter from vertices outside the shore, and negative
terms enter from the distinguished outside vertex. -/
private theorem slack_network_cut_value (G : Instance) (x : Point G) (p : Fin G.n → ℚ)
    (inside outside : Fin G.n) (U : Shore G) (hi : inside ∈ U) (ho : outside ∉ U) :
    directedCutValue (slackNetworkTail G outside) (slackNetworkHead G inside)
      (slackNetworkCapacity G x p outside) U =
      G.cutSlack x U - (∑ v ∈ U, p v) + (2 + ∑ v, max 0 (p v)) := by
  simpa only [slackNetworkCapacity, positive_minus_negative] using
    split_slack_network_cut_value G x (fun v => max 0 (p v)) (fun v => max 0 (-p v)) inside outside U hi ho

private theorem slack_potential_iff_forced_cuts (G : Instance) (x : Point G) (p : Fin G.n → ℚ) :
    G.slackPotential x p ↔ (∑ v, p v) = 0 ∧
      ∀ inside outside (U : Shore G), inside ∈ U → outside ∉ U →
        2 + (∑ v, max 0 (p v)) ≤ directedCutValue (slackNetworkTail G outside)
          (slackNetworkHead G inside) (slackNetworkCapacity G x p outside) U := by
  classical
  constructor
  · rintro ⟨ht, hp⟩
    refine ⟨ht, fun inside outside U hi ho => ?_⟩
    rw [slack_network_cut_value G x p inside outside U hi ho]
    linarith only [hp U]
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun U => ?_⟩
    by_cases hp : G.Proper U
    · obtain ⟨i, hi⟩ := hp.1
      obtain ⟨j, hj⟩ : ∃ j : Fin G.n, j ∉ U := by
        by_contra! h
        exact hp.2 (Subset.antisymm (subset_univ _) (fun j _ => h j))
      have hs := h i j U hi hj
      rw [slack_network_cut_value G x p i j U hi hj] at hs
      linarith only [hs]
    · have hu : U = ∅ ∨ U = univ := by
        rw [Instance.Proper, not_and_or, not_not, not_nonempty_iff_eq_empty] at hp
        exact hp
      rcases hu with rfl | rfl <;> simp [Instance.cutSlack, Instance.Proper, ht]

/-- Every optimal potential has a tight separator for each ordered pair,
since otherwise a small transfer from the outside vertex to the inside
vertex preserves every slack inequality and raises the objective. -/
private theorem optimal_slack_has_tight_pairs (G : Instance) (x : Point G) (p : Fin G.n → ℚ)
    (hp : G.slackPotential x p) (Z : Shore G)
    (hmax : ∀ q, G.slackPotential x q → (∑ v ∈ Z, q v) ≤ ∑ v ∈ Z, p v) :
    SeparatesShore Z (slackTightShores G x p) := by
  classical
  intro z hz s hs
  by_contra hnone
  let candidates := (univ : Finset (Shore G)).filter fun U => z ∈ U ∧ s ∉ U
  have hzne : z ≠ s := fun h => hs (h ▸ hz)
  have hn : candidates.Nonempty := ⟨{z}, by simp [candidates, Ne.symm hzne]⟩
  let defect (U : Shore G) := G.cutSlack x U - ∑ v ∈ U, p v
  obtain ⟨W, hW, hmin⟩ := exists_min_image candidates defect hn
  let d := defect W
  have hd : 0 < d := by
    apply sub_pos.mpr (lt_of_le_of_ne (hp.2 W) ?_)
    intro he
    obtain ⟨hzin, hsout⟩ := (mem_filter.mp hW).2
    exact hnone ⟨W, mem_filter.mpr ⟨mem_univ _, he⟩, hzin, hsout⟩
  let q (v : Fin G.n) : ℚ := p v + (if v = z then d else 0) - (if v = s then d else 0)
  have hsum (U : Shore G) : (∑ v ∈ U, q v) =
      (∑ v ∈ U, p v) + (if z ∈ U then d else 0) - (if s ∈ U then d else 0) := by
    simp [q, sum_add_distrib, sum_sub_distrib]
  have hq : G.slackPotential x q := by
    refine ⟨?_, fun U => ?_⟩
    · rw [hsum univ, hp.1]
      simp
    · rw [hsum]
      by_cases hz' : z ∈ U <;> by_cases hs' : s ∈ U
      · simpa [hz', hs'] using hp.2 U
      · have h := hmin U (mem_filter.mpr ⟨mem_univ _, hz', hs'⟩)
        change d ≤ G.cutSlack x U - ∑ v ∈ U, p v at h
        simp only [hz', hs', ite_true, ite_false, sub_zero]
        linarith only [h]
      · simp only [hz', hs', ite_true, ite_false, add_zero]
        linarith only [hp.2 U, hd]
      · simpa [hz', hs'] using hp.2 U
  have h := hmax q hq
  rw [hsum, ite_eq_left hz, ite_eq_right hs, sub_zero] at h
  linarith only [h, hd]

/-- An ordered-pair table of minimum cuts with the least shore at every tie
feeds the bounded overlap-and-pruning routine. The output attains the dual
value and the least-slack value. -/
private theorem recover_least_slack_from_min_cut_table (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (p : Fin G.n → ℚ) (hp : G.slackPotential x p)
    (Z : Shore G) (hopt : ∀ q, G.slackPotential x q → (∑ v ∈ Z, q v) ≤ ∑ v ∈ Z, p v)
    (M : Fin G.n → Fin G.n → Shore G)
    (hM : ∀ z ∈ Z, ∀ s ∉ Z,
      let cost := directedCutValue (slackNetworkTail G s) (slackNetworkHead G z)
        (slackNetworkCapacity G x p s)
      z ∈ M z s ∧ s ∉ M z s ∧
        ∀ U : Shore G, z ∈ U → s ∉ U → cost (M z s) ≤ cost U ∧
          (cost U = cost (M z s) → M z s ⊆ U)) :
    let D := recoverSlackCutFamily Z M
    D.Nodup ∧ G.admissibleFamily D.toFinset ∧ G.sameCutParity D.toFinset Z ∧
      G.familySlack x D.toFinset = G.leastSlack x Z ∧
      (∑ v ∈ Z, p v) = G.leastSlack x Z ∧ D.toFinset.card ≤ Z.card * (univ \ Z).card := by
  have hsep := optimal_slack_has_tight_pairs G x p hp Z hopt
  have hlower := ((slack_potential_iff_forced_cuts G x p).mp hp).2
  have hleast (z : Fin G.n) (hz : z ∈ Z) (s : Fin G.n) (hs : s ∉ Z) :
      IsLeastSeparatingShore (slackTightShores G x p) z s (M z s) := by
    let cost := directedCutValue (slackNetworkTail G s) (slackNetworkHead G z)
      (slackNetworkCapacity G x p s)
    let offset := 2 + ∑ v, max 0 (p v)
    obtain ⟨hzM, hsM, hmin⟩ := hM z hz s hs
    have htight (U : Shore G) (hU : U ∈ slackTightShores G x p) (hzu : z ∈ U) (hsu : s ∉ U) :
        cost U = offset := by
      change directedCutValue _ _ _ _ = _
      rw [slack_network_cut_value G x p z s U hzu hsu]
      rw [(mem_filter.mp hU).2, sub_self, zero_add]
    obtain ⟨W, hW, hzW, hsW⟩ := hsep z hz s hs
    have hoff : cost (M z s) = offset :=
      le_antisymm ((hmin W hzW hsW).1.trans_eq (htight W hW hzW hsW)) (hlower z s _ hzM hsM)
    have heq := slack_network_cut_value G x p z s (M z s) hzM hsM
    change cost (M z s) = _ at heq
    rw [hoff] at heq
    have hMTight : M z s ∈ slackTightShores G x p :=
      mem_filter.mpr ⟨mem_univ _, by linarith only [heq]⟩
    refine ⟨hMTight, hzM, hsM, fun U hU hzu hsu => ?_⟩
    exact (hmin U hzu hsu).2 ((htight U hU hzu hsu).trans hoff.symm)
  obtain ⟨hlist, hcard, hadm, hpar, hfamily, _⟩ := recovered_slack_family_attains G x hx p hp Z M hleast
  obtain ⟨_, _, ⟨q, hq, hqeq⟩, hupper⟩ := leastSlack_min_max G x hx Z
  have heq := le_antisymm (hupper p hp) (hqeq.symm.trans_le (hopt q hq))
  exact ⟨hlist, hadm, hpar, hfamily.trans heq, heq, hcard⟩

private theorem least_residual_shore_of_optimal_flow {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (c f : E → ℚ) (source sink : V) (hs : source ≠ sink)
    (hf : FeasibleArcFlow tail head c f source sink)
    (hopt : ∀ g, FeasibleArcFlow tail head c g source sink →
      flowDivergence tail head g source ≤ flowDivergence tail head f source) :
    let M := leastResidualShore tail head c f sink
    let cost := directedCutValue tail head c
    sink ∈ M ∧ source ∉ M ∧
      ∀ U : Finset V, sink ∈ U → source ∉ U → cost M ≤ cost U ∧ (cost U = cost M → M ⊆ U) := by
  classical
  have hsource : source ∉ leastResidualShore tail head c f sink := by
    intro hcontra
    let arcs := (univ : Finset (E × Bool)).toList
    have harcs (a : E × Bool) : a ∈ arcs := mem_toList.mpr (mem_univ _)
    obtain ⟨_, _, g, _, hpos, _, _, _, _, _, hg, hval⟩ :=
      residual_flow_step_augments tail head c f arcs harcs source sink hs hf hcontra
    have hb := hopt g hg
    linarith only [hb, hval, hpos]
  obtain ⟨hsink, hout, _, hmin⟩ := least_residual_shore_cut_certificate tail head c f source sink hf hsource
  exact ⟨hsink, hout, hmin⟩

/-- Certified maximum flows for the ordered pairs suffice to compute the
attaining family for an optimal potential. The algorithm takes the least
sink sides in the residual networks and feeds them to the overlap routine. -/
private theorem recover_least_slack_from_optimal_flows (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (p : Fin G.n → ℚ) (hp : G.slackPotential x p) (Z : Shore G)
    (hopt : ∀ q, G.slackPotential x q → (∑ v ∈ Z, q v) ≤ ∑ v ∈ Z, p v)
    (f : Fin G.n → Fin G.n → SlackNetworkArc G → ℚ)
    (hFlow : ∀ z ∈ Z, ∀ s ∉ Z, ∀ _ : ∀ a, 0 ≤ slackNetworkCapacity G x p s a,
      let tail := slackNetworkTail G s
      let head := slackNetworkHead G z
      let c := slackNetworkCapacity G x p s
      FeasibleArcFlow tail head c (f z s) s z ∧
        ∀ g, FeasibleArcFlow tail head c g s z →
          flowDivergence tail head g s ≤ flowDivergence tail head (f z s) s) :
    let M (z s : Fin G.n) := leastResidualShore (slackNetworkTail G s) (slackNetworkHead G z)
      (slackNetworkCapacity G x p s) (f z s) z
    let D := recoverSlackCutFamily Z M
    D.Nodup ∧ G.admissibleFamily D.toFinset ∧ G.sameCutParity D.toFinset Z ∧
      G.familySlack x D.toFinset = G.leastSlack x Z ∧
      (∑ v ∈ Z, p v) = G.leastSlack x Z ∧ D.toFinset.card ≤ Z.card * (univ \ Z).card := by
  intro M
  apply recover_least_slack_from_min_cut_table G x hx p hp Z hopt M
  intro z hz s hs
  have hne : s ≠ z := fun h => hs (h.symm ▸ hz)
  obtain ⟨hf, hbest⟩ := hFlow z hz s hs (slack_network_nonneg G x hx p s)
  exact least_residual_shore_of_optimal_flow (slackNetworkTail G s) (slackNetworkHead G z)
    (slackNetworkCapacity G x p s) (f z s) s z hne hf hbest

private def listBothOrientations {α : Type*} (xs : List α) : List (α × Bool) :=
  xs.flatMap fun a => [(a, false), (a, true)]

private theorem mem_list_both_orientations {α : Type*} (xs : List α) (a : α) (b : Bool) (ha : a ∈ xs) :
    (a, b) ∈ listBothOrientations xs := by
  apply List.mem_flatMap.mpr
  exact ⟨a, ha, by cases b <;> simp⟩

private def slackResidualArcOrder (G : Instance) : List (SlackNetworkArc G × Bool) :=
  let original : List (Edge G) :=
    (List.finRange G.f).map Sum.inl ++ (List.finRange G.m).map Sum.inr
  listBothOrientations
    ((listBothOrientations original).map Sum.inl ++
      (listBothOrientations (List.finRange G.n)).map Sum.inr)

private theorem slack_residual_arc_order_complete (G : Instance) (r : SlackNetworkArc G × Bool) :
    r ∈ slackResidualArcOrder G := by
  obtain ⟨a, b⟩ := r
  apply mem_list_both_orientations
  cases a with
  | inl a =>
    obtain ⟨e, i⟩ := a
    apply List.mem_append_left
    apply List.mem_map_of_mem
    apply mem_list_both_orientations
    cases e with
    | inl e => exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange e))
    | inr e => exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange e))
  | inr a =>
    obtain ⟨v, i⟩ := a
    exact List.mem_append_right _ (List.mem_map_of_mem
      (mem_list_both_orientations _ v i (List.mem_finRange v)))

private def slackNetworkMaximumFlow (G : Instance) (x : Point G) (p : Fin G.n → ℚ)
    (z s : Fin G.n) : SlackNetworkArc G → ℚ :=
  shortestAugmentingFlow (slackNetworkTail G s) (slackNetworkHead G z)
    (slackNetworkCapacity G x p s) (slackResidualArcOrder G) s z

/-- From an optimal potential, compute the attaining least-slack family by
solving the directed flow problem for each ordered pair of vertices. -/
private def leastSlackFamilyAtOptimalPotential (G : Instance) (x : Point G)
    (p : Fin G.n → ℚ) (Z : Shore G) : List (Shore G) :=
  recoverSlackCutFamily Z fun z s =>
    leastResidualShore (slackNetworkTail G s) (slackNetworkHead G z)
      (slackNetworkCapacity G x p s) (slackNetworkMaximumFlow G x p z s) z

private theorem least_slack_family_at_optimal_potential_correct (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (p : Fin G.n → ℚ) (hp : G.slackPotential x p) (Z : Shore G)
    (hopt : ∀ q, G.slackPotential x q → (∑ v ∈ Z, q v) ≤ ∑ v ∈ Z, p v) :
    let D := leastSlackFamilyAtOptimalPotential G x p Z
    D.Nodup ∧ G.admissibleFamily D.toFinset ∧ G.sameCutParity D.toFinset Z ∧
      G.familySlack x D.toFinset = G.leastSlack x Z ∧
      (∑ v ∈ Z, p v) = G.leastSlack x Z ∧ D.toFinset.card ≤ Z.card * (univ \ Z).card := by
  apply recover_least_slack_from_optimal_flows G x hx p hp Z hopt (slackNetworkMaximumFlow G x p)
  intro z hz s hs hc
  have hne : s ≠ z := fun h => hs (h.symm ▸ hz)
  exact shortest_augmenting_flow_optimal (slackNetworkTail G s) (slackNetworkHead G z)
    (slackNetworkCapacity G x p s) hc (slackResidualArcOrder G) (slack_residual_arc_order_complete G) s z hne

/-- A polynomial-size extended formulation for feasible slack potentials.
Each ordered pair has its own directed flow with affine capacity bounds. -/
private def SlackFlowLPFeasible (G : Instance) (x : Point G) (pPlus pMinus : Fin G.n → ℚ)
    (f : Fin G.n → Fin G.n → SlackNetworkArc G → ℚ) : Prop :=
  (∀ v, 0 ≤ pPlus v ∧ 0 ≤ pMinus v) ∧
    (∑ v, (pPlus v - pMinus v)) = 0 ∧
    ∀ z s : Fin G.n, s ≠ z →
      let tail := slackNetworkTail G s
      let head := slackNetworkHead G z
      let c := splitSlackNetworkCapacity G x pPlus pMinus s
      FeasibleArcFlow tail head c (f z s) s z ∧
        2 + (∑ v, pPlus v) ≤ flowDivergence tail head (f z s) s

private theorem slack_flow_lp_projection (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (pPlus pMinus : Fin G.n → ℚ) (hp : ∀ v, 0 ≤ pPlus v ∧ 0 ≤ pMinus v) :
    G.slackPotential x (fun v => pPlus v - pMinus v) ↔
      ∃ f, SlackFlowLPFeasible G x pPlus pMinus f := by
  classical
  constructor
  · intro h
    let f (z s : Fin G.n) := shortestAugmentingFlow (slackNetworkTail G s) (slackNetworkHead G z)
      (splitSlackNetworkCapacity G x pPlus pMinus s) (slackResidualArcOrder G) s z
    refine ⟨f, hp, h.1, fun z s hne => ?_⟩
    let tail := slackNetworkTail G s
    let head := slackNetworkHead G z
    let c := splitSlackNetworkCapacity G x pPlus pMinus s
    have hc := split_slack_network_nonneg G x hx pPlus pMinus hp s
    obtain ⟨hf, hsource⟩ := shortest_augmenting_flow_saturated tail head c hc
      (slackResidualArcOrder G) (slack_residual_arc_order_complete G) s z hne
    obtain ⟨hz, hs, hcut, _⟩ :=
      least_residual_shore_cut_certificate tail head c (f z s) s z hf hsource
    let U := leastResidualShore tail head c (f z s) z
    refine ⟨hf, ?_⟩
    have hslack := h.2 U
    rw [split_slack_network_cut_value G x pPlus pMinus z s U hz hs] at hcut
    linarith only [hcut, hslack]
  · rintro ⟨f, -, hpZero, hflow⟩
    refine ⟨hpZero, fun U => ?_⟩
    by_cases hU : G.Proper U
    · obtain ⟨z, hz⟩ := hU.1
      obtain ⟨s, hs⟩ : ∃ s, s ∉ U := by
        by_contra! h
        exact hU.2 (Subset.antisymm (subset_univ _) (fun i _ => h i))
      have hsne : s ≠ z := fun he => hs (he.symm ▸ hz)
      obtain ⟨hf, hmin⟩ := hflow z s hsne
      have h := hmin.trans (flow_value_le_cut (slackNetworkTail G s) (slackNetworkHead G z)
        (splitSlackNetworkCapacity G x pPlus pMinus s) (f z s) s z hf U hz hs)
      rw [split_slack_network_cut_value G x pPlus pMinus z s U hz hs] at h
      linarith only [h]
    · rw [Instance.Proper, not_and_or, not_not, not_nonempty_iff_eq_empty] at hU
      rcases hU with rfl | rfl <;> simp [Instance.cutSlack, Instance.Proper, hpZero]

/-- Optimizing the explicit flow LP gives the potential needed by the
least-slack reconstruction. -/
private theorem optimal_slack_of_flow_lp_optimum (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (Z : Shore G) (pPlus pMinus : Fin G.n → ℚ) (f : Fin G.n → Fin G.n → SlackNetworkArc G → ℚ)
    (hf : SlackFlowLPFeasible G x pPlus pMinus f)
    (hopt : ∀ qPlus qMinus g, SlackFlowLPFeasible G x qPlus qMinus g →
      (∑ v ∈ Z, (qPlus v - qMinus v)) ≤ ∑ v ∈ Z, (pPlus v - pMinus v)) :
    let p := fun v => pPlus v - pMinus v
    G.slackPotential x p ∧ ∀ q, G.slackPotential x q → (∑ v ∈ Z, q v) ≤ ∑ v ∈ Z, p v := by
  refine ⟨(slack_flow_lp_projection G x hx pPlus pMinus hf.1).mpr ⟨f, hf⟩, ?_⟩
  intro q hq
  let qPlus := fun v => max 0 (q v)
  let qMinus := fun v => max 0 (-q v)
  have he : (fun v => qPlus v - qMinus v) = q := funext fun v => positive_minus_negative (q v)
  obtain ⟨g, hg⟩ := (slack_flow_lp_projection G x hx qPlus qMinus
    (fun _ => ⟨le_max_left _ _, le_max_left _ _⟩)).mp (he.symm ▸ hq)
  simpa only [show ∀ v, qPlus v - qMinus v = q v from congrFun he] using hopt qPlus qMinus g hg

private abbrev SlackFlowColumn (G : Instance) :=
  (Fin G.n × Bool) ⊕ ((Fin G.n × Fin G.n) × SlackNetworkArc G)

private abbrev SlackFlowPair (G : Instance) := {p : Fin G.n × Fin G.n // p.2 ≠ p.1}

private abbrev SlackFlowRow (G : Instance) :=
  (Fin G.n × Bool) ⊕ (Bool ⊕ (SlackFlowPair G ×
    ((SlackNetworkArc G × Bool) ⊕ ((Fin G.n × Bool) ⊕ Unit))))

private abbrev SlackFlowFunctional (G : Instance) := (SlackFlowColumn G → ℚ) →ₗ[ℚ] ℚ

private def slackLPPrice (G : Instance) (v : Fin G.n) (sign : Bool) : SlackFlowFunctional G :=
  LinearMap.proj (.inl (v, sign))

private def slackLPFlow (G : Instance) (z s : Fin G.n) (a : SlackNetworkArc G) : SlackFlowFunctional G :=
  LinearMap.proj (.inr ((z, s), a))

private def slackLPDivergence (G : Instance) (z s v : Fin G.n) : SlackFlowFunctional G :=
  (∑ a, if v = slackNetworkTail G s a then slackLPFlow G z s a else 0) -
    ∑ a, if v = slackNetworkHead G z a then slackLPFlow G z s a else 0

private def slackLPPotential (G : Instance) (v : Fin G.n) : SlackFlowFunctional G :=
  slackLPPrice G v false - slackLPPrice G v true

private def slackLPObjective (G : Instance) (Z : Shore G) : SlackFlowFunctional G :=
  ∑ v ∈ Z, slackLPPotential G v

private def slackLPSigned (G : Instance) (b : Bool) (a : SlackFlowFunctional G) : SlackFlowFunctional G :=
  if b then -a else a

private theorem slack_lp_signed_nonneg_iff (G : Instance) (a : SlackFlowFunctional G)
    (X : SlackFlowColumn G → ℚ) : (∀ b : Bool, 0 ≤ slackLPSigned G b a X) ↔ a X = 0 := by
  constructor
  · intro hx
    have h₁ := hx false
    have h₂ := hx true
    simp [slackLPSigned] at h₁ h₂
    exact le_antisymm h₂ h₁
  · intro hx b
    cases b <;> simp [slackLPSigned, hx]

/-- The linear form and right-hand side of every constraint of the extended
least-slack program. A conservation row at a terminal is the zero inequality. -/
private def slackLPRow (G : Instance) (x : Point G) : SlackFlowRow G → SlackFlowFunctional G × ℚ
  | .inl (v, b) => (slackLPPrice G v b, 0)
  | .inr (.inl b) => (slackLPSigned G b (∑ v, slackLPPotential G v), 0)
  | .inr (.inr (p, .inl (a, false))) => (slackLPFlow G p.val.1 p.val.2 a, 0)
  | .inr (.inr (p, .inl (.inl a, true))) =>
      (-slackLPFlow G p.val.1 p.val.2 (.inl a), -rootedArcPoint G x p.val.2 a)
  | .inr (.inr (p, .inl (.inr (v, b), true))) =>
      (slackLPPrice G v b - slackLPFlow G p.val.1 p.val.2 (.inr (v, b)), 0)
  | .inr (.inr (p, .inr (.inl (v, b)))) =>
      if v = p.val.1 ∨ v = p.val.2 then (0, 0)
      else (slackLPSigned G b (slackLPDivergence G p.val.1 p.val.2 v), 0)
  | .inr (.inr (p, .inr (.inr _))) =>
      (slackLPDivergence G p.val.1 p.val.2 p.val.2 - ∑ v, slackLPPrice G v false, 2)

private def packSlackLPPoint (G : Instance) (pPlus pMinus : Fin G.n → ℚ)
    (f : Fin G.n → Fin G.n → SlackNetworkArc G → ℚ) : SlackFlowColumn G → ℚ
  | .inl (v, b) => if b then pMinus v else pPlus v
  | .inr ((z, s), a) => f z s a

private theorem slack_lp_objective_eval (G : Instance) (Z : Shore G) (pPlus pMinus : Fin G.n → ℚ)
    (f : Fin G.n → Fin G.n → SlackNetworkArc G → ℚ) :
    slackLPObjective G Z (packSlackLPPoint G pPlus pMinus f) = ∑ v ∈ Z, (pPlus v - pMinus v) := by
  simp [slackLPObjective, slackLPPotential, slackLPPrice, packSlackLPPoint, LinearMap.sum_apply]

private theorem slack_lp_balance_eval (G : Instance) (pPlus pMinus : Fin G.n → ℚ)
    (f : Fin G.n → Fin G.n → SlackNetworkArc G → ℚ) :
    (∑ v, slackLPPotential G v) (packSlackLPPoint G pPlus pMinus f) = ∑ v, (pPlus v - pMinus v) :=
  slack_lp_objective_eval G univ pPlus pMinus f

private theorem slack_lp_divergence_eval (G : Instance) (pPlus pMinus : Fin G.n → ℚ)
    (f : Fin G.n → Fin G.n → SlackNetworkArc G → ℚ) (z s v : Fin G.n) :
    slackLPDivergence G z s v (packSlackLPPoint G pPlus pMinus f) =
      flowDivergence (slackNetworkTail G s) (slackNetworkHead G z) (f z s) v := by
  have h (ends : SlackNetworkArc G → Fin G.n) :
      (∑ a, if v = ends a then slackLPFlow G z s a else 0) (packSlackLPPoint G pPlus pMinus f) =
        ∑ a, if v = ends a then f z s a else 0 := by
    rw [LinearMap.sum_apply]
    apply sum_congr rfl
    intro a _
    by_cases he : v = ends a
    · rw [ite_eq_left he, ite_eq_left he]
      rfl
    · rw [ite_eq_right he, ite_eq_right he]
      rfl
  simp only [slackLPDivergence, LinearMap.sub_apply, flowDivergence, h]

private theorem slack_lp_arc_rows (G : Instance) (x : Point G) (pPlus pMinus : Fin G.n → ℚ)
    (f : Fin G.n → Fin G.n → SlackNetworkArc G → ℚ) (p : SlackFlowPair G) (a : SlackNetworkArc G) :
    let X := packSlackLPPoint G pPlus pMinus f
    (∀ b : Bool, (slackLPRow G x (.inr (.inr (p, .inl (a, b))))).2 ≤
      (slackLPRow G x (.inr (.inr (p, .inl (a, b))))).1 X) ↔
    0 ≤ f p.val.1 p.val.2 a ∧ f p.val.1 p.val.2 a ≤ splitSlackNetworkCapacity G x pPlus pMinus p.val.2 a := by
  intro X
  constructor
  · intro hx
    refine ⟨hx false, ?_⟩
    have h := hx true
    cases a with
    | inl a =>
      exact neg_le_neg_iff.mp (show -rootedArcPoint G x p.val.2 a ≤ -f p.val.1 p.val.2 (.inl a) from h)
    | inr a =>
      change 0 ≤ (if a.2 then pMinus a.1 else pPlus a.1) - f p.val.1 p.val.2 (.inr a) at h
      exact sub_nonneg.mp h
  · intro hx b
    cases b
    · exact hx.1
    · cases a with
      | inl a => exact neg_le_neg hx.2
      | inr a => exact sub_nonneg.mpr hx.2

private theorem slack_lp_conservation_rows (G : Instance) (x : Point G) (pPlus pMinus : Fin G.n → ℚ)
    (f : Fin G.n → Fin G.n → SlackNetworkArc G → ℚ) (p : SlackFlowPair G) (v : Fin G.n) :
    let X := packSlackLPPoint G pPlus pMinus f
    (∀ b : Bool, (slackLPRow G x (.inr (.inr (p, .inr (.inl (v, b)))))).2 ≤
      (slackLPRow G x (.inr (.inr (p, .inr (.inl (v, b)))))).1 X) ↔
    (v ≠ p.val.2 → v ≠ p.val.1 →
      flowDivergence (slackNetworkTail G p.val.2) (slackNetworkHead G p.val.1) (f p.val.1 p.val.2) v = 0) := by
  intro X
  by_cases hs : v = p.val.2
  · simp [slackLPRow, hs]
  by_cases ht : v = p.val.1
  · simp [slackLPRow, ht]
  simp only [slackLPRow, ht, hs, or_self, ite_false, ne_eq, not_false_eq_true, forall_const]
  rw [slack_lp_signed_nonneg_iff]
  exact (slack_lp_divergence_eval G pPlus pMinus f _ _ _).symm ▸ Iff.rfl

private theorem slack_lp_threshold_row (G : Instance) (x : Point G) (pPlus pMinus : Fin G.n → ℚ)
    (f : Fin G.n → Fin G.n → SlackNetworkArc G → ℚ) (p : SlackFlowPair G) :
    let X := packSlackLPPoint G pPlus pMinus f
    (slackLPRow G x (.inr (.inr (p, .inr (.inr ()))))).2 ≤
        (slackLPRow G x (.inr (.inr (p, .inr (.inr ()))))).1 X ↔
    2 + (∑ v, pPlus v) ≤ flowDivergence (slackNetworkTail G p.val.2) (slackNetworkHead G p.val.1)
      (f p.val.1 p.val.2) p.val.2 := by
  simp only [slackLPRow, LinearMap.sub_apply, slack_lp_divergence_eval,
    LinearMap.sum_apply, slackLPPrice, LinearMap.proj_apply, packSlackLPPoint, Bool.false_eq_true, ite_false]
  exact le_sub_iff_add_le

private theorem slack_lp_rows_exact (G : Instance) (x : Point G) (pPlus pMinus : Fin G.n → ℚ)
    (f : Fin G.n → Fin G.n → SlackNetworkArc G → ℚ) :
    let X := packSlackLPPoint G pPlus pMinus f
    (∀ r : SlackFlowRow G, (slackLPRow G x r).2 ≤ (slackLPRow G x r).1 X) ↔
      SlackFlowLPFeasible G x pPlus pMinus f := by
  intro X
  constructor
  · intro h
    refine ⟨fun v => ⟨h (.inl (v, false)), h (.inl (v, true))⟩, ?_, ?_⟩
    · rw [← slack_lp_balance_eval G pPlus pMinus f]
      exact (slack_lp_signed_nonneg_iff G _ X).mp (fun b => h (.inr (.inl b)))
    · intro z s hsz
      let p : SlackFlowPair G := ⟨(z, s), hsz⟩
      refine ⟨⟨?_, ?_⟩, (slack_lp_threshold_row G x pPlus pMinus f p).mp ?_⟩
      · intro a
        exact (slack_lp_arc_rows G x pPlus pMinus f p a).mp (fun b => h (.inr (.inr (p, .inl (a, b)))))
      · intro v
        exact (slack_lp_conservation_rows G x pPlus pMinus f p v).mp
          (fun b => h (.inr (.inr (p, .inr (.inl (v, b))))))
      · exact h (.inr (.inr (p, .inr (.inr ()))))
  · intro h r
    rcases r with ⟨v, b⟩ | (b | ⟨p, (⟨a, b⟩ | (⟨v, b⟩ | u))⟩)
    · cases b
      · exact (h.1 v).1
      · exact (h.1 v).2
    · exact (slack_lp_signed_nonneg_iff G _ X).mpr ((slack_lp_balance_eval G pPlus pMinus f).trans h.2.1) b
    · exact (slack_lp_arc_rows G x pPlus pMinus f p a).mpr ((h.2.2 _ _ p.property).1.1 a) b
    · exact (slack_lp_conservation_rows G x pPlus pMinus f p v).mpr ((h.2.2 _ _ p.property).1.2 v) b
    · cases u
      exact (slack_lp_threshold_row G x pPlus pMinus f p).mpr (h.2.2 _ _ p.property).2

private theorem slack_lp_dimensions (G : Instance) :
    let n := G.n
    let e := 2 * (G.f + G.m + n)
    Fintype.card (SlackFlowColumn G) = 2 * n + n ^ 2 * e ∧
      Fintype.card (SlackFlowRow G) ≤ 2 * n + 2 + n ^ 2 * (2 * e + 2 * n + 1) := by
  intro n e
  have harcs : Fintype.card (SlackNetworkArc G) = e := by
    dsimp only [SlackNetworkArc, Arc, Edge, n, e]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have hp : Fintype.card (SlackFlowPair G) ≤ n ^ 2 := by
    have h := Fintype.card_le_of_injective (fun p : SlackFlowPair G => p.val) Subtype.val_injective
    exact h.trans_eq (by simp [n, Fintype.card_prod, pow_two])
  constructor
  · simp only [SlackFlowColumn, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, harcs, pow_two, n]
    ring
  · simp only [SlackFlowRow, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_unit, harcs, n]
    have hm := Nat.mul_le_mul_right (2 * e + 2 * G.n + 1)
      (show Fintype.card (SlackFlowPair G) ≤ G.n ^ 2 from hp)
    rw [show e * 2 + (G.n * 2 + 1) = 2 * e + 2 * G.n + 1 by omega]
    omega

private instance (G : Instance) : DecidableEq (SlackFlowColumn G) := by
  letI : DecidableEq ((Fin G.n × Fin G.n) × SlackNetworkArc G) := inferInstance
  exact fun a b => instDecidableEqSum a b

private def slackLPMatrix (G : Instance) (x : Point G) (r : SlackFlowRow G)
    (a : SlackFlowColumn G) : ℚ :=
  (slackLPRow G x r).1 (Pi.single a 1)

private def slackLPObjectiveVector (G : Instance) (Z : Shore G) (a : SlackFlowColumn G) : ℚ :=
  slackLPObjective G Z (Pi.single a 1)

private theorem linear_form_dot_product {α : Type*} [Fintype α] [DecidableEq α]
    (L : (α → ℚ) →ₗ[ℚ] ℚ) (X : α → ℚ) :
    L X = ∑ a, L (Pi.single a 1) * X a := by
  have he (a : α) : X a • (Pi.single a (1 : ℚ)) = Pi.single a (X a) := by
    funext j
    by_cases h : j = a
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h]
  calc
    L X = L (∑ a, X a • (Pi.single a (1 : ℚ))) := by
      congr 1
      simp_rw [he, Finset.univ_sum_single]
    _ = _ := by simp [map_sum, mul_comm]

private theorem unpack_slack_lp_point (G : Instance) (X : SlackFlowColumn G → ℚ) :
    ∃ (pPlus pMinus : Fin G.n → ℚ) (f : Fin G.n → Fin G.n → SlackNetworkArc G → ℚ),
      X = packSlackLPPoint G pPlus pMinus f := by
  refine ⟨fun v => X (.inl (v, false)), fun v => X (.inl (v, true)),
    fun z s a => X (.inr ((z, s), a)), ?_⟩
  funext a
  rcases a with ⟨v, b⟩ | ⟨⟨z, s⟩, e⟩
  · cases b <;> rfl
  · rfl

/-- From an optimum of the explicit matrix LP, read the potential from the
first coordinates and compute its attaining cut family. -/
private theorem least_slack_from_matrix_lp_optimum (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (Z : Shore G) (X : SlackFlowColumn G → ℚ)
    (hX : ∀ r, (slackLPRow G x r).2 ≤ ∑ a, slackLPMatrix G x r a * X a)
    (hOpt : ∀ Y : SlackFlowColumn G → ℚ,
      (∀ r, (slackLPRow G x r).2 ≤ ∑ a, slackLPMatrix G x r a * Y a) →
      (∑ a, slackLPObjectiveVector G Z a * Y a) ≤ ∑ a, slackLPObjectiveVector G Z a * X a) :
    let p (v : Fin G.n) := X (.inl (v, false)) - X (.inl (v, true))
    let D := leastSlackFamilyAtOptimalPotential G x p Z
    D.Nodup ∧ G.admissibleFamily D.toFinset ∧ G.sameCutParity D.toFinset Z ∧
      G.slackPotential x p ∧ (∑ v ∈ Z, p v) = G.leastSlack x Z ∧
      G.familySlack x D.toFinset = G.leastSlack x Z ∧ D.toFinset.card ≤ Z.card * (univ \ Z).card := by
  obtain ⟨pPlus, pMinus, f, rfl⟩ := unpack_slack_lp_point G X
  have hRow (r : SlackFlowRow G) (Y : SlackFlowColumn G → ℚ) :
      (slackLPRow G x r).1 Y = ∑ a, slackLPMatrix G x r a * Y a :=
    linear_form_dot_product _ _
  have hObj (Y : SlackFlowColumn G → ℚ) :
      slackLPObjective G Z Y = ∑ a, slackLPObjectiveVector G Z a * Y a :=
    linear_form_dot_product _ _
  have hF := (slack_lp_rows_exact G x pPlus pMinus f).mp (fun r => by
    rw [hRow]
    exact hX r)
  have hmax : ∀ qPlus qMinus g, SlackFlowLPFeasible G x qPlus qMinus g →
        (∑ v ∈ Z, (qPlus v - qMinus v)) ≤ ∑ v ∈ Z, (pPlus v - pMinus v) := by
    intro qPlus qMinus g hg
    have hRows := (slack_lp_rows_exact G x qPlus qMinus g).mpr hg
    have h := hOpt (packSlackLPPoint G qPlus qMinus g) (fun r => by
      rw [← hRow]; exact hRows r)
    rw [← hObj, ← hObj, slack_lp_objective_eval, slack_lp_objective_eval] at h
    exact h
  obtain ⟨hp, hOptP⟩ := optimal_slack_of_flow_lp_optimum G x hx Z pPlus pMinus f hF hmax
  obtain ⟨hN, ha, hpar, hfamily, hs, hcard⟩ :=
    least_slack_family_at_optimal_potential_correct G x hx (fun v => pPlus v - pMinus v) hp Z hOptP
  change _ ∧ _ ∧ _ ∧ G.slackPotential x (fun v => pPlus v - pMinus v) ∧ _ ∧ _ ∧ _
  exact ⟨hN, ha, hpar, hp, hs, hfamily, hcard⟩

private theorem unit_projection_sum {I A : Type*} [DecidableEq A]
    (S : Finset I) (embed : I → A) (hinj : Function.Injective embed)
    (select : I → Prop) [DecidablePred select] (a : A) :
    let t := (∑ i ∈ S, if select i then (LinearMap.proj (R := ℚ) (φ := fun _ => ℚ) (embed i)) else 0)
      (Pi.single a 1)
    t = 0 ∨ t = 1 := by
  classical
  intro t
  have he (i : I) :
      ((if select i then LinearMap.proj (R := ℚ) (φ := fun _ => ℚ) (embed i) else 0)
        (Pi.single a 1)) = if select i ∧ embed i = a then (1 : ℚ) else 0 := by
    by_cases hs : select i
    · rw [ite_eq_left hs, LinearMap.proj_apply]
      by_cases ht : embed i = a
      · rw [ht, Pi.single_eq_same, ite_eq_left ⟨hs, rfl⟩]
      · rw [Pi.single_eq_of_ne ht, ite_eq_right (fun h => ht h.2)]
    · rw [ite_eq_right hs, LinearMap.zero_apply, ite_eq_right (fun h => hs h.1)]
  simp only [t, LinearMap.sum_apply, he]
  by_cases hx : ∃ i ∈ S, select i ∧ embed i = a
  · obtain ⟨i, hi, hsel⟩ := hx
    right
    rw [sum_eq_single i]
    · exact ite_eq_left hsel
    · intro j hj hji
      exact ite_eq_right fun h => hji (hinj (h.2.trans hsel.2.symm))
    · exact fun h => (h hi).elim
  · left
    exact sum_eq_zero fun i hi => ite_eq_right fun h => hx ⟨i, hi, h⟩

private theorem slack_lp_price_sum_at_unit (G : Instance) (S : Shore G)
    (b : Bool) (a : SlackFlowColumn G) :
    (∑ v ∈ S, slackLPPrice G v b) (Pi.single a 1) = 0 ∨
      (∑ v ∈ S, slackLPPrice G v b) (Pi.single a 1) = 1 := by
  simpa only [slackLPPrice, ite_true] using
    unit_projection_sum S (fun v => (Sum.inl (v, b) : SlackFlowColumn G))
      (fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)) (fun _ => True) a

private theorem slack_lp_divergence_at_unit (G : Instance) (z s v : Fin G.n) (a : SlackFlowColumn G) :
    slackLPDivergence G z s v (Pi.single a 1) = -1 ∨
      slackLPDivergence G z s v (Pi.single a 1) = 0 ∨ slackLPDivergence G z s v (Pi.single a 1) = 1 := by
  have h (ends : SlackNetworkArc G → Fin G.n) :
      (∑ i, if v = ends i then slackLPFlow G z s i else 0) (Pi.single a 1) = 0 ∨
      (∑ i, if v = ends i then slackLPFlow G z s i else 0) (Pi.single a 1) = 1 :=
    unit_projection_sum univ (fun i => (Sum.inr ((z, s), i) : SlackFlowColumn G))
      (fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)) (fun i => v = ends i) a
  simp only [slackLPDivergence, LinearMap.sub_apply]
  rcases h (slackNetworkTail G s) with h₁ | h₁ <;>
    rcases h (slackNetworkHead G z) with h₂ | h₂ <;> rw [h₁, h₂] <;> norm_num

private theorem slack_lp_objective_at_unit (G : Instance) (Z : Shore G) (a : SlackFlowColumn G) :
    slackLPObjectiveVector G Z a = -1 ∨ slackLPObjectiveVector G Z a = 0 ∨
    slackLPObjectiveVector G Z a = 1 := by
  simp only [slackLPObjectiveVector, slackLPObjective, slackLPPotential, sum_sub_distrib, LinearMap.sub_apply]
  rcases slack_lp_price_sum_at_unit G Z false a with hp | hp <;>
    rcases slack_lp_price_sum_at_unit G Z true a with hn | hn <;> simp [hp, hn]

private theorem short_lp_entry {q : ℚ} (h : q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 ∨ q = 2) :
    (ratWord q).length ≤ 9 := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem slack_lp_matrix_entries_short (G : Instance) (x : Point G)
    (r : SlackFlowRow G) (a : SlackFlowColumn G) :
    (ratWord (slackLPMatrix G x r a)).length ≤ 9 := by
  apply short_lp_entry
  have hcoord (b : SlackFlowColumn G) :
      (Pi.single a 1 : SlackFlowColumn G → ℚ) b = 0 ∨ (Pi.single a 1 : SlackFlowColumn G → ℚ) b = 1 := by
    by_cases h : b = a
    · exact Or.inr (h.symm ▸ Pi.single_eq_same _ _)
    · exact Or.inl (Pi.single_eq_of_ne h _)
  rcases r with ⟨v, b⟩ | (b | ⟨p, (⟨e, b⟩ | (⟨v, b⟩ | u))⟩)
  · rcases hcoord (Sum.inl (v, b)) with h | h <;>
      norm_num [slackLPMatrix, slackLPRow, slackLPPrice, h]
  · have h : (∑ v, slackLPPotential G v) (Pi.single a 1) = -1 ∨
        (∑ v, slackLPPotential G v) (Pi.single a 1) = 0 ∨
        (∑ v, slackLPPotential G v) (Pi.single a 1) = 1 :=
      slack_lp_objective_at_unit G univ a
    cases b <;> rcases h with h | h | h <;>
      norm_num [slackLPMatrix, slackLPRow, slackLPSigned, h]
  · have hf := hcoord (.inr (p.val, e))
    cases b
    · rcases hf with h | h <;> simp [slackLPMatrix, slackLPRow, slackLPFlow, h]
    · cases e with
      | inl e => rcases hf with h | h <;> simp [slackLPMatrix, slackLPRow, slackLPFlow, h]
      | inr e =>
        obtain ⟨v, i⟩ := e
        rcases hf with h | h <;> rcases hcoord (.inl (v, i)) with hp | hp <;>
          simp [slackLPMatrix, slackLPRow, slackLPPrice, slackLPFlow, hp, h]
  · by_cases h : v = p.val.1 ∨ v = p.val.2
    · simp [slackLPMatrix, slackLPRow, h]
    · have hd := slack_lp_divergence_at_unit G p.val.1 p.val.2 v a
      cases b <;> rcases hd with hd | hd | hd <;>
        simp [slackLPMatrix, slackLPRow, slackLPSigned, h, hd]
  · cases u
    have hd := slack_lp_divergence_at_unit G p.val.1 p.val.2 p.val.2 a
    have hp := slack_lp_price_sum_at_unit G univ false a
    rcases hd with hd | hd | hd <;> rcases hp with hp | hp <;>
      norm_num [slackLPMatrix, slackLPRow, LinearMap.sub_apply, hd, hp]

private theorem slack_lp_objective_entries_short (G : Instance) (Z : Shore G) (a : SlackFlowColumn G) :
    (ratWord (slackLPObjectiveVector G Z a)).length ≤ 9 := by
  rcases slack_lp_objective_at_unit G Z a with h | h | h <;>
    exact short_lp_entry (by simp [h])

private theorem slack_lp_rhs_short (G : Instance) (x : Point G) (r : SlackFlowRow G) :
    (ratWord (slackLPRow G x r).2).length ≤ (pointWord x).length + 9 := by
  have hzero : (ratWord (0 : ℚ)).length ≤ (pointWord x).length + 9 :=
    (show (ratWord (0 : ℚ)).length ≤ 9 by decide).trans (Nat.le_add_left _ _)
  have htwo : (ratWord (2 : ℚ)).length ≤ (pointWord x).length + 9 :=
    (show (ratWord (2 : ℚ)).length ≤ 9 by decide).trans (Nat.le_add_left _ _)
  have hb (a : Arc G) (s : Fin G.n) :
      (ratWord (-rootedArcPoint G x s a)).length ≤ (pointWord x).length + 9 := by
    unfold rootedArcPoint
    split
    · simpa only [neg_zero] using hzero
    · obtain ⟨e, i⟩ := a
      cases e with
      | inl e =>
        exact (show (ratWord (-1 : ℚ)).length ≤ 9 by decide).trans (Nat.le_add_left _ _)
      | inr e =>
        change (ratWord (-x e)).length ≤ (pointWord x).length + 9
        have hlen : (ratWord (-x e)).length = (ratWord (x e)).length := by
          rw [rat_word_length, rat_word_length, Rat.num_neg_eq_neg_num, Int.natAbs_neg, Rat.den_neg_eq_den]
        rw [hlen]
        have hm : x e ∈ List.ofFn x := List.mem_ofFn.mpr ⟨e, rfl⟩
        have hi (l : List ℚ) (q : ℚ) (h : q ∈ l) : (ratWord q).length ≤ (l.flatMap ratWord).length := by
          induction l with
          | nil => simp at h
          | cons a l ih =>
            rw [List.flatMap_cons, List.length_append]
            rcases List.mem_cons.mp h with rfl | ht
            · exact Nat.le_add_right _ _
            · exact (ih ht).trans (Nat.le_add_left _ _)
        exact (hi _ _ hm).trans (Nat.le_add_right _ _)
  rcases r with ⟨v, b⟩ | (b | ⟨p, (⟨a, b⟩ | (⟨v, b⟩ | u))⟩)
  · exact hzero
  · exact hzero
  · cases b
    · exact hzero
    · cases a with
      | inl a => exact hb a p.val.2
      | inr a => exact hzero
  · by_cases hv : v = p.val.1 ∨ v = p.val.2 <;> simpa only [slackLPRow, hv, ite_true, ite_false] using hzero
  · exact htwo

/-- The explicit program uses polynomially many rows and columns. Its
matrix and objective have constant-size entries, and each right-hand side
is bounded by the length of the encoded guide plus a constant. -/
private theorem slack_lp_encoding_bounds (G : Instance) (x : Point G) (Z : Shore G) :
    let n := G.n
    let e := 2 * (G.f + G.m + n)
    Fintype.card (SlackFlowColumn G) = 2 * n + n ^ 2 * e ∧
      Fintype.card (SlackFlowRow G) ≤ 2 * n + 2 + n ^ 2 * (2 * e + 2 * n + 1) ∧
      (∀ r a, (ratWord (slackLPMatrix G x r a)).length ≤ 9) ∧
      (∀ a, (ratWord (slackLPObjectiveVector G Z a)).length ≤ 9) ∧
      ∀ r, (ratWord (slackLPRow G x r).2).length ≤ (pointWord x).length + 9 :=
  ⟨(slack_lp_dimensions G).1, (slack_lp_dimensions G).2,
    slack_lp_matrix_entries_short G x, slack_lp_objective_entries_short G Z, slack_lp_rhs_short G x⟩

private def slackLPBoxUpper (G : Instance) : ℚ := (G.f : ℚ) + G.m + 1

private theorem slack_potential_coord_bounds (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (p : Fin G.n → ℚ) (hp : G.slackPotential x p) (v : Fin G.n) :
    p v ≤ slackLPBoxUpper G ∧ -p v ≤ slackLPBoxUpper G := by
  have hA : p v ≤ G.cutSlack x {v} := by simpa only [sum_singleton] using hp.2 {v}
  have hSum : (∑ w ∈ univ \ {v}, p w) = -p v := by
    have h := sum_sdiff (f := p) (subset_univ ({v} : Shore G))
    simp only [sum_singleton, hp.1] at h
    linarith only [h]
  have hB := hp.2 (univ \ {v})
  rw [hSum] at hB
  have h₁ := hA.trans (upper_bound_on_cut_slack G x hx {v})
  have h₂ := hB.trans (upper_bound_on_cut_slack G x hx (univ \ {v}))
  unfold slackLPBoxUpper
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- Each feasible potential admits a lift into the bounded version of the
explicit LP. Unused diagonal flows can be set to zero. -/
private theorem slack_matrix_feasible_box_lift_split (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (p : Fin G.n → ℚ) (hp : G.slackPotential x p) :
    ∃ X : SlackFlowColumn G → ℚ,
      (∀ r, (slackLPRow G x r).2 ≤ ∑ a, slackLPMatrix G x r a * X a) ∧
      (∀ a, 0 ≤ X a ∧ X a ≤ slackLPBoxUpper G) ∧
      ∀ v, X (.inl (v, false)) = max 0 (p v) ∧ X (.inl (v, true)) = max 0 (-p v) := by
  let pPlus (v : Fin G.n) := max 0 (p v)
  let pMinus (v : Fin G.n) := max 0 (-p v)
  have he : (fun v => pPlus v - pMinus v) = p := funext fun v => positive_minus_negative (p v)
  have hpnonneg (v : Fin G.n) : 0 ≤ pPlus v ∧ 0 ≤ pMinus v := ⟨le_max_left _ _, le_max_left _ _⟩
  have hub1 : (1 : ℚ) ≤ slackLPBoxUpper G := by
    have h₁ : (0 : ℚ) ≤ G.f := Nat.cast_nonneg _
    have h₂ : (0 : ℚ) ≤ G.m := Nat.cast_nonneg _
    unfold slackLPBoxUpper
    linarith only [h₁, h₂]
  have hub := zero_le_one.trans hub1
  have hpb (v : Fin G.n) : pPlus v ≤ slackLPBoxUpper G ∧ pMinus v ≤ slackLPBoxUpper G := by
    obtain ⟨hv, hv'⟩ := slack_potential_coord_bounds G x hx p hp v
    exact ⟨max_le hub hv, max_le hub hv'⟩
  obtain ⟨g, hg⟩ := (slack_flow_lp_projection G x hx pPlus pMinus hpnonneg).mp (he.symm ▸ hp)
  let f (z s : Fin G.n) := if s = z then fun _ => 0 else g z s
  have hf : SlackFlowLPFeasible G x pPlus pMinus f := by
    refine ⟨hg.1, hg.2.1, fun z s hne => ?_⟩
    simpa only [f, ite_eq_right hne] using hg.2.2 z s hne
  let X := packSlackLPPoint G pPlus pMinus f
  refine ⟨X, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
  · intro r
    have hrow := (slack_lp_rows_exact G x pPlus pMinus f).mpr hf r
    rw [linear_form_dot_product] at hrow
    exact hrow
  · intro a
    rcases a with ⟨v, b⟩ | ⟨⟨z, s⟩, a⟩
    · cases b
      · exact ⟨(hpnonneg v).1, (hpb v).1⟩
      · exact ⟨(hpnonneg v).2, (hpb v).2⟩
    · change 0 ≤ f z s a ∧ f z s a ≤ slackLPBoxUpper G
      by_cases h : s = z
      · simp [f, h, hub]
      · obtain ⟨hn, hb⟩ := (hf.2.2 z s h).1.1 a
        refine ⟨hn, hb.trans ?_⟩
        rcases a with a | ⟨v, b⟩
        · exact (rootedArcPoint_boxes G x hx s a).2.trans hub1
        · cases b
          · exact (hpb v).1
          · exact (hpb v).2

private theorem slack_matrix_feasible_box_lift (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (p : Fin G.n → ℚ) (hp : G.slackPotential x p) :
    ∃ X : SlackFlowColumn G → ℚ,
      (∀ r, (slackLPRow G x r).2 ≤ ∑ a, slackLPMatrix G x r a * X a) ∧
      (∀ a, 0 ≤ X a ∧ X a ≤ slackLPBoxUpper G) ∧
      ∀ v, X (.inl (v, false)) - X (.inl (v, true)) = p v := by
  obtain ⟨X, hRows, hBox, hSplit⟩ := slack_matrix_feasible_box_lift_split G x hx p hp
  refine ⟨X, hRows, hBox, fun v => ?_⟩
  rw [(hSplit v).1, (hSplit v).2]
  exact positive_minus_negative (p v)

private theorem slack_lp_dot_objective_eq (G : Instance) (Z : Shore G) (X : SlackFlowColumn G → ℚ) :
    (∑ a, slackLPObjectiveVector G Z a * X a) =
      ∑ v ∈ Z, (X (.inl (v, false)) - X (.inl (v, true))) := by
  simp only [slackLPObjectiveVector]
  rw [← linear_form_dot_product (slackLPObjective G Z) X]
  simp only [slackLPObjective, slackLPPotential, slackLPPrice, LinearMap.sum_apply,
    LinearMap.sub_apply, LinearMap.proj_apply]

/-- The boxed program always has a rational optimum on an ordinary feasible guide. -/
private theorem boxed_slack_lp_optimum_exists (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (Z : Shore G) :
    ∃ X : SlackFlowColumn G → ℚ,
      (∀ r, (slackLPRow G x r).2 ≤ ∑ a, slackLPMatrix G x r a * X a) ∧
      (∀ a, 0 ≤ X a ∧ X a ≤ slackLPBoxUpper G) ∧
      (∑ a, slackLPObjectiveVector G Z a * X a) = G.leastSlack x Z := by
  obtain ⟨_, _, ⟨p, hp, hpval⟩, _⟩ := leastSlack_min_max G x hx Z
  obtain ⟨X, hX, hBox, he⟩ := slack_matrix_feasible_box_lift G x hx p hp
  exact ⟨X, hX, hBox, by rwa [slack_lp_dot_objective_eq, show
    (∑ v ∈ Z, (X (.inl (v, false)) - X (.inl (v, true)))) = ∑ v ∈ Z, p v
    from sum_congr rfl (fun v _ => he v)]⟩

/-- Optimizing with the additional box inequalities suffices. Every
unboxed feasible objective value has a bounded representative. -/
private theorem least_slack_from_boxed_matrix_lp_optimum (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (Z : Shore G) (X : SlackFlowColumn G → ℚ)
    (hX : ∀ r, (slackLPRow G x r).2 ≤ ∑ a, slackLPMatrix G x r a * X a)
    (hOpt : ∀ Y : SlackFlowColumn G → ℚ,
      (∀ r, (slackLPRow G x r).2 ≤ ∑ a, slackLPMatrix G x r a * Y a) →
      (∀ a, 0 ≤ Y a ∧ Y a ≤ slackLPBoxUpper G) →
      (∑ a, slackLPObjectiveVector G Z a * Y a) ≤ ∑ a, slackLPObjectiveVector G Z a * X a) :
    let p (v : Fin G.n) := X (.inl (v, false)) - X (.inl (v, true))
    let D := leastSlackFamilyAtOptimalPotential G x p Z
    D.Nodup ∧ G.admissibleFamily D.toFinset ∧ G.sameCutParity D.toFinset Z ∧
      G.slackPotential x p ∧ (∑ v ∈ Z, p v) = G.leastSlack x Z ∧
      G.familySlack x D.toFinset = G.leastSlack x Z ∧ D.toFinset.card ≤ Z.card * (univ \ Z).card := by
  apply least_slack_from_matrix_lp_optimum G x hx Z X hX
  intro Y hY
  obtain ⟨qPlus, qMinus, f, rfl⟩ := unpack_slack_lp_point G Y
  have hRows := (slack_lp_rows_exact G x qPlus qMinus f).mp (fun r => by
    rw [linear_form_dot_product]
    exact hY r)
  have hq := (slack_flow_lp_projection G x hx qPlus qMinus hRows.1).mpr ⟨f, hRows⟩
  obtain ⟨W, hW, hB, he⟩ := slack_matrix_feasible_box_lift G x hx _ hq
  have h := hOpt W hW hB
  rw [slack_lp_dot_objective_eq] at h ⊢
  simpa only [he, packSlackLPPoint, Bool.false_eq_true, ite_false, ite_true] using h

private abbrev BoxedSlackRow (G : Instance) := SlackFlowRow G ⊕ (SlackFlowColumn G × Bool)

private def boxedSlackLPMatrix (G : Instance) (x : Point G) : BoxedSlackRow G → SlackFlowColumn G → ℚ
  | .inl r, a => slackLPMatrix G x r a
  | .inr (a, b), i => if a = i then (if b then -1 else 1) else 0

private def boxedSlackLPRhs (G : Instance) (x : Point G) : BoxedSlackRow G → ℚ
  | .inl r => (slackLPRow G x r).2
  | .inr (_, b) => if b then -slackLPBoxUpper G else 0

private theorem boxed_slack_lp_rows_exact (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ) :
    (∀ r, boxedSlackLPRhs G x r ≤ ∑ a, boxedSlackLPMatrix G x r a * X a) ↔
      (∀ r, (slackLPRow G x r).2 ≤ ∑ a, slackLPMatrix G x r a * X a) ∧
        (∀ a, 0 ≤ X a ∧ X a ≤ slackLPBoxUpper G) := by
  have hd (a : SlackFlowColumn G) (b : Bool) :
      (∑ i, boxedSlackLPMatrix G x (.inr (a, b)) i * X i) = if b then -X a else X a := by
    rw [sum_eq_single a]
    · cases b <;> simp [boxedSlackLPMatrix]
    · intro i _ h
      rw [boxedSlackLPMatrix, ite_eq_right h.symm, zero_mul]
    · simp
  constructor
  · intro h
    refine ⟨fun r => h (.inl r), fun a => ?_⟩
    have hl := h (.inr (a, false))
    have hu := h (.inr (a, true))
    rw [hd] at hl hu
    exact ⟨hl, neg_le_neg_iff.mp hu⟩
  · rintro ⟨h, hbox⟩ (r | ⟨a, b⟩)
    · exact h r
    · rw [hd]
      cases b
      · exact (hbox a).1
      · exact neg_le_neg (hbox a).2

private theorem least_slack_from_explicit_boxed_lp_optimum (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (Z : Shore G) (X : SlackFlowColumn G → ℚ)
    (hX : ∀ r, boxedSlackLPRhs G x r ≤ ∑ a, boxedSlackLPMatrix G x r a * X a)
    (hOpt : ∀ Y : SlackFlowColumn G → ℚ,
      (∀ r, boxedSlackLPRhs G x r ≤ ∑ a, boxedSlackLPMatrix G x r a * Y a) →
      (∑ a, slackLPObjectiveVector G Z a * Y a) ≤ ∑ a, slackLPObjectiveVector G Z a * X a) :
    let p (v : Fin G.n) := X (.inl (v, false)) - X (.inl (v, true))
    let D := leastSlackFamilyAtOptimalPotential G x p Z
    D.Nodup ∧ G.admissibleFamily D.toFinset ∧ G.sameCutParity D.toFinset Z ∧
      G.slackPotential x p ∧ (∑ v ∈ Z, p v) = G.leastSlack x Z ∧
      G.familySlack x D.toFinset = G.leastSlack x Z ∧ D.toFinset.card ≤ Z.card * (univ \ Z).card := by
  refine least_slack_from_boxed_matrix_lp_optimum G x hx Z X
    ((boxed_slack_lp_rows_exact G x X).mp hX).1 ?_
  intro Y hY hBox
  exact hOpt Y ((boxed_slack_lp_rows_exact G x Y).mpr ⟨hY, hBox⟩)

private theorem boxed_slack_lp_matrix_entries_short (G : Instance) (x : Point G)
    (r : BoxedSlackRow G) (a : SlackFlowColumn G) :
    (ratWord (boxedSlackLPMatrix G x r a)).length ≤ 9 := by
  rcases r with r | ⟨i, b⟩
  · exact slack_lp_matrix_entries_short G x r a
  · by_cases h : i = a
    · cases b <;> simp only [boxedSlackLPMatrix, h, ite_true, Bool.false_eq_true, ite_false] <;> decide
    · simp only [boxedSlackLPMatrix, h, ite_false]
      decide

private theorem boxed_slack_lp_row_count (G : Instance) :
    Fintype.card (BoxedSlackRow G) = Fintype.card (SlackFlowRow G) + 2 * Fintype.card (SlackFlowColumn G) := by
  simp [BoxedSlackRow, Fintype.card_sum, Fintype.card_prod, Nat.mul_comm]

private theorem boxed_slack_lp_rhs_short (G : Instance) (x : Point G) (r : BoxedSlackRow G) :
    (ratWord (boxedSlackLPRhs G x r)).length ≤
      (pointWord x).length + 2 * (G.f + G.m + 1).size + 9 := by
  rcases r with r | ⟨i, b⟩
  · have h := slack_lp_rhs_short G x r
    change (ratWord (slackLPRow G x r).2).length ≤ _
    omega
  · cases b
    · have h : (ratWord (0 : ℚ)).length ≤ 9 := by decide
      change (ratWord (0 : ℚ)).length ≤ _
      omega
    · let N := G.f + G.m + 1
      have he : -slackLPBoxUpper G = (((N : ℤ) * -1 : ℤ) : ℚ) := by
        simp [slackLPBoxUpper, N, Nat.cast_add]
      change (ratWord (-slackLPBoxUpper G)).length ≤ _
      rw [he, rat_word_length, Rat.den_intCast, Rat.num_intCast, Int.natAbs_mul,
        Int.natAbs_natCast]
      change 2 * (N * 1).size + 2 * (1 : ℕ).size + 3 ≤ _
      rw [Nat.mul_one, show (1 : ℕ).size = 1 by decide]
      change _ ≤ (pointWord x).length + 2 * N.size + 9
      omega

/-- Dimensions and entry sizes for the bounded matrix given to an LP solver. -/
private theorem boxed_slack_lp_encoding_bounds (G : Instance) (x : Point G) (Z : Shore G) :
    let n := G.n
    let e := 2 * (G.f + G.m + n)
    Fintype.card (SlackFlowColumn G) = 2 * n + n ^ 2 * e ∧
      Fintype.card (BoxedSlackRow G) ≤
        2 * n + 2 + n ^ 2 * (2 * e + 2 * n + 1) + 2 * (2 * n + n ^ 2 * e) ∧
      (∀ r a, (ratWord (boxedSlackLPMatrix G x r a)).length ≤ 9) ∧
      (∀ a, (ratWord (slackLPObjectiveVector G Z a)).length ≤ 9) ∧
      ∀ r, (ratWord (boxedSlackLPRhs G x r)).length ≤
        (pointWord x).length + 2 * (G.f + G.m + 1).size + 9 := by
  intro n e
  obtain ⟨hc, hr, _, ho, _⟩ := slack_lp_encoding_bounds G x Z
  refine ⟨hc, ?_, boxed_slack_lp_matrix_entries_short G x, ho, boxed_slack_lp_rhs_short G x⟩
  rw [boxed_slack_lp_row_count G, hc]
  exact Nat.add_le_add_right hr _

end BoundedWeights.ExactLP
