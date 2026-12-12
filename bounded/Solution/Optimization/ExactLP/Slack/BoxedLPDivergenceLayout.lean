module

public import Solution.Optimization.ExactLP.Slack.BoxedLPPairArcFields
import all Solution.Optimization.ExactLP.Slack.BoxedLPPairArcFields
import Solution.Optimization.ExactLP.Imports

/-! # Column layout for the pair divergence constraints -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private theorem slack_lp_divergence_computes_column_flow (G : Instance) (z s v : Fin G.n)
    (X : SlackFlowColumn G → ℚ) :
    slackLPDivergence G z s v X =
      flowDivergence (slackNetworkTail G s) (slackNetworkHead G z) (fun a => X (.inr ((z, s), a))) v := by
  obtain ⟨pPlus, pMinus, flow, rfl⟩ := unpack_slack_lp_point G X
  exact slack_lp_divergence_eval G pPlus pMinus flow z s v

private theorem slack_lp_divergence_on_potential (G : Instance) (z s v : Fin G.n) (a : Fin G.n × Bool) :
    slackLPDivergence G z s v (Pi.single (.inl a) 1) = 0 := by
  have h (e : SlackNetworkArc G) :
      (Pi.single (.inl a) 1 : SlackFlowColumn G → ℚ) (.inr ((z, s), e)) = 0 :=
    Pi.single_eq_of_ne Sum.inr_ne_inl _
  simp only [slack_lp_divergence_computes_column_flow, flowDivergence, h, ite_self, sum_const_zero, sub_self]

private theorem slack_lp_divergence_on_flow (G : Instance) (z s v : Fin G.n)
    (pair : Fin G.n × Fin G.n) (a : SlackNetworkArc G) :
    slackLPDivergence G z s v (Pi.single (.inr (pair, a)) 1) =
      if (z, s) = pair then
        (if v = slackNetworkTail G s a then 1 else 0) - (if v = slackNetworkHead G z a then 1 else 0)
      else 0 := by
  have h (ends : SlackNetworkArc G → Fin G.n) :
      (∑ e, if v = ends e then (Pi.single (.inr (pair, a)) 1 : SlackFlowColumn G → ℚ) (.inr ((z, s), e)) else 0) =
        if (z, s) = pair then (if v = ends a then 1 else 0) else 0 := by
    rw [sum_eq_single a]
    · by_cases hp : (z, s) = pair <;> simp [hp]
    · intro e _ hne
      simp [hne]
    · simp
  simp only [slack_lp_divergence_computes_column_flow, flowDivergence, h]
  by_cases hp : (z, s) = pair <;> simp only [hp, ite_true, ite_false, sub_self]

private def slackPairOrdinal {G : Instance} (p : SlackFlowPair G) : ℕ := p.val.1.val * G.n + p.val.2.val

private theorem slack_pair_ordinal_lt (G : Instance) (p : SlackFlowPair G) :
    slackPairOrdinal p < G.n * G.n := by
  have h := Nat.mul_le_mul_right G.n (Nat.succ_le_iff.mpr p.val.1.isLt)
  rw [Nat.succ_mul] at h
  have hs := p.val.2.isLt
  simp only [slackPairOrdinal]
  omega

private def slackPairFlowBefore {G : Instance} (p : SlackFlowPair G) : ℕ :=
  slackPairOrdinal p * (slackFlowArcOrder G).length

private def slackPairFlowAfter {G : Instance} (p : SlackFlowPair G) : ℕ :=
  (G.n * G.n - (slackPairOrdinal p + 1)) * (slackFlowArcOrder G).length

private noncomputable def pairFlowPaddingMachine : PolyMachine :=
  let dims := takeFramePayloadMachine
  let fullOffset := composePolyMachines stripPrefixMachine slackPairFlowBaseMachine
  let vertices := composePolyMachines dims keepFrameContextMachine
  let paid := composePolyMachines dims (composePolyMachines takeFramePayloadMachine takeFramePayloadMachine)
  let paidOffset := unarySumMachine paid (mapWordMachine (fun _ => []) (unaryNatWord 2))
  let prefixWidth := unarySumMachine paidOffset (unarySumMachine vertices vertices)
  let before := composePolyMachines (pairOutputMachine prefixWidth fullOffset) trimSuffixMachine
  let arcCount := composePolyMachines dims unaryFlowArcCountMachine
  let throughPair := unarySumMachine before arcCount
  let allFlows := composePolyMachines dims slackFlowColumnCountMachine
  let after := composePolyMachines (pairOutputMachine throughPair allFlows) trimSuffixMachine
  pairOutputMachine before after

private theorem pair_flow_padding_machine_computes (G : Instance) (p : SlackFlowPair G) :
    pairFlowPaddingMachine.computes (slackContextWord (slackLPPairIndex G p) (slackUnaryDimensionsWord G.n G.f G.m))
      (slackContextWord (unaryNatWord (slackPairFlowBefore p)) (unaryNatWord (slackPairFlowAfter p))) := by
  let dims := slackUnaryDimensionsWord G.n G.f G.m
  let coords := slackLPPairIndex G p
  let prefixWidth := G.m + 2 + (G.n + G.n)
  let before := slackPairFlowBefore p
  let after := slackPairFlowAfter p
  let arcs := (slackFlowArcOrder G).length
  have hDims := take_frame_payload_computes coords dims
  have hVertices := compose_poly_machines_computes _ _ _ _ _ hDims
    (keep_frame_context_machine_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))
  have hPaid := compose_poly_machines_computes _ _ _ _ _ hDims
    (compose_poly_machines_computes _ _ _ _ _
      (take_frame_payload_computes (unaryNatWord G.n) (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m)))
      (take_frame_payload_computes (unaryNatWord G.f) (unaryNatWord G.m)))
  have hPrefix := unary_sum_machine_computes
    (unary_sum_machine_computes hPaid (constant_word_machine_computes (slackContextWord coords dims) (unaryNatWord 2)))
    (unary_sum_machine_computes hVertices hVertices)
  have hFull := compose_poly_machines_computes _ _ _ _ _ (strip_prefix_machine_computes coords dims)
    (slack_pair_flow_base_machine_computes _ _ _ _ _ p.val.1.isLt p.val.2.isLt)
  have hOffset : slackPairFlowBase G.n G.f G.m p.val.1.val p.val.2.val = before + prefixWidth := by
    simp only [before, prefixWidth, slackPairFlowBefore, slackPairOrdinal, slackPairFlowBase, slack_flow_arc_order_length, two_mul G.n]
    omega
  rw [hOffset, ← unary_nat_word_append] at hFull
  have hBefore := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hPrefix hFull)
    (trim_suffix_machine_computes (unaryNatWord prefixWidth) (unaryNatWord before) (unaryNatWord prefixWidth) rfl)
  have hArcCount := unary_flow_arc_count_machine_computes G.n G.f G.m
  rw [← slack_flow_arc_order_length G] at hArcCount
  have hThrough := unary_sum_machine_computes hBefore (compose_poly_machines_computes _ _ _ _ _ hDims hArcCount)
  have hTotal := compose_poly_machines_computes _ _ _ _ _ hDims (slack_flow_column_count_machine_computes G)
  have hLength : (G.n * G.n) * arcs = after + (before + arcs) := by
    have h := Nat.sub_add_cancel (show slackPairOrdinal p + 1 ≤ G.n * G.n from slack_pair_ordinal_lt G p)
    have hMul := congrArg (· * arcs) h
    simpa only [after, before, slackPairFlowAfter, slackPairFlowBefore, arcs, Nat.add_mul, Nat.one_mul] using hMul.symm
  rw [hLength, ← unary_nat_word_append] at hTotal
  have hAfter := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hThrough hTotal)
    (trim_suffix_machine_computes (unaryNatWord (before + arcs)) (unaryNatWord after) (unaryNatWord (before + arcs)) rfl)
  exact pair_output_machine_computes _ _ _ _ _ hBefore hAfter

private theorem slack_lp_pair_flow_columns_split (G : Instance) (p : SlackFlowPair G) :
    ∃ before after : List ((Fin G.n × Fin G.n) × SlackNetworkArc G),
      before.length = slackPairFlowBefore p ∧ after.length = slackPairFlowAfter p ∧
      (∀ c ∈ before, c.1 ≠ p.val) ∧ (∀ c ∈ after, c.1 ≠ p.val) ∧
      slackLPColumnOrder G = (slackPotentialColumns G).map Sum.inl ++
        before.map Sum.inr ++ ((slackFlowArcOrder G).map (fun a => Sum.inr (p.val, a))) ++ after.map Sum.inr := by
  let pairs := listCartesian (List.finRange G.n) (List.finRange G.n)
  let rank := slackPairOrdinal p
  let arcs := slackFlowArcOrder G
  let pre := pairs.take rank
  let post := pairs.drop (rank + 1)
  have hPairs : pairs.length = G.n * G.n := by
    simp only [pairs, list_cartesian_length, List.length_finRange]
  have hRank : rank < pairs.length := hPairs ▸ slack_pair_ordinal_lt G p
  have hGet : pairs[rank]? = some p.val := by
    have h := list_cartesian_get_some (List.finRange G.n) (List.finRange G.n) p.val.1.val p.val.2.val
      (finite_range_get_some p.val.1) (finite_range_get_some p.val.2)
    simpa only [List.length_finRange, rank, slackPairOrdinal, pairs] using h
  have hPair := (List.getElem?_eq_some_iff.mp hGet).2
  have hSplit : pre ++ p.val :: post = pairs := by
    have h := List.take_append_drop rank pairs
    rw [List.drop_eq_getElem_cons hRank, hPair] at h
    exact h
  have hUnique : (pre ++ p.val :: post).Nodup := by
    rw [hSplit]
    exact (List.nodup_finRange G.n).product (List.nodup_finRange G.n)
  have hPre : p.val ∉ pre := fun hm =>
    (List.nodup_append.mp hUnique).2.2 _ hm _ (List.mem_cons_self) rfl
  have hPost : p.val ∉ post := (List.nodup_cons.mp (List.nodup_append.mp hUnique).2.1).1
  refine ⟨listCartesian pre arcs, listCartesian post arcs, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [list_cartesian_length, pre, List.length_take, min_eq_left hRank.le, slackPairFlowBefore, rank, arcs]
  · simp only [list_cartesian_length, post, List.length_drop, hPairs, slackPairFlowAfter, rank, arcs]
  · intro c hc h
    exact hPre (h ▸ (List.mem_product.mp hc).1)
  · intro c hc h
    exact hPost (h ▸ (List.mem_product.mp hc).1)
  rw [slack_column_order_eq]
  change (slackPotentialColumns G).map Sum.inl ++ (listCartesian pairs arcs).map Sum.inr = _
  rw [← hSplit]
  simp only [listCartesian, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_map, List.append_assoc]
  rfl

private theorem slack_pair_matrix_columns (G : Instance) (p : SlackFlowPair G) (coef : SlackFlowColumn G → ℚ)
    (potential : (Fin G.n × Bool) → ℚ) (flow : SlackNetworkArc G → ℚ)
    (hPotential : ∀ a, coef (.inl a) = potential a) (hFlow : ∀ a, coef (.inr (p.val, a)) = flow a)
    (hOther : ∀ a : (Fin G.n × Fin G.n) × SlackNetworkArc G, a.1 ≠ p.val → coef (.inr a) = 0) :
    (slackLPColumnOrder G).map coef =
      (slackPotentialColumns G).map potential ++ List.replicate (slackPairFlowBefore p) 0 ++
        (slackFlowArcOrder G).map flow ++ List.replicate (slackPairFlowAfter p) 0 := by
  obtain ⟨before, after, hBeforeLen, hAfterLen, hBefore, hAfter, hCols⟩ := slack_lp_pair_flow_columns_split G p
  have hZero (xs : List ((Fin G.n × Fin G.n) × SlackNetworkArc G)) (h : ∀ a ∈ xs, a.1 ≠ p.val) :
      xs.map (coef ∘ Sum.inr) = List.replicate xs.length 0 := by
    rw [← List.map_const']
    exact List.map_congr_left fun a ha => hOther a (h a ha)
  simp only [hCols, List.map_append, List.map_map, Function.comp_def, hPotential, hFlow]
  rw [show before.map (fun a => coef (.inr a)) = _ from hZero before hBefore, hBeforeLen,
    show after.map (fun a => coef (.inr a)) = _ from hZero after hAfter, hAfterLen]

private def slackConservationRow (G : Instance) (p : SlackFlowPair G) (v : Fin G.n) (sign : Bool) :
    BoxedSlackRow G := .inl (.inr (.inr (p, .inr (.inl (v, sign)))))

private def slackSourceValueRow (G : Instance) (p : SlackFlowPair G) : BoxedSlackRow G :=
  .inl (.inr (.inr (p, .inr (.inr ()))))

private def pairDivergencePrice {n : ℕ} (source : Bool) (a : Fin n × Bool) : ℚ :=
  if source && !a.2 then -1 else 0

private def pairDivergenceArcCoefficient (G : Instance) (p : SlackFlowPair G) (v : Fin G.n) (sign : Bool)
    (a : SlackNetworkArc G) : ℚ :=
  signedBalanceCoefficient sign
    ((if v = slackNetworkTail G p.val.2 a then 1 else 0) -
      (if v = slackNetworkHead G p.val.1 a then 1 else 0))

private def pairDivergenceCoefficients (G : Instance) (p : SlackFlowPair G) (v : Fin G.n) (sign source : Bool) : List ℚ :=
  (slackPotentialColumns G).map (pairDivergencePrice source) ++ List.replicate (slackPairFlowBefore p) 0 ++
    (slackFlowArcOrder G).map (pairDivergenceArcCoefficient G p v sign) ++ List.replicate (slackPairFlowAfter p) 0

private def pairDivergenceRowWord (G : Instance) (p : SlackFlowPair G) (v : Fin G.n) (sign source : Bool) : Word :=
  encodeListedLPRow (if source then 2 else 0, pairDivergenceCoefficients G p v sign source)

private def zeroConservationRowWord (G : Instance) : Word :=
  encodeListedLPRow (0, List.replicate (slackLPColumnOrder G).length 0)

private theorem signed_divergence_eval (G : Instance) (p : SlackFlowPair G) (v : Fin G.n) (sign : Bool)
    (c : SlackFlowColumn G) :
    slackLPSigned G sign (slackLPDivergence G p.val.1 p.val.2 v) (Pi.single c 1) =
      signedBalanceCoefficient sign (slackLPDivergence G p.val.1 p.val.2 v (Pi.single c 1)) := by
  cases sign <;> simp only [slackLPSigned, signedBalanceCoefficient, ite_true, Bool.false_eq_true, ite_false,
    LinearMap.neg_apply]

private theorem boxed_conservation_row_word (G : Instance) (x : Point G) (p : SlackFlowPair G) (v : Fin G.n) (sign : Bool) :
    boxedSlackRowWord G x (slackConservationRow G p v sign) =
      if v = p.val.1 ∨ v = p.val.2 then zeroConservationRowWord G else pairDivergenceRowWord G p v sign false := by
  let c := slackConservationRow G p v sign
  by_cases h : v = p.val.1 ∨ v = p.val.2
  · change encodeListedLPRow (boxedSlackLPRhs G x c, (slackLPColumnOrder G).map (boxedSlackLPMatrix G x c)) = _
    have hZero (a : SlackFlowColumn G) : boxedSlackLPMatrix G x c a = 0 := by
      simp only [c, slackConservationRow, boxedSlackLPMatrix, slackLPMatrix, slackLPRow, h, ite_true, LinearMap.zero_apply]
    have hMap : (slackLPColumnOrder G).map (boxedSlackLPMatrix G x c) = List.replicate (slackLPColumnOrder G).length 0 := by
      rw [← List.map_const']
      exact List.map_congr_left (fun a _ => hZero a)
    rw [hMap]
    simp only [h, ite_true, zeroConservationRowWord, c, boxedSlackLPRhs, slackConservationRow, slackLPRow]
  · have hCoef (a : SlackFlowColumn G) : boxedSlackLPMatrix G x c a =
        signedBalanceCoefficient sign (slackLPDivergence G p.val.1 p.val.2 v (Pi.single a 1)) := by
      simp only [c, slackConservationRow, boxedSlackLPMatrix, slackLPMatrix, slackLPRow, h, ite_false,
        signed_divergence_eval]
    have hSign : signedBalanceCoefficient sign 0 = 0 := by cases sign <;> simp [signedBalanceCoefficient]
    have hColumns := slack_pair_matrix_columns G p (boxedSlackLPMatrix G x c) (pairDivergencePrice false)
      (pairDivergenceArcCoefficient G p v sign)
      (fun a => by rw [hCoef, slack_lp_divergence_on_potential, hSign]; rfl)
      (fun a => by rw [hCoef, slack_lp_divergence_on_flow, ite_eq_left rfl]; rfl)
      (fun a ha => by
        rw [hCoef, slack_lp_divergence_on_flow, ite_eq_right (Ne.symm ha), hSign])
    change encodeListedLPRow (boxedSlackLPRhs G x c, (slackLPColumnOrder G).map (boxedSlackLPMatrix G x c)) = _
    rw [hColumns]
    simp only [h, ite_false, pairDivergenceRowWord, pairDivergenceCoefficients,
      c, boxedSlackLPRhs, slackConservationRow, slackLPRow, Bool.false_eq_true]

private theorem source_price_sum_on_potential (G : Instance) (w : Fin G.n) (sign : Bool) :
    (∑ v, slackLPPrice G v false) (Pi.single (.inl (w, sign)) 1) = if sign then 0 else 1 := by
  cases sign <;> simp [slackLPPrice, LinearMap.sum_apply, Pi.single_apply]

private theorem source_price_sum_on_flow (G : Instance) (c : (Fin G.n × Fin G.n) × SlackNetworkArc G) :
    (∑ v, slackLPPrice G v false) (Pi.single (.inr c) 1) = 0 := by
  simp [slackLPPrice, LinearMap.sum_apply]

private theorem boxed_source_value_row_word (G : Instance) (x : Point G) (p : SlackFlowPair G) :
    boxedSlackRowWord G x (slackSourceValueRow G p) = pairDivergenceRowWord G p p.val.2 false true := by
  let row := slackSourceValueRow G p
  have hCoef (a : SlackFlowColumn G) : boxedSlackLPMatrix G x row a =
      slackLPDivergence G p.val.1 p.val.2 p.val.2 (Pi.single a 1) -
        (∑ v, slackLPPrice G v false) (Pi.single a 1) := by
    simp only [row, slackSourceValueRow, boxedSlackLPMatrix, slackLPMatrix, slackLPRow, LinearMap.sub_apply]
  have hColumns := slack_pair_matrix_columns G p (boxedSlackLPMatrix G x row) (pairDivergencePrice true)
    (pairDivergenceArcCoefficient G p p.val.2 false)
    (fun a => by
      obtain ⟨v, sign⟩ := a
      rw [hCoef, slack_lp_divergence_on_potential, source_price_sum_on_potential]
      cases sign <;> simp [pairDivergencePrice])
    (fun a => by
      rw [hCoef, slack_lp_divergence_on_flow, ite_eq_left rfl, source_price_sum_on_flow, sub_zero]
      rfl)
    (fun a ha => by
      obtain ⟨pair, arc⟩ := a
      rw [hCoef, slack_lp_divergence_on_flow, ite_eq_right (Ne.symm ha), source_price_sum_on_flow, sub_zero])
  simp only [boxedSlackRowWord, pairDivergenceRowWord, pairDivergenceCoefficients, ite_true]
  rw [hColumns]
  rfl

end BoundedWeights.ExactLP
