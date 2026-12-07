module

public import Solution.Optimization.ExactLP.Slack.BoxedLPBasicRows
import all Solution.Optimization.ExactLP.Slack.BoxedLPBasicRows
import Solution.Optimization.ExactLP.Imports

/-! # Ordered pair jobs for the boxed least-slack LP -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def slackSingletonPairWord {n : ℕ} (z : Fin n) : Word :=
  shorePairIndicesWord ({z} : Finset (Fin n))

private noncomputable def slackSingletonPairMachine : PolyMachine :=
  let singleton := composePolyMachines (addWordPrefixMachine [true]) endpointMaskMachine
  composePolyMachines singleton shorePairIndicesMachine

private theorem slack_singleton_pair_machine_computes {n : ℕ} (z : Fin n) :
    slackSingletonPairMachine.computes (shoreSelectorIndex z.val ++ unaryNatWord n) (slackSingletonPairWord z) := by
  let sizing := unaryNatWord n
  let input := shoreSelectorIndex z.val ++ sizing
  have hMask := endpoint_mask_machine_computes sizing (List.length_replicate ..) true z
  simp only [unaryEndpointQueryWord, endpointShore, ite_true, List.cons_append] at hMask
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (add_word_prefix_machine_computes [true] input) hMask)
    (shore_pair_indices_machine_computes {z})

private def slackLPPairIndex (G : Instance) (p : SlackFlowPair G) : Word :=
  encodeEdgeWord (p.val.1.val, p.val.2.val)

private theorem slack_singleton_pair_indices_concat (G : Instance) :
    (List.finRange G.n).flatMap slackSingletonPairWord =
      wordBatch ((slackLPPairOrder G).map (slackLPPairIndex G)) := by
  let vertices := List.finRange G.n
  have hInside (z : Fin G.n) : shoreInsidePositions ({z} : Finset (Fin G.n)) = [z] := by
    let inside := shoreInsidePositions ({z} : Finset (Fin G.n))
    have hSet : inside.toFinset = {z} := by
      ext v
      simp [inside, shoreInsidePositions]
    have hNodup : inside.Nodup := (List.nodup_finRange _).filter _
    have hLen : inside.length = 1 := by
      rw [← List.toFinset_card_of_nodup hNodup, hSet, Finset.card_singleton]
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hLen
    have hMem : v ∈ ({z} : Finset (Fin G.n)) := by
      rw [← hSet, hv]
      simp
    rw [Finset.mem_singleton.mp hMem] at hv
    exact hv
  simp only [slackLPPairOrder, listCartesian, List.filterMap_flatMap, List.map_flatMap, wordBatch,
    List.flatMap_map, List.flatMap_assoc]
  apply congrArg (List.flatMap · vertices)
  funext z
  simp only [slackSingletonPairWord, shorePairIndicesWord, wordBatch, slackFlowShorePairs, listCartesian,
    List.flatMap_map, List.flatMap_assoc]
  change (shoreInsidePositions ({z} : Finset (Fin G.n))).flatMap _ = _
  rw [hInside, List.flatMap_singleton]
  have hRows (xs : List (Fin G.n)) :
      ((xs.filter fun s => s ∉ ({z} : Finset (Fin G.n))).flatMap fun s =>
        batchEntryWord (natWord z.val ++ natWord s.val)) =
      ((xs.map fun s => (z, s)).filterMap (fun p =>
        if h : p.2 ≠ p.1 then some (⟨p, h⟩ : SlackFlowPair G) else none)).flatMap
        (fun p => batchEntryWord (slackLPPairIndex G p)) := by
    induction xs with
    | nil => rfl
    | cons s xs ih =>
      by_cases h : s = z
      · simpa [h] using ih
      · simp [h, slackLPPairIndex, encodeEdgeWord] at ih ⊢
        rw [ih]
  exact hRows vertices

private noncomputable def boxedSlackPairIndicesMachine : PolyMachine :=
  let copy := mapWordMachine (fun b => [b]) []
  let queries := composePolyMachines (pairOutputMachine copy copy) coordinateJobsMachine
  composePolyMachines queries (batchMachine slackSingletonPairMachine)

private theorem boxed_slack_pair_indices_machine_computes (G : Instance) :
    boxedSlackPairIndicesMachine.computes (unaryNatWord G.n)
      (wordBatch ((slackLPPairOrder G).map (slackLPPairIndex G))) := by
  let sizing := unaryNatWord G.n
  let input (z : Fin G.n) := shoreSelectorIndex z.val ++ sizing
  have hId : (mapWordMachine (fun b => [b]) []).computes sizing sizing := by
    simpa only [List.flatMap_singleton', List.append_nil] using map_word_machine_computes (fun b => [b]) [] sizing
  have hQueries := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hId hId) (coordinate_jobs_machine_computes G.n sizing)
  have hEntries := batch_machine_on_entries slackSingletonPairMachine (List.finRange G.n) input slackSingletonPairWord
    (fun z _ => slack_singleton_pair_machine_computes z)
  rw [slack_singleton_pair_indices_concat] at hEntries
  exact compose_poly_machines_computes _ _ _ _ _ hQueries hEntries

private def boxedSlackPairJobWord (G : Instance) (x : Point G) (p : SlackFlowPair G) : Word :=
  slackContextWord (slackContextWord (graphWord G) (pointWord x)) (slackLPPairIndex G p)

private noncomputable def boxedSlackPairJobsMachine : PolyMachine :=
  let dims := composePolyMachines slackInputGraphMachine graphUnaryDimensionsMachine
  let queries := composePolyMachines (composePolyMachines dims keepFrameContextMachine) boxedSlackPairIndicesMachine
  let data := pairOutputMachine slackInputGraphMachine slackInputGuideMachine
  composePolyMachines (pairOutputMachine data queries) prefixFramedBatchMachine

/-- Give each pair encoder the original graph and guide, in the LP's fixed pair order. -/
private theorem boxed_slack_pair_jobs_machine_computes (G : Instance) (x : Point G) (Z : Shore G) :
    boxedSlackPairJobsMachine.computes (graphWord G ++ pointWord x ++ shoreWord Z)
      (wordBatch ((slackLPPairOrder G).map (boxedSlackPairJobWord G x))) := by
  let graph := graphWord G
  let guide := pointWord x
  let pairs := slackLPPairOrder G
  have hGraph := slack_input_graph_machine_computes G (guide ++ shoreWord Z)
  have hGuide := slack_input_guide_machine_computes G x (shoreWord Z)
  have hDims := compose_poly_machines_computes _ _ _ _ _ hGraph (graph_unary_dimensions_machine_computes G)
  have hN := keep_frame_context_machine_computes (unaryNatWord G.n)
    (slackContextWord (unaryNatWord G.f) (unaryNatWord G.m))
  have hQueries := compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hDims hN) (boxed_slack_pair_indices_machine_computes G)
  have hShare := prefix_framed_batch_machine_computes (slackContextWord graph guide) (pairs.map (slackLPPairIndex G))
  rw [List.map_map] at hShare
  rw [List.append_assoc]
  exact compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hGraph hGuide) hQueries) hShare

private noncomputable def boxedSlackPairRowsMachine (encodePair : PolyMachine) : PolyMachine :=
  composePolyMachines boxedSlackPairJobsMachine (batchMachine encodePair)

private theorem boxed_slack_pair_rows_machine_computes (encodePair : PolyMachine) (G : Instance) (x : Point G)
    (Z : Shore G) (hPair : ∀ p : SlackFlowPair G,
      encodePair.computes (boxedSlackPairJobWord G x p) ((slackPairRowBlock G p).flatMap (boxedSlackRowWord G x))) :
    (boxedSlackPairRowsMachine encodePair).computes (graphWord G ++ pointWord x ++ shoreWord Z)
      ((slackPairRows G).flatMap (boxedSlackRowWord G x)) := by
  have h := batch_machine_on_entries encodePair (slackLPPairOrder G) (boxedSlackPairJobWord G x)
    (fun p => (slackPairRowBlock G p).flatMap (boxedSlackRowWord G x)) (fun p _ => hPair p)
  rw [slackPairRows, List.flatMap_assoc]
  exact compose_poly_machines_computes _ _ _ _ _ (boxed_slack_pair_jobs_machine_computes G x Z) h

private theorem boxed_slack_lp_preparer_from_pair_blocks (encodePair : PolyMachine) (G : Instance) (x : Point G)
    (Z : Shore G) (hPair : ∀ p : SlackFlowPair G,
      encodePair.computes (boxedSlackPairJobWord G x p) ((slackPairRowBlock G p).flatMap (boxedSlackRowWord G x))) :
    (boxedSlackLPPreparer (boxedSlackPairRowsMachine encodePair)).computes
      (graphWord G ++ pointWord x ++ shoreWord Z) (boxedSlackLPWord G x Z) :=
  boxed_slack_lp_preparer_computes _ G x Z (boxed_slack_pair_rows_machine_computes encodePair G x Z hPair)

end BoundedWeights.ExactLP
