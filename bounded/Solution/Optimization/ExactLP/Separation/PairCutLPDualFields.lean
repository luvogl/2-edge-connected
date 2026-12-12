module

public import Solution.Optimization.ExactLP.Separation.LPColumnEncoding
public import Solution.Optimization.ExactLP.Separation.PairCutLPSolver
public import Solution.Optimization.ExactLP.Slack.BoxedLPDivergenceRows
public import Solution.Optimization.ExactLP.Slack.PotentialReport
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Slack.BoxedLPDivergenceRows
import all Solution.Optimization.ExactLP.Slack.FlowLP
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.NormalizationEncoding
import all Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import all Solution.Optimization.ExactLP.Slack.OptimizationReduction
import all Solution.Optimization.ExactLP.Slack.PotentialReport
import all Solution.Optimization.ExactLP.Separation.LPColumnEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutLPSolver

/-! # Reusing the boxed slack encoder for the pair-cut multiplier columns -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def boxedSlackRHSCoefficientsWord (G : Instance) (x : Point G) : Word :=
  (slackLPRowOrder G).flatMap fun r => ratWord (boxedSlackLPRhs G x r)

private def boxedSlackDualColumnWord (G : Instance) (x : Point G) (a : SlackFlowColumn G)
    (encode : ℚ → Word) : Word :=
  (slackLPRowOrder G).flatMap fun r => encode (boxedSlackLPMatrix G x r a)

private theorem boxed_slack_lp_rhs_column (G : Instance) (x : Point G) (Z : Shore G) :
    listedLPColumnWord (listedBoxedSlackLP G x Z) 0 ratWord = boxedSlackRHSCoefficientsWord G x := by
  simp only [listedLPColumnWord, listedBoxedSlackLP, List.flatMap_map,
    List.getElem?_cons_zero, Option.getD_some, boxedSlackRHSCoefficientsWord]

private theorem boxed_slack_lp_matrix_column (G : Instance) (x : Point G) (Z : Shore G)
    (i : Fin (slackLPColumnOrder G).length) (encode : ℚ → Word) :
    listedLPColumnWord (listedBoxedSlackLP G x Z) (i.val + 1) encode =
      boxedSlackDualColumnWord G x (slackLPColumnOrder G)[i.val] encode := by
  simp only [listedLPColumnWord, listedBoxedSlackLP, List.flatMap_map,
    List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some,
    Option.getD_some, boxedSlackDualColumnWord]

private def boxedSlackLPDualFieldsWord (G : Instance) (x : Point G) : Word :=
  wordBatch (boxedSlackRHSCoefficientsWord G x ::
    (slackLPColumnOrder G).map fun a => boxedSlackDualColumnWord G x a ratWord)

private theorem boxed_slack_lp_transpose_word (G : Instance) (x : Point G) (Z : Shore G) :
    listedLPTransposeWord (listedBoxedSlackLP G x Z) = boxedSlackLPDualFieldsWord G x := by
  have hWidth : (listedBoxedSlackLP G x Z).1.length = (slackLPColumnOrder G).length :=
    List.length_map _
  unfold listedLPTransposeWord boxedSlackLPDualFieldsWord
  rw [hWidth, List.finRange_succ]
  simp only [List.map_cons, Fin.val_zero, boxed_slack_lp_rhs_column, List.map_map, Function.comp_def,
    Fin.val_succ]
  congr 2
  simp_rw [boxed_slack_lp_matrix_column G x Z]
  rw [← List.ofFn_eq_map]
  exact List.ofFn_getElem_eq_map (slackLPColumnOrder G) (fun a => boxedSlackDualColumnWord G x a ratWord)

private noncomputable def boxedSlackLPDualFieldsMachine : PolyMachine :=
  composePolyMachines boxedSlackLPEncoder listedLPTransposeMachine

/-- Produce the multiplier part of the pair-cut objective and the
transposed multiplier coefficients directly from the graph and guide. -/
private theorem boxed_slack_lp_dual_fields_machine_computes (G : Instance) (x : Point G) (Z : Shore G) :
    boxedSlackLPDualFieldsMachine.computes (graphWord G ++ pointWord x ++ shoreWord Z)
      (boxedSlackLPDualFieldsWord G x) := by
  have h := listed_lp_transpose_machine_computes _ (boxed_slack_lp_rectangular G x Z)
  rw [← boxed_slack_lp_word_eq_listed, boxed_slack_lp_transpose_word G x Z] at h
  exact compose_poly_machines_computes _ _ _ _ _ (boxed_slack_lp_encoder_computes G x Z) h

private noncomputable def boxedSlackDualSignedColumnMachine (negative : Bool) : PolyMachine :=
  listedLPColumnMachine (if negative then negateRationalWordMachine else mapWordMachine (fun b => [b]) [])

private theorem boxed_slack_dual_signed_column_machine_computes (G : Instance) (x : Point G)
    (Z : Shore G) (i : Fin (slackLPColumnOrder G).length) (negative : Bool) :
    (boxedSlackDualSignedColumnMachine negative).computes
      (slackContextWord (natWord (i.val + 1)) (listedLPFieldsWord (listedBoxedSlackLP G x Z)))
      (boxedSlackDualColumnWord G x (slackLPColumnOrder G)[i.val]
        (fun q => ratWord (if negative then -q else q))) := by
  let encode := fun q : ℚ => ratWord (if negative then -q else q)
  let entry := if negative then negateRationalWordMachine else mapWordMachine (fun b => [b]) []
  have hEntry (q : ℚ) : entry.computes (ratWord q) (encode q) := by
    cases negative
    · simpa [entry, encode] using map_word_machine_computes (fun b => [b]) [] (ratWord q)
    · exact negate_rational_word_machine_computes q
  have hc : i.val + 1 ≤ (listedBoxedSlackLP G x Z).1.length := by
    rw [show (listedBoxedSlackLP G x Z).1.length = (slackLPColumnOrder G).length from List.length_map _]
    exact i.isLt
  have h := listed_lp_column_machine_computes entry encode hEntry
    (listedBoxedSlackLP G x Z) (boxed_slack_lp_rectangular G x Z) (i.val + 1) hc
  rwa [boxed_slack_lp_matrix_column G x Z i encode] at h

private theorem pair_cut_balance_multiplier_entry (G : Instance) (x : Point G)
    (a : SlackFlowColumn G) (r : BoxedSlackRow G) :
    pairCutBalanceLinear G x a (Pi.single (.inr (.inr r)) 1) = boxedSlackLPMatrix G x r a := by
  open Finset in
  let X : PairCutVariable G → ℚ := Pi.single (.inr (.inr r)) 1
  have hPrice : pairCutPriceLinear G a X = 0 := by
    rcases a with ⟨v, b⟩ | a
    · have hZero : X (.inl (.inl v)) = 0 := Pi.single_eq_of_ne (by intro h; cases h) _
      cases b
      · exact hZero
      · change -X (.inl (.inl v)) = _
        rw [hZero, neg_zero]
    · rfl
  change pairCutBalanceLinear G x a X = _
  rw [pairCutBalanceLinear, LinearMap.add_apply, hPrice, zero_add, LinearMap.sum_apply, sum_eq_single r]
  · have hOne : X (.inr (.inr r)) = 1 := Pi.single_eq_same _ _
    change boxedSlackLPMatrix G x r a * X (.inr (.inr r)) = _
    rw [hOne, mul_one]
  · intro k _ hk
    have hZero : X (.inr (.inr k)) = 0 := Pi.single_eq_of_ne
      (by intro h; cases h; exact hk rfl) _
    change boxedSlackLPMatrix G x k a * X (.inr (.inr k)) = 0
    rw [hZero, mul_zero]
  · simp

private theorem pair_cut_balance_row_word_split (G : Instance) (x : Point G)
    (s t : G.GadgetVertex) (a : SlackFlowColumn G) (negative : Bool) :
    let L := (pairCutRowData G x s t (.balance a negative)).2
    let front := ((pairCutVertices G).map (Sum.inl : G.GadgetVertex → PairCutVariable G)) ++
      ((pairCutPaths G).map (fun e => (Sum.inr (.inl e) : PairCutVariable G)))
    encodeListedLPRow (pairCutListedRow G x s t (.balance a negative)) =
      ratWord 0 ++ (front.flatMap fun c => ratWord (L (Pi.single c 1))) ++
        boxedSlackDualColumnWord G x a (fun q => ratWord (if negative then -q else q)) := by
  have hCoeff (r : BoxedSlackRow G) :
      (pairCutRowData G x s t (.balance a negative)).2 (Pi.single (.inr (.inr r)) 1) =
        if negative then -boxedSlackLPMatrix G x r a else boxedSlackLPMatrix G x r a := by
    cases negative
    · exact pair_cut_balance_multiplier_entry G x a r
    · change -pairCutBalanceLinear G x a (Pi.single (.inr (.inr r)) 1) = _
      simp only [pair_cut_balance_multiplier_entry, ite_true]
  simp only [encodeListedLPRow, pairCutListedRow, pairCutColumnOrder, List.map_append, List.map_map,
    List.flatMap_append, List.flatMap_map, Function.comp_def, hCoeff, boxedSlackDualColumnWord,
    List.append_assoc]
  rfl

private theorem pair_cut_objective_word_split (G : Instance) (x : Point G)
    (blocks : List (Finset G.GadgetVertex)) (s t : G.GadgetVertex) :
    (listedPairCutLP G x blocks s t).1.flatMap ratWord =
      ((pairCutVertices G).flatMap fun _ => ratWord 0) ++
      ((pairCutPaths G).flatMap fun e => ratWord (-gadgetPathWeight G x e)) ++
        boxedSlackRHSCoefficientsWord G x := by
  simp only [listedPairCutLP, pairCutColumnOrder, List.map_append, List.map_map, List.flatMap_append,
    List.flatMap_map, Function.comp_def, pairCutObjective, boxedSlackRHSCoefficientsWord, List.append_assoc]

end BoundedWeights.ExactLP
