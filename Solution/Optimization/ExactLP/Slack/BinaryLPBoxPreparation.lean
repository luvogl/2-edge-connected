module

public import Solution.Optimization.ExactLP.Slack.BinaryLPRowSelection
public import Solution.Optimization.ExactLP.Slack.EllipsoidStateLookup
import all Solution.Optimization.ExactLP.Slack.BinaryLPRowSelection
import all Solution.Optimization.ExactLP.Slack.EllipsoidStateLookup
import Solution.Optimization.ExactLP.Imports

/-! # Preparing the box constraints from the current ellipsoid center -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private theorem negate_positive_rat_word_machine_computes (q : ℚ) (hq : 0 < q) :
    negateSignedBinaryWordMachine.computes (ratWord q) (ratWord (-q)) := by
  let tail := slackContextWord (rationalNumeratorBits q) (slackContextWord (rationalDenominatorBits q) [])
  have hNum := Rat.num_pos.mpr hq
  have hSign : ¬ q.num < 0 := not_lt_of_ge hNum.le
  have hSignNeg : -q.num < 0 := neg_neg_of_pos hNum
  have hSource := rat_word_append_fields q []
  have hTarget := rat_word_append_fields (-q) []
  rw [List.append_nil] at hSource hTarget
  have hPosWord : ratWord q = false :: tail := by
    simpa only [hSign, decide_false] using hSource
  have hNegWord : ratWord (-q) = true :: tail := by
    simpa only [hSignNeg, decide_true, tail, rationalNumeratorBits, rationalDenominatorBits,
      Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, Int.natAbs_neg] using hTarget
  rw [hPosWord, hNegWord]
  exact negate_signed_binary_word_machine_computes false tail

private def binaryLPBoxFieldsWord (lp : ListedRationalLP) (state : Word) : Word :=
  slackContextWord state (ratWord ((feasibilityBoxRadius (listedLPWord lp).length : ℚ) + 1))

private def binaryBoxRowQuery (rhs : ℚ) (coordinate : BinaryRationalWord) (upper : Bool) : BinaryRationalRowQuery :=
  ⟨binaryRationalWordOfRat 0, binaryRationalWordOfRat rhs,
    [(binaryRationalWordOfRat (if upper then -1 else 1), coordinate)]⟩

private def binaryBoxRowWire {n : ℕ} (axis : Fin n) (rhs : ℚ) (coordinate : BinaryRationalWord)
    (upper : Bool) : Word :=
  slackContextWord (BinaryLPRowRef.box (rows := 0) axis upper).label (binaryBoxRowQuery rhs coordinate upper).wire

private noncomputable def binaryBoxRowEntryMachine (upper : Bool) (parseRhs : PolyMachine) : PolyMachine :=
  let index := keepFrameContextMachine
  let payload := takeFramePayloadMachine
  let state := composePolyMachines payload keepFrameContextMachine
  let center := composePolyMachines (pairOutputMachine index state) ellipsoidRationalSlotAtMachine
  let bound := composePolyMachines payload takeFramePayloadMachine
  let rhs := composePolyMachines bound parseRhs
  let coef := mapWordMachine (fun _ => []) (binaryRationalWordOfRat (if upper then -1 else 1)).wire
  let terms := composePolyMachines (pairOutputMachine coef center) batchEntryMachine
  let zero := mapWordMachine (fun _ => []) (binaryRationalWordOfRat 0).wire
  let query := pairOutputMachine zero (pairOutputMachine rhs terms)
  let label := composePolyMachines (composePolyMachines index countFlagsMachine) (addWordPrefixMachine [true, upper])
  composePolyMachines (pairOutputMachine label query) batchEntryMachine

private theorem binary_box_row_entry_machine_computes {n outer step grid steps : ℕ}
    {s : RationalEllipsoidState n} (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps)
    (axis : Fin n) (upper : Bool) (rhs : ℚ) (parseRhs : PolyMachine) (rhsBytes : Word)
    (hParseRhs : parseRhs.computes rhsBytes (binaryRationalWordOfRat rhs).wire) :
    let width := ellipsoidSlotWidth grid outer steps
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    let x := ellipsoidCenterRationalWord grid width s
    (binaryBoxRowEntryMachine upper parseRhs).computes
      (slackContextWord (unaryNatWord axis.val) (slackContextWord state rhsBytes))
      (batchEntryWord (binaryBoxRowWire axis rhs (x axis) upper)) := by
  let width := ellipsoidSlotWidth grid outer steps
  let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
  let x := ellipsoidCenterRationalWord grid width s
  let fields := slackContextWord state rhsBytes
  let input := slackContextWord (unaryNatWord axis.val) fields
  let coef := binaryRationalWordOfRat (if upper then -1 else 1)
  have hIndex := keep_frame_context_machine_computes (unaryNatWord axis.val) fields
  have hFields := take_frame_payload_computes (unaryNatWord axis.val) fields
  have hState := compose_poly_machines_computes _ _ _ _ _ hFields (keep_frame_context_machine_computes state rhsBytes)
  have hCenter := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hIndex hState)
    (ellipsoid_center_at_machine_computes h hj axis)
  have hBound := compose_poly_machines_computes _ _ _ _ _ hFields (take_frame_payload_computes state rhsBytes)
  have hRhs := compose_poly_machines_computes _ _ _ _ _ hBound hParseRhs
  have hCoef := constant_word_machine_computes input coef.wire
  have hTerms := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCoef hCenter)
    (batch_entry_machine_computes (binaryRationalPairWire (coef, x axis)))
  have hQuery := pair_output_machine_computes _ _ _ _ _ (constant_word_machine_computes input (binaryRationalWordOfRat 0).wire)
    (pair_output_machine_computes _ _ _ _ _ hRhs hTerms)
  have hBinary := compose_poly_machines_computes _ _ _ _ _ hIndex (count_unary_nat_word_machine_computes axis.val)
  have hLabel := compose_poly_machines_computes _ _ _ _ _ hBinary
    (add_word_prefix_machine_computes [true, upper] (natWord axis.val))
  have hRecord := pair_output_machine_computes _ _ _ _ _ hLabel hQuery
  have hWire :
      slackContextWord ([true, upper] ++ natWord axis.val)
        (slackContextWord (binaryRationalWordOfRat 0).wire
          (slackContextWord (binaryRationalWordOfRat rhs).wire
            (batchEntryWord (binaryRationalPairWire (coef, x axis))))) =
      binaryBoxRowWire axis rhs (x axis) upper := by
    simp only [binaryBoxRowWire, BinaryLPRowRef.label, binaryBoxRowQuery,
      BinaryRationalRowQuery.wire, List.map_cons, List.map_nil, wordBatch, List.flatMap_singleton,
      List.cons_append, List.nil_append, coef]
  rw [hWire] at hRecord
  exact compose_poly_machines_computes _ _ _ _ _ hRecord (batch_entry_machine_computes (binaryBoxRowWire axis rhs (x axis) upper))

private noncomputable def binaryLPBoxRowEntryMachine (upper : Bool) : PolyMachine :=
  binaryBoxRowEntryMachine upper (composePolyMachines negateSignedBinaryWordMachine binaryRationalWordOfRatMachine)

private theorem binary_lp_box_row_entry_machine_computes {outer step grid steps : ℕ}
    (lp : ListedRationalLP) (hr : ListedLPRectangular lp) {s : RationalEllipsoidState lp.1.length}
    (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps) (axis : Fin lp.1.length) (upper : Bool) :
    let width := ellipsoidSlotWidth grid outer steps
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    let x := ellipsoidCenterRationalWord grid width s
    (binaryLPBoxRowEntryMachine upper).computes
      (slackContextWord (unaryNatWord axis.val) (binaryLPBoxFieldsWord lp state))
      (batchEntryWord (binaryLPRowWire lp hr x (.box axis upper))) := by
  let radius := (feasibilityBoxRadius (listedLPWord lp).length : ℚ) + 1
  have hPositive : 0 < radius := by dsimp only [radius]; positivity
  have hParse := binary_rational_word_of_rat_machine_computes (-radius) []
  rw [List.append_nil] at hParse
  exact binary_box_row_entry_machine_computes h hj axis upper (-radius) _ (ratWord radius)
    (compose_poly_machines_computes _ _ _ _ _ (negate_positive_rat_word_machine_computes radius hPositive) hParse)

end BoundedWeights.ExactLP
