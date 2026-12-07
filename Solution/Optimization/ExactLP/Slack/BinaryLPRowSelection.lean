module

public import Solution.Optimization.ExactLP.Slack.BinaryRationalRowQuery
public import Solution.Optimization.ExactLP.Slack.FirstMatchingWord
import all Solution.Optimization.ExactLP.Slack.BinaryRationalRowQuery
import all Solution.Optimization.ExactLP.Slack.FirstMatchingWord
import Solution.Optimization.ExactLP.Imports

/-! # First violated box constraint or listed LP row -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open scoped Matrix

private def binaryLPBoxQuery (radius : ℚ) (coordinate : BinaryRationalWord) (upper : Bool) : BinaryRationalRowQuery :=
  ⟨binaryRationalWordOfRat 0, binaryRationalWordOfRat (-radius),
    [(binaryRationalWordOfRat (if upper then -1 else 1), coordinate)]⟩

private theorem binary_lp_box_query_valid (radius : ℚ) (coordinate : BinaryRationalWord) (hc : coordinate.valid)
    (upper : Bool) :
    (binaryLPBoxQuery radius coordinate upper).valid := by
  refine ⟨binary_rational_word_of_rat_valid _, binary_rational_word_of_rat_valid _, ?_⟩
  intro pair hPair
  simp only [binaryLPBoxQuery, List.mem_singleton] at hPair
  subst pair
  exact ⟨binary_rational_word_of_rat_valid _, hc⟩

private theorem binary_lp_box_query_violated (radius : ℚ) (coordinate : BinaryRationalWord) (upper : Bool) :
    (binaryLPBoxQuery radius coordinate upper).violated =
      (if upper then decide (radius < coordinate.value) else decide (coordinate.value < -radius)) := by
  cases upper <;> apply Bool.eq_iff_iff.mpr <;>
    simp [BinaryRationalRowQuery.violated, binaryLPBoxQuery, binaryRationalPairValue, binary_rational_word_of_rat_value]

private inductive BinaryLPRowRef (columns rows : ℕ) where
  | box (axis : Fin columns) (upper : Bool)
  | listed (row : Fin rows)

private def BinaryLPRowRef.label {n m : ℕ} : BinaryLPRowRef n m → Word
  | .box axis upper => true :: upper :: natWord axis.val
  | .listed row => false :: natWord row.val

private def binaryLPBoxRefs {n m : ℕ} (axes : List (Fin n)) : List (BinaryLPRowRef n m) :=
  axes.flatMap fun axis => [.box axis true, .box axis false]

private def binaryLPRowOrder (n m : ℕ) : List (BinaryLPRowRef n m) :=
  binaryLPBoxRefs (List.finRange n) ++ (List.finRange m).map BinaryLPRowRef.listed

private def binaryLPRowQuery (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (x : Fin lp.1.length → BinaryRationalWord) : BinaryLPRowRef lp.1.length lp.2.length → BinaryRationalRowQuery
  | .box axis upper => binaryLPBoxQuery ((feasibilityBoxRadius (listedLPWord lp).length : ℚ) + 1) (x axis) upper
  | .listed row => listedBinaryLPRationalRowQuery lp hr x row

private def binaryLPRowWire (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (x : Fin lp.1.length → BinaryRationalWord) (ref : BinaryLPRowRef lp.1.length lp.2.length) : Word :=
  slackContextWord ref.label (binaryLPRowQuery lp hr x ref).wire

private def binaryLPRowViolated (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (x : Fin lp.1.length → BinaryRationalWord) (ref : BinaryLPRowRef lp.1.length lp.2.length) : Bool :=
  (binaryLPRowQuery lp hr x ref).violated

private theorem binary_lp_row_query_valid (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (x : Fin lp.1.length → BinaryRationalWord) (hx : ∀ j, (x j).valid)
    (ref : BinaryLPRowRef lp.1.length lp.2.length) :
    (binaryLPRowQuery lp hr x ref).valid := by
  cases ref with
  | box axis upper => exact binary_lp_box_query_valid _ _ (hx axis) upper
  | listed row => exact listed_binary_lp_rational_row_query_valid lp hr x hx row

private theorem find_first_binary_box_ref {n m : ℕ} (axes : List (Fin n)) (x : Fin n → ℚ)
    (radius : ℚ) (hRadius : 0 ≤ radius) (test : BinaryLPRowRef n m → Bool)
    (hTest : ∀ axis upper, test (.box axis upper) =
      (if upper then decide (radius < x axis) else decide (x axis < -radius))) :
    (binaryLPBoxRefs axes).find? test =
      (axes.find? (fun axis => decide (radius < |x axis|))).map
        (fun axis => BinaryLPRowRef.box axis (decide (0 ≤ x axis))) := by
  induction axes with
  | nil => rfl
  | cons axis tail ih =>
    by_cases upper : radius < x axis
    · have hSign : 0 ≤ x axis := hRadius.trans upper.le
      have hAbs : radius < |x axis| := by rwa [abs_of_nonneg hSign]
      simp [binaryLPBoxRefs, hTest, upper, hAbs, hSign]
    · by_cases lower : x axis < -radius
      · have hSign : x axis < 0 := lower.trans_le (neg_nonpos.mpr hRadius)
        have hAbs : radius < |x axis| := by rw [abs_of_neg hSign]; linarith
        simp [binaryLPBoxRefs, hTest, upper, lower, hAbs, hSign.not_ge]
      · have hAbs : |x axis| ≤ radius := abs_le.mpr ⟨le_of_not_gt lower, le_of_not_gt upper⟩
        have hTail := ih
        unfold binaryLPBoxRefs at hTail
        simp [binaryLPBoxRefs, hTest, upper, lower, hAbs.not_gt, hTail]

private def binaryLPFirstViolation (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (x : Fin lp.1.length → ℚ) : Option (BinaryLPRowRef lp.1.length lp.2.length) :=
  let L := (listedLPWord lp).length
  let boxAxis := (List.finRange lp.1.length).find? (fun j => decide ((feasibilityBoxRadius L : ℚ) + 1 < |x j|))
  let listed := (List.finRange lp.2.length).find? (fun i => decide (feasibilityTolerance L +
    listedLPCoefficients lp hr i ⬝ᵥ x < listedLPRhs lp i))
  (boxAxis.map (fun axis => BinaryLPRowRef.box axis (decide (0 ≤ x axis)))).or
    (listed.map BinaryLPRowRef.listed)

private theorem find_first_binary_lp_row (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (x : Fin lp.1.length → BinaryRationalWord) :
    (binaryLPRowOrder lp.1.length lp.2.length).find? (binaryLPRowViolated lp hr x) =
      binaryLPFirstViolation lp hr (fun j => (x j).value) := by
  let radius := (feasibilityBoxRadius (listedLPWord lp).length : ℚ) + 1
  have hRadius : 0 ≤ radius := by dsimp only [radius]; positivity
  have hBox := find_first_binary_box_ref (List.finRange lp.1.length) (fun j => (x j).value) radius hRadius (binaryLPRowViolated lp hr x)
    (fun axis upper => binary_lp_box_query_violated radius (x axis) upper)
  have hListed :
      (binaryLPRowViolated lp hr x) ∘ BinaryLPRowRef.listed =
        fun i => decide (feasibilityTolerance (listedLPWord lp).length +
          listedLPCoefficients lp hr i ⬝ᵥ (fun j => (x j).value) < listedLPRhs lp i) := by
    funext i
    exact listed_binary_lp_rational_row_query_violated lp hr x i
  rw [binaryLPRowOrder, List.find?_append, hBox, List.find?_map, hListed]
  rfl

private def queryFromBinaryLPRowRef (lp : ListedRationalLP) (hr : ListedLPRectangular lp) :
    Option (BinaryLPRowRef lp.1.length lp.2.length) → LPRegionQuery lp.1.length
  | none => .inside
  | some (.box axis upper) => .cut (Pi.single axis (if upper then 1 else -1))
  | some (.listed row) =>
    if listedLPCoefficients lp hr row = 0 then .empty else .cut (-listedLPCoefficients lp hr row)

private theorem binary_lp_first_violation_matches_region_query (lp : ListedRationalLP)
    (hr : ListedLPRectangular lp) (x : Fin lp.1.length → ℚ) :
    queryFromBinaryLPRowRef lp hr (binaryLPFirstViolation lp hr x) =
      rationalLPRegionQuery (listedLPCoefficients lp hr) (listedLPRhs lp) (listedLPWord lp).length x := by
  simp only [binaryLPFirstViolation, rationalLPRegionQuery]
  cases hBox : (List.finRange lp.1.length).find?
      (fun j => decide ((feasibilityBoxRadius (listedLPWord lp).length : ℚ) + 1 < |x j|)) with
  | some j =>
    simp only [Option.map_some, Option.some_or, queryFromBinaryLPRowRef, decide_eq_true_eq]
  | none =>
    simp only [Option.map_none, Option.none_or]
    cases (List.finRange lp.2.length).find? (fun i => decide (feasibilityTolerance (listedLPWord lp).length +
      listedLPCoefficients lp hr i ⬝ᵥ x < listedLPRhs lp i)) <;> rfl

private noncomputable def binaryLPRowTestWithLabelMachine : PolyMachine :=
  composePolyMachines takeFramePayloadMachine binaryRationalRowTestMachine

private noncomputable def binaryLPFirstViolationMachine : PolyMachine :=
  firstMatchingWordMachine binaryLPRowTestWithLabelMachine

/-- On a batch of prepared queries, retain the exact first box violation
or listed row that the rational checker would use. -/
private theorem binary_lp_first_violation_machine_computes (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (x : Fin lp.1.length → BinaryRationalWord) (hx : ∀ j, (x j).valid) :
    binaryLPFirstViolationMachine.computes
      (wordBatch ((binaryLPRowOrder lp.1.length lp.2.length).map (binaryLPRowWire lp hr x)))
      (firstMatchingWord (binaryLPRowWire lp hr x) (binaryLPFirstViolation lp hr (fun j => (x j).value))) := by
  have hTest (ref : BinaryLPRowRef lp.1.length lp.2.length) :
      binaryLPRowTestWithLabelMachine.computes (binaryLPRowWire lp hr x ref) [binaryLPRowViolated lp hr x ref] := by
    exact compose_poly_machines_computes _ _ _ _ _
      (take_frame_payload_computes ref.label (binaryLPRowQuery lp hr x ref).wire)
      (binary_rational_row_test_machine_computes (binaryLPRowQuery lp hr x ref) (binary_lp_row_query_valid lp hr x hx ref))
  have hRun := first_matching_word_machine_computes binaryLPRowTestWithLabelMachine
    (binaryLPRowWire lp hr x) (binaryLPRowViolated lp hr x) (binaryLPRowOrder lp.1.length lp.2.length)
    (fun ref _ => hTest ref)
  rwa [find_first_binary_lp_row] at hRun

end BoundedWeights.ExactLP
