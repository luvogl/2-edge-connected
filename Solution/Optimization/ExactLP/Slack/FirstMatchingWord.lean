module

public import Solution.Optimization.ExactLP.Slack.BinaryWordResize
import all Solution.Optimization.ExactLP.Slack.BinaryWordResize
import Solution.Optimization.ExactLP.Imports

/-! # Retaining the first binary record that passes a test -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def firstMatchingWord {α : Type*} (encode : α → Word) : Option α → Word
  | none => [false]
  | some row => true :: encode row

private def firstMatchingChoice {α : Type*} (test : α → Bool) (chosen : Option α) (row : α) : Option α :=
  if chosen.isSome then chosen else if test row then some row else none

private noncomputable def firstMatchingWordStep (test : PolyMachine) : PolyMachine :=
  let state := keepFrameContextMachine
  let previous := composePolyMachines state keepFrameContextMachine
  let found := composePolyMachines previous headBitMachine
  let record := takeFramePayloadMachine
  let marked := composePolyMachines record (addWordPrefixMachine [true])
  let accepted := composePolyMachines record test
  let blank := mapWordMachine (fun _ => []) [false]
  let fresh := composePolyMachines (pairOutputMachine accepted (pairOutputMachine marked blank)) selectFramedWordMachine
  let chosen := composePolyMachines (pairOutputMachine found (pairOutputMachine previous fresh)) selectFramedWordMachine
  let wrapped := pairOutputMachine chosen (mapWordMachine (fun _ => []) [])
  let width := composePolyMachines state unaryLengthMachine
  composePolyMachines (pairOutputMachine width wrapped) resizeBinaryWordMachine

private theorem first_matching_word_step_computes {α : Type*} (test : PolyMachine) (encode : α → Word)
    (accepts : α → Bool) (width : ℕ) (chosen : Option α) (row : α)
    (hFit : (slackContextWord (firstMatchingWord encode chosen) []).length ≤ width)
    (hTest : test.computes (encode row) [accepts row]) :
    (firstMatchingWordStep test).computes
      (slackContextWord (paddedFramedWord width (firstMatchingWord encode chosen)) (encode row))
      (paddedFramedWord width (firstMatchingWord encode (firstMatchingChoice accepts chosen row))) := by
  let value := firstMatchingWord encode chosen
  let state := paddedFramedWord width value
  let record := encode row
  let input := slackContextWord state record
  have hState := keep_frame_context_machine_computes state record
  have hPrevious := compose_poly_machines_computes _ _ _ _ _ hState (keep_padded_framed_word_computes width value hFit)
  have hHead : headBitMachine.computes value [chosen.isSome] := by
    cases chosen
    · exact head_bit_machine_computes false []
    · exact head_bit_machine_computes true _
  have hFound := compose_poly_machines_computes _ _ _ _ _ hPrevious hHead
  have hRecord := take_frame_payload_computes state record
  have hMarked := compose_poly_machines_computes _ _ _ _ _ hRecord (add_word_prefix_machine_computes [true] record)
  have hAccept := compose_poly_machines_computes _ _ _ _ _ hRecord hTest
  have hFresh := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hAccept
      (pair_output_machine_computes _ _ _ _ _ hMarked (constant_word_machine_computes input [false])))
    (select_framed_word_machine_computes (accepts row) (true :: record) [false])
  have hChosen := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hFound (pair_output_machine_computes _ _ _ _ _ hPrevious hFresh))
    (select_framed_word_machine_computes chosen.isSome value (if accepts row then true :: record else [false]))
  have hChoice : (if chosen.isSome then value else if accepts row then true :: record else [false]) =
      firstMatchingWord encode (firstMatchingChoice accepts chosen row) := by
    cases chosen <;> cases h : accepts row <;> simp [firstMatchingChoice, firstMatchingWord, value, record, h]
  rw [hChoice] at hChosen
  have hWrapped := pair_output_machine_computes _ _ _ _ _ hChosen (constant_word_machine_computes input [])
  have hTicks := compose_poly_machines_computes _ _ _ _ _ hState (unary_length_machine_computes state)
  have hLength : state.length = width := resized_binary_word_length _ _
  rw [hLength] at hTicks
  exact compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hTicks hWrapped)
    (resize_binary_word_machine_computes width _)

private def firstMatchingResult {α : Type*} (accepts : α → Bool) (chosen : Option α) (rows : List α) : Option α :=
  if chosen.isSome then chosen else rows.find? accepts

private theorem first_matching_word_fold_trace {α : Type*} (test : PolyMachine) (encode : α → Word)
    (accepts : α → Bool) (width : ℕ) (rows : List α)
    (hRows : ∀ row ∈ rows, (slackContextWord (true :: encode row) []).length ≤ width ∧
      test.computes (encode row) [accepts row])
    (hBlank : (slackContextWord ([false] : Word) []).length ≤ width)
    (chosen : Option α) (hFit : (slackContextWord (firstMatchingWord encode chosen) []).length ≤ width) :
    let result := firstMatchingWord encode (firstMatchingResult accepts chosen rows)
    (slackContextWord result []).length ≤ width ∧
      WidthPreservingWordFold (firstMatchingWordStep test) (paddedFramedWord width (firstMatchingWord encode chosen))
        (rows.map encode) (paddedFramedWord width result) := by
  dsimp only
  induction rows generalizing chosen with
  | nil =>
    have hResult : firstMatchingResult accepts chosen [] = chosen := by
      cases chosen <;> rfl
    rw [hResult]
    exact ⟨hFit, .nil _⟩
  | cons row tail ih =>
    have hRow := hRows row List.mem_cons_self
    let next := firstMatchingChoice accepts chosen row
    have hNext : (slackContextWord (firstMatchingWord encode next) []).length ≤ width := by
      cases chosen
      · cases h : accepts row
        · simpa [next, firstMatchingChoice, firstMatchingWord, h] using hBlank
        · simpa [next, firstMatchingChoice, firstMatchingWord, h] using hRow.1
      · exact hFit
    have hResult : firstMatchingResult accepts chosen (row :: tail) = firstMatchingResult accepts next tail := by
      cases chosen <;> cases h : accepts row <;>
        simp [next, firstMatchingChoice, firstMatchingResult, h]
    rw [hResult, List.map_cons]
    obtain ⟨hFinalFit, hTrace⟩ := ih (fun r hr => hRows r (List.mem_cons_of_mem _ hr)) next hNext
    refine ⟨hFinalFit, .cons (first_matching_word_step_computes test encode accepts width chosen row hFit hRow.2)
      ?_ hTrace⟩
    simp only [paddedFramedWord, resized_binary_word_length]

private def firstMatchingWordWidth (inputLength : ℕ) : ℕ := 2 * inputLength + 3

private noncomputable def firstMatchingWordWidthMachine : PolyMachine :=
  let twice := unaryProductMachine (mapWordMachine (fun _ => []) (unaryNatWord 2)) unaryLengthMachine
  unarySumMachine twice (mapWordMachine (fun _ => []) (unaryNatWord 3))

private theorem first_matching_word_width_machine_computes (input : Word) :
    firstMatchingWordWidthMachine.computes input (unaryNatWord (firstMatchingWordWidth input.length)) :=
  unary_sum_machine_computes
    (unary_product_machine_computes (constant_word_machine_computes input (unaryNatWord 2))
      (unary_length_machine_computes input))
    (constant_word_machine_computes input (unaryNatWord 3))

private noncomputable def firstMatchingWordMachine (test : PolyMachine) : PolyMachine :=
  let blank := mapWordMachine (fun _ => []) (slackContextWord [false] [])
  let initial := composePolyMachines (pairOutputMachine firstMatchingWordWidthMachine blank) resizeBinaryWordMachine
  let identity := mapWordMachine (fun b => [b]) []
  let folded := composePolyMachines (pairOutputMachine initial identity) (wordFoldMachine (firstMatchingWordStep test))
  composePolyMachines folded keepFrameContextMachine

/-- Retain the first accepted record, returning an explicit flag and the
record bytes. The accumulator width comes from the input batch length. -/
private theorem first_matching_word_machine_computes {α : Type*} (test : PolyMachine) (encode : α → Word)
    (accepts : α → Bool) (rows : List α)
    (hRows : ∀ row ∈ rows, test.computes (encode row) [accepts row]) :
    (firstMatchingWordMachine test).computes (wordBatch (rows.map encode))
      (firstMatchingWord encode (rows.find? accepts)) := by
  let input := wordBatch (rows.map encode)
  let width := firstMatchingWordWidth input.length
  have hBlank : (slackContextWord ([false] : Word) []).length ≤ width := by
    dsimp only [width, firstMatchingWordWidth]
    rw [slack_context_word_length]
    simp
  have hRowsFit (row : α) (hr : row ∈ rows) :
      (slackContextWord (true :: encode row) []).length ≤ width := by
    have h := word_length_le_of_mem_batch (encode row) (rows.map encode) (List.mem_map_of_mem hr)
    dsimp only [width, firstMatchingWordWidth, input]
    rw [slack_context_word_length, List.length_cons, List.length_nil]
    omega
  obtain ⟨hFit, hTrace⟩ := first_matching_word_fold_trace test encode accepts width rows
    (fun row hr => ⟨hRowsFit row hr, hRows row hr⟩) hBlank none hBlank
  have hWidth := first_matching_word_width_machine_computes input
  have hInitial := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hWidth (constant_word_machine_computes input (slackContextWord [false] [])))
    (resize_binary_word_machine_computes width (slackContextWord [false] []))
  have hIdentity := map_word_machine_computes (fun b => [b]) [] input
  rw [List.flatMap_singleton', List.append_nil] at hIdentity
  have hFold := word_fold_machine_computes _ _ _ _ hTrace
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hInitial hIdentity) hFold)
    (keep_padded_framed_word_computes width _ hFit)

end BoundedWeights.ExactLP
