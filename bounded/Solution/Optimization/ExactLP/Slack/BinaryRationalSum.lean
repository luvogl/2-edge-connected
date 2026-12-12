module

public import Solution.Optimization.ExactLP.Slack.BinaryRationalArithmetic
public import Solution.Optimization.ExactLP.Slack.BinaryWordResize
import all Solution.Optimization.ExactLP.Slack.BinaryRationalArithmetic
import all Solution.Optimization.ExactLP.Slack.BinaryWordResize
import Solution.Optimization.ExactLP.Imports

/-! # Summing a batch of rational records in fixed-width state -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def binaryRationalSumWidth (inputLength : ℕ) : ℕ := 6 * (inputLength + 1) ^ 3 + 3

private structure BinaryRationalSumBound (q : BinaryRationalWord) (entries inputLength : ℕ) : Prop where
  numerator : q.numerator.length ≤ 1 + entries * (inputLength + 1) ^ 2
  denominator : q.denominator.length ≤ 1 + entries * inputLength

private theorem BinaryRationalSumBound.fits {q : BinaryRationalWord} {entries inputLength : ℕ}
    (h : BinaryRationalSumBound q entries inputLength) (hEntries : entries ≤ inputLength) :
    (slackContextWord q.wire []).length ≤ binaryRationalSumWidth inputLength := by
  let L := inputLength
  let square := (L + 1) ^ 2
  have hL : L ≤ square := by
    calc
      L ≤ L + 1 := Nat.le_succ L
      _ ≤ (L + 1) * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = square := by
        change _ = (L + 1) ^ 2
        rw [pow_two]
  have hCube : 1 + entries * square ≤ (L + 1) ^ 3 := by
    have hSquare : 1 ≤ square := Nat.succ_le_of_lt (by dsimp only [square]; positivity)
    calc
      _ ≤ 1 + L * square := Nat.add_le_add_left (Nat.mul_le_mul_right square hEntries) 1
      _ ≤ (L + 1) * square := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ = _ := by dsimp only [square]; ring
  have hn := h.numerator.trans hCube
  have hd := h.denominator.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left entries hL) 1).trans hCube)
  simp only [BinaryRationalWord.wire, slack_context_word_length, List.length_nil, Nat.add_zero, binaryRationalSumWidth]
  change q.numerator.length ≤ (inputLength + 1) ^ 3 at hn
  change q.denominator.length ≤ (inputLength + 1) ^ 3 at hd
  omega

private theorem BinaryRationalSumBound.add {q term next : BinaryRationalWord} {entries L : ℕ}
    (h : BinaryRationalSumBound q entries L) (hEntries : entries ≤ L)
    (hn : term.numerator.length ≤ L) (hd : term.denominator.length ≤ L)
    (hNum : next.numerator.length ≤ q.numerator.length + term.numerator.length +
      q.denominator.length + term.denominator.length)
    (hDen : next.denominator.length = q.denominator.length + term.denominator.length) :
    BinaryRationalSumBound next (entries + 1) L := by
  have hDenLimit : q.denominator.length ≤ 1 + L * L :=
    h.denominator.trans (Nat.add_le_add_left (Nat.mul_le_mul_right L hEntries) 1)
  have hIncrement : term.numerator.length + q.denominator.length + term.denominator.length ≤ (L + 1) ^ 2 := by
    rw [show (L + 1) ^ 2 = L * L + 2 * L + 1 by ring]
    omega
  have hOldNum := h.numerator
  have hOldDen := h.denominator
  constructor
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · rw [hDen, Nat.add_mul, Nat.one_mul]
    omega

private def binaryRationalSumStateWord (width : ℕ) (q : BinaryRationalWord) : Word :=
  paddedFramedWord width q.wire

private noncomputable def binaryRationalSumStepMachine : PolyMachine :=
  let state := keepFrameContextMachine
  let running := composePolyMachines state keepFrameContextMachine
  let term := takeFramePayloadMachine
  let addition := composePolyMachines (pairOutputMachine running term) (binaryRationalAddSubMachine false)
  let wrapped := pairOutputMachine addition (mapWordMachine (fun _ => []) [])
  let width := composePolyMachines state unaryLengthMachine
  composePolyMachines (pairOutputMachine width wrapped) resizeBinaryWordMachine

private theorem binary_rational_sum_step_machine_computes (width : ℕ) (q term : BinaryRationalWord)
    (hq : q.valid) (ht : term.valid) (hFit : (slackContextWord q.wire []).length ≤ width) :
    ∃ next : BinaryRationalWord, next.valid ∧ next.value = q.value + term.value ∧
      next.numerator.length ≤ q.numerator.length + term.numerator.length +
        q.denominator.length + term.denominator.length ∧
      next.denominator.length = q.denominator.length + term.denominator.length ∧
      binaryRationalSumStepMachine.computes (slackContextWord (binaryRationalSumStateWord width q) term.wire)
        (binaryRationalSumStateWord width next) := by
  let state := binaryRationalSumStateWord width q
  let input := slackContextWord state term.wire
  obtain ⟨next, hNext, _, hValue, hLenNum, hLenDen, hAdd⟩ :=
    binary_rational_add_sub_machine_computes false q term hq ht
  have hState := keep_frame_context_machine_computes state term.wire
  have hTerm := take_frame_payload_computes state term.wire
  have hCurrent := compose_poly_machines_computes _ _ _ _ _ hState (keep_padded_framed_word_computes width q.wire hFit)
  have hAdded := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCurrent hTerm) hAdd
  have hWrap := pair_output_machine_computes _ _ _ _ _ hAdded (constant_word_machine_computes input [])
  have hTicks := compose_poly_machines_computes _ _ _ _ _ hState (unary_length_machine_computes state)
  have hStateLength : state.length = width := resized_binary_word_length _ _
  rw [hStateLength] at hTicks
  exact ⟨next, hNext, hValue, hLenNum, hLenDen,
    compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hTicks hWrap)
      (resize_binary_word_machine_computes width (slackContextWord next.wire []))⟩

private theorem binary_rational_sum_fold_trace (L : ℕ) (terms : List BinaryRationalWord)
    (hTerms : ∀ term ∈ terms, term.valid ∧ term.numerator.length ≤ L ∧ term.denominator.length ≤ L)
    (q : BinaryRationalWord) (hq : q.valid) (entries : ℕ) (hCount : entries + terms.length ≤ L)
    (hBound : BinaryRationalSumBound q entries L) :
    let width := binaryRationalSumWidth L
    ∃ total : BinaryRationalWord, total.valid ∧ total.value = q.value + (terms.map BinaryRationalWord.value).sum ∧
      BinaryRationalSumBound total (entries + terms.length) L ∧
      WidthPreservingWordFold binaryRationalSumStepMachine (binaryRationalSumStateWord width q)
        (terms.map BinaryRationalWord.wire) (binaryRationalSumStateWord width total) := by
  let width := binaryRationalSumWidth L
  induction terms generalizing q entries with
  | nil =>
    refine ⟨q, hq, by simp, ?_, .nil _⟩
    simpa only [List.length_nil, Nat.add_zero] using hBound
  | cons term tail ih =>
    have hEntries : entries ≤ L := by omega
    obtain ⟨ht, htNum, htDen⟩ := hTerms term List.mem_cons_self
    obtain ⟨next, hNext, hValue, hNextNum, hNextDen, hStep⟩ :=
      binary_rational_sum_step_machine_computes width q term hq ht (hBound.fits hEntries)
    have hRest : ∀ x ∈ tail, x.valid ∧ x.numerator.length ≤ L ∧ x.denominator.length ≤ L :=
      fun x hx => hTerms x (List.mem_cons_of_mem _ hx)
    have hCountRest : entries + 1 + tail.length ≤ L := by simp only [List.length_cons] at hCount; omega
    have hBoundNext := hBound.add hEntries htNum htDen hNextNum hNextDen
    obtain ⟨total, hTotal, hSum, hSumBound, hTrace⟩ := ih hRest next hNext (entries + 1) hCountRest hBoundNext
    refine ⟨total, hTotal, ?_, ?_, .cons hStep ?_ hTrace⟩
    · simp only [List.map_cons, List.sum_cons, hSum, hValue, add_assoc]
    · simpa only [List.length_cons, show entries + (tail.length + 1) = entries + 1 + tail.length by omega] using hSumBound
    · simp only [binaryRationalSumStateWord, paddedFramedWord, resized_binary_word_length, width]

private noncomputable def binaryRationalSumWidthMachine : PolyMachine :=
  let one := mapWordMachine (fun _ => []) (unaryNatWord 1)
  let side := unarySumMachine unaryLengthMachine one
  let cube := unaryProductMachine (unaryProductMachine side side) side
  let six := mapWordMachine (fun _ => []) (unaryNatWord 6)
  let three := mapWordMachine (fun _ => []) (unaryNatWord 3)
  unarySumMachine (unaryProductMachine six cube) three

private theorem binary_rational_sum_width_machine_computes (input : Word) :
    binaryRationalSumWidthMachine.computes input (unaryNatWord (binaryRationalSumWidth input.length)) := by
  have hBase := unary_sum_machine_computes (unary_length_machine_computes input)
    (constant_word_machine_computes input (unaryNatWord 1))
  have hCube := unary_product_machine_computes (unary_product_machine_computes hBase hBase) hBase
  have hWidth := unary_sum_machine_computes
    (unary_product_machine_computes (constant_word_machine_computes input (unaryNatWord 6)) hCube)
    (constant_word_machine_computes input (unaryNatWord 3))
  simpa only [binaryRationalSumWidthMachine, binaryRationalSumWidth, pow_succ, pow_zero, one_mul] using hWidth

private theorem binary_rational_record_lengths_le_batch (q : BinaryRationalWord) (terms : List BinaryRationalWord)
    (hq : q ∈ terms) :
    q.numerator.length ≤ (wordBatch (terms.map BinaryRationalWord.wire)).length ∧
      q.denominator.length ≤ (wordBatch (terms.map BinaryRationalWord.wire)).length := by
  have h := word_length_le_of_mem_batch q.wire _ (List.mem_map_of_mem hq)
  rw [BinaryRationalWord.wire, slack_context_word_length] at h
  exact ⟨by omega, by omega⟩

private noncomputable def binaryRationalSumMachine : PolyMachine :=
  let zero := binaryRationalWordOfRat 0
  let blank := mapWordMachine (fun _ => []) (slackContextWord zero.wire [])
  let initial := composePolyMachines (pairOutputMachine binaryRationalSumWidthMachine blank) resizeBinaryWordMachine
  let identity := mapWordMachine (fun b => [b]) []
  let payload := pairOutputMachine initial identity
  composePolyMachines (composePolyMachines payload (wordFoldMachine binaryRationalSumStepMachine))
    keepFrameContextMachine

/-- Add a batch of rational records in polynomial time. The intermediate
numerator and denominator lengths fit a single declared slot throughout. -/
private theorem binary_rational_sum_machine_computes (terms : List BinaryRationalWord)
    (hTerms : ∀ q ∈ terms, q.valid) :
    ∃ total : BinaryRationalWord, total.valid ∧ total.value = (terms.map BinaryRationalWord.value).sum ∧
      binaryRationalSumMachine.computes (wordBatch (terms.map BinaryRationalWord.wire)) total.wire := by
  let input := wordBatch (terms.map BinaryRationalWord.wire)
  let L := input.length
  let width := binaryRationalSumWidth L
  let zero := binaryRationalWordOfRat 0
  have hz : BinaryRationalSumBound zero 0 L := by
    constructor <;> simp only [Nat.zero_mul, Nat.add_zero] <;> decide +kernel
  have hCount : terms.length ≤ L := by
    simpa only [List.length_map] using word_batch_nonshort (terms.map BinaryRationalWord.wire)
  have hPrepared : ∀ q ∈ terms, q.valid ∧ q.numerator.length ≤ L ∧ q.denominator.length ≤ L :=
    fun q hq => ⟨hTerms q hq, binary_rational_record_lengths_le_batch q terms hq⟩
  obtain ⟨total, hTotal, hValue, hBound, hTrace⟩ := binary_rational_sum_fold_trace L terms hPrepared zero
    (binary_rational_word_of_rat_valid _) 0 (by omega) hz
  have hWidth := binary_rational_sum_width_machine_computes input
  have hBlank := constant_word_machine_computes input (slackContextWord zero.wire [])
  have hInitial := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hWidth hBlank)
    (resize_binary_word_machine_computes width (slackContextWord zero.wire []))
  have hIdentity := map_word_machine_computes (fun b => [b]) [] input
  rw [List.flatMap_singleton', List.append_nil] at hIdentity
  have hPayload := pair_output_machine_computes _ _ _ _ _ hInitial hIdentity
  have hFold := word_fold_machine_computes _ _ _ _ hTrace
  refine ⟨total, hTotal, ?_, ?_⟩
  · simpa only [zero, binary_rational_word_of_rat_value, zero_add] using hValue
  · exact compose_poly_machines_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _ hPayload hFold)
      (keep_padded_framed_word_computes width total.wire (hBound.fits (by omega)))

end BoundedWeights.ExactLP
