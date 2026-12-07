module

public import Solution.Machines.BinaryCanonical
import Solution.Machines.BinaryComparison
import Solution.Machines.BinarySubtraction
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FrameOperations
import Solution.Machines.MaskSelection
import Solution.Machines.WordFolds

/-! Long division in a fixed-width remainder register. -/

public section
set_option autoImplicit false

namespace BoundedWeights

private def divisionState (den rem quo : Word) : Word := frameWord (frameWord den rem) quo

private noncomputable def divisionBit : Machine :=
  let old := Machine.keepFrameContext
  let pair := old.compose Machine.keepFrameContext
  let den := pair.compose Machine.keepFrameContext
  let rem := pair.compose Machine.takeFramePayload
  let quo := old.compose Machine.takeFramePayload
  let shift := Machine.takeFramePayload.concatOutput rem
  let div := den.compose (Machine.mapWord (fun b => [b]) [false])
  let args := shift.pairOutput div
  let less := args.compose Machine.lessBinary
  let difference := args.compose Machine.subtractBinary
  let chosen := Machine.selectMaskQuery less shift difference
  let width := den.compose (Machine.mapWord (fun _ => [true]) [])
  let next := (width.pairOutput chosen).compose Machine.takeCountedPrefix
  (den.pairOutput next).pairOutput (less.negateBit.concatOutput quo)

private lemma runs_divisionBit (den rem quo : Word) (b : Bool)
    (hLen : rem.length = den.length) (hR : binaryValue rem < binaryValue den) :
    ∃ r : Word, r.length = den.length ∧
      binaryValue r < binaryValue den ∧
      binaryValue r + binaryValue den *
          (!decide (binaryValue (b :: rem) < binaryValue den)).toNat = binaryValue (b :: rem) ∧
      divisionBit.runs (frameWord (divisionState den rem quo) [b])
        (divisionState den r ((!decide (binaryValue (b :: rem) < binaryValue den)) :: quo)) := by
  let pair := frameWord den rem
  let state := divisionState den rem quo
  let input := frameWord state [b]
  let current := b :: rem
  let divisor := den ++ [false]
  let lt := decide (binaryValue current < binaryValue den)
  have hOld := Machine.runs_keepFrameContext state [b]
  have hBit := Machine.runs_takeFramePayload state [b]
  have hPair := Machine.runs_compose _ _ _ _ _ hOld (Machine.runs_keepFrameContext pair quo)
  have hQuo := Machine.runs_compose _ _ _ _ _ hOld (Machine.runs_takeFramePayload pair quo)
  have hDen := Machine.runs_compose _ _ _ _ _ hPair (Machine.runs_keepFrameContext den rem)
  have hRem := Machine.runs_compose _ _ _ _ _ hPair (Machine.runs_takeFramePayload den rem)
  have hShift := Machine.runs_concatOutput _ _ input _ _ hBit hRem
  have hCurrent : [b] ++ rem = current := rfl
  rw [hCurrent] at hShift
  have hMap := Machine.runs_mapWord (fun b => [b]) [false] den
  rw [List.flatMap_singleton'] at hMap
  have hDivisor := Machine.runs_compose _ _ _ _ _ hDen hMap
  have hArgs := Machine.runs_pairOutput _ _ input _ _ hShift hDivisor
  have hV : binaryValue divisor = binaryValue den := binary_word_value_padding den 1
  have hCmp := Machine.runs_lessBinary current divisor
  rw [hV] at hCmp
  have hLess := Machine.runs_compose _ _ _ _ _ hArgs hCmp
  have hWidths : current.length = divisor.length := by simp [current,divisor,hLen]
  obtain ⟨diff,hDiffLen,hDiff,hDiffRun⟩ := Machine.runs_subtractBinary current divisor hWidths
  have hDifference := Machine.runs_compose _ _ _ _ _ hArgs hDiffRun
  have hChoose := Machine.runs_selectMaskQuery _ _ _ hLess hShift hDifference hDiffLen.symm
  let chosen := if lt then current else diff
  have hChosenLen : chosen.length = den.length+1 := by
    simp only [chosen]
    split
    · simp [current,hLen]
    · simp [hDiffLen,current,hLen]
  have hSmall : binaryValue current < 2 * binaryValue den := by
    have hbit : b.toNat ≤ 1 := by cases b <;> decide
    rw [show binaryValue current = 2 * binaryValue rem + b.toNat by rfl]
    omega
  have hSpec : binaryValue chosen < binaryValue den ∧ binaryValue chosen + binaryValue den * (!lt).toNat =
      binaryValue current := by
    by_cases h : binaryValue current < binaryValue den
    · simp [chosen,lt,h]
    · have hValue := hDiff (hV.symm ▸ Nat.le_of_not_gt h)
      rw [hV] at hValue
      simp only [chosen,lt,decide_eq_false h,Bool.false_eq_true,ite_false,Bool.not_false,Bool.toNat_true,Nat.mul_one]
      omega
  let r := chosen.take den.length
  have hRlen : r.length = den.length := List.length_take_of_le (by omega)
  have hRval : binaryValue r = binaryValue chosen := by
    have hSize : (binaryValue chosen).size ≤ den.length :=
      Nat.size_le.mpr (hSpec.1.trans (binary_word_value_lt_pow den))
    have he := binaryValue_canonical_padding chosen
    have hLen' : (Computability.encodeNat (binaryValue chosen)).length ≤ den.length := by rwa [binary_digits_length]
    change binaryValue (chosen.take den.length) = binaryValue chosen
    conv_lhs => rw [he]
    rw [List.take_append,List.take_of_length_le hLen',List.take_replicate,binary_word_value_padding,binaryValue_encode]
  have hWidth := Machine.runs_mapWord (fun _ => [true]) [] den
  rw [← List.map_eq_flatMap,List.map_const',List.append_nil] at hWidth
  have hToWidth := Machine.runs_compose _ _ _ _ _ hDen hWidth
  have hCrop := Machine.runs_takeCountedPrefix r (chosen.drop den.length)
  rw [hRlen,show r ++ chosen.drop den.length = chosen from List.take_append_drop _ _] at hCrop
  have hNext := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hToWidth hChoose) hCrop
  have hQuot := Machine.runs_concatOutput _ _ input _ _ (Machine.runs_negateBit _ hLess) hQuo
  refine ⟨r,hRlen,hRval.symm ▸ hSpec.1,hRval.symm ▸ hSpec.2,?_⟩
  exact Machine.runs_pairOutput _ _ input _ _
    (Machine.runs_pairOutput _ _ input _ _ hDen hNext) hQuot

private lemma division_trace (den bits rem quo : Word) (hLen : rem.length = den.length)
    (hR : binaryValue rem < binaryValue den) :
    ∃ r q, binaryValue r < binaryValue den ∧
      binaryValue q * binaryValue den + binaryValue r =
        bits.foldl (fun n b => 2*n + b.toNat) (binaryValue quo * binaryValue den + binaryValue rem) ∧
      InputBoundedWordFold divisionBit (divisionState den rem quo) (bits.map fun b => [b]) (divisionState den r q) := by
  induction bits generalizing rem quo with
  | nil => exact ⟨rem,quo,hR,rfl,.nil _⟩
  | cons b rest ih =>
    obtain ⟨re,hRe,hLess,hEq,hRun⟩ := runs_divisionBit den rem quo b hLen hR
    let qNext := (!decide (binaryValue (b :: rem) < binaryValue den)) :: quo
    obtain ⟨r,q,hRend,hVal,hTrace⟩ := ih re qNext hRe hLess
    refine ⟨r,q,hRend,?_,WordFoldTrace.cons hRun ?_ hTrace⟩
    · rw [List.foldl_cons, hVal]
      apply congrArg (fun n => rest.foldl (fun n b => 2*n + b.toNat) n)
      let bit := !decide (binaryValue (b :: rem) < binaryValue den)
      change binaryValue re + binaryValue den * bit.toNat = 2 * binaryValue rem + b.toNat at hEq
      change (2*binaryValue quo + bit.toNat)*binaryValue den + binaryValue re = _
      rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm bit.toNat]
      omega
    · simp [divisionState,frameWord_length,hLen,hRe]
      omega

private noncomputable def divisionInput : Machine :=
  let den := Machine.takeFramePayload
  let zero := den.compose (Machine.mapWord (fun _ => [false]) [])
  let state := (den.pairOutput zero).compose Machine.frameEntry
  let bits := (Machine.keepFrameContext.compose (Machine.reverseAppend [])).compose
    (Machine.mapWord (fun b => batchEntryWord [b]) [])
  state.pairOutput bits

private lemma runs_divisionInput (num den : Word) :
    divisionInput.runs (frameWord num den)
      (frameWord (divisionState den (List.replicate den.length false) []) (wordBatch (num.reverse.map fun b => [b]))) := by
  let input := frameWord num den
  let zeros := List.replicate den.length false
  have hD := Machine.runs_takeFramePayload num den
  have hZeros := Machine.runs_mapWord (fun _ => [false]) [] den
  rw [← List.map_eq_flatMap,List.map_const',List.append_nil] at hZeros
  have hZero := Machine.runs_compose _ _ _ _ _ hD hZeros
  have hState := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hD hZero)
    (Machine.runs_frameEntry (frameWord den zeros))
  have hRev := Machine.runs_reverseAppend [] num
  rw [List.append_nil] at hRev
  have hBits := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext num den) hRev
  have hBatch := Machine.runs_mapWord (fun b => batchEntryWord [b]) [] num.reverse
  have hWord : num.reverse.flatMap (fun b => batchEntryWord [b]) ++ [] =
      wordBatch (num.reverse.map fun b => [b]) := by simp only [List.append_nil,wordBatch,List.flatMap_map]
  rw [hWord] at hBatch
  exact Machine.runs_pairOutput _ _ input _ _ hState (Machine.runs_compose _ _ _ _ _ hBits hBatch)

private noncomputable def divisionOutput : Machine :=
  let q := Machine.takeFramePayload.compose Machine.canonicalBinary
  let r := (Machine.keepFrameContext.compose Machine.takeFramePayload).compose Machine.canonicalBinary
  q.pairOutput r

/-- Output canonical binary quotient and remainder for a positive divisor. -/
noncomputable def Machine.divideBinary : Machine :=
  divisionInput.compose ((Machine.foldWords divisionBit).compose divisionOutput)

theorem Machine.runs_divideBinary (num den : Word) (hDen : 0 < binaryValue den) :
    Machine.divideBinary.runs (frameWord num den)
      (frameWord (Computability.encodeNat (binaryValue num / binaryValue den))
        (Computability.encodeNat (binaryValue num % binaryValue den))) := by
  let zeros := List.replicate den.length false
  have hzero : binaryValue zeros = 0 := by simpa only [zeros,List.nil_append,binaryValue] using binary_word_value_padding [] den.length
  obtain ⟨r,q,hR,hValue,hTrace⟩ := division_trace den num.reverse zeros [] (by simp [zeros]) (hzero.symm ▸ hDen)
  have hRev : ∀ w : Word, w.reverse.foldl (fun n b => 2*n + b.toNat) 0 = binaryValue w := by
    intro w
    rw [List.foldl_reverse]
    induction w with
    | nil => rfl
    | cons b w ih => simp only [List.foldr_cons,binaryValue_cons,ih]
  simp only [binaryValue,Nat.zero_mul,hzero,Nat.zero_add,hRev] at hValue
  have hr : binaryValue num % binaryValue den = binaryValue r := by
    rw [← hValue,Nat.mul_comm (binaryValue q),Nat.mul_add_mod,Nat.mod_eq_of_lt hR]
  have hq : binaryValue num / binaryValue den = binaryValue q := by
    have hh := Nat.div_add_mod (binaryValue num) (binaryValue den)
    rw [hr,← hValue] at hh
    have he : binaryValue den * ((binaryValue q * binaryValue den + binaryValue r) / binaryValue den) =
        binaryValue den * binaryValue q := by rw [Nat.mul_comm (binaryValue den) (binaryValue q)] at *; omega
    rw [← hValue]
    exact Nat.eq_of_mul_eq_mul_left hDen he
  have hFold := Machine.runs_foldWords_inputBounded _ _ _ _ hTrace
  let state := divisionState den r q
  have hR := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (frameWord den r) q) (Machine.runs_takeFramePayload den r)
  have hOut := Machine.runs_pairOutput _ _ state _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (frameWord den r) q) (Machine.runs_canonicalBinary q))
    (Machine.runs_compose _ _ _ _ _ hR (Machine.runs_canonicalBinary r))
  rw [← hq,← hr] at hOut
  exact Machine.runs_compose _ _ _ _ _ (runs_divisionInput num den) (Machine.runs_compose _ _ _ _ _ hFold hOut)

end BoundedWeights
