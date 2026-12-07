module

public import Solution.Machines.FiniteLookup
public import Solution.Machines.WordFolds
public import Solution.Paths.MomentSeeds
import Solution.Machines.BinaryCanonical
import Solution.Machines.BinaryDivision
import Solution.Machines.BinaryMultiplication
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.PowerOfTwoEncoding
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordTransforms

/-! Exact lookup arithmetic in the field whose size is fixed by the layer count. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

noncomputable def Machine.powerDigit (width : ℕ) : Machine :=
  let index := Machine.keepFrameContext
  let value := Machine.takeFramePayload.compose Machine.keepFrameContext
  let power := (index.compose (Machine.unaryLengthAffine width 0)).compose
    (Machine.encodePowerOfTwo.compose Machine.keepFrameContext)
  let quot := (value.pairOutput power).compose (Machine.divideBinary.compose Machine.keepFrameContext)
  let base := Machine.constantWord (Computability.encodeNat (2^width))
  (quot.pairOutput base).compose ((Machine.divideBinary.compose Machine.takeFramePayload).compose Machine.frameEntry)

theorem Machine.runs_powerDigit (width j n : ℕ) :
    (Machine.powerDigit width).runs (frameWord (List.replicate j true) (natWord n))
      (natWord (n / (2^width)^j % 2^width)) := by
  let index := List.replicate j true
  let w := frameWord index (natWord n)
  let a := Computability.encodeNat n
  let b := Computability.encodeNat (2^(j*width))
  let base := Computability.encodeNat (2^width)
  have frameNat (v : ℕ) : frameWord (Computability.encodeNat v) [] = natWord v := by
    simp [frameWord,natWord,List.append_assoc]
  have hValue := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload index (natWord n))
    (frameNat n ▸ Machine.runs_keepFrameContext a [])
  have hLength := Machine.runs_unaryLengthAffine width 0 index
  simp only [index,List.length_replicate, Nat.add_zero] at hLength
  have hPower := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext index (natWord n)) hLength
  have hb := Machine.runs_encodePowerOfTwo (j*width)
  rw [← frameNat] at hb
  have hDivisor := Machine.runs_compose _ _ _ _ _ hPower
    (Machine.runs_compose _ _ _ _ _ hb (Machine.runs_keepFrameContext b []))
  have hbpos : 0 < binaryValue b := by rw [show b = _ from rfl,binaryValue_encode]; positivity
  have hQ := Machine.runs_divideBinary a b hbpos
  simp only [a,b,binaryValue_encode] at hQ
  have powerEq : 2^(j*width) = ((2:ℕ)^width)^j := by rw [← pow_mul,mul_comm j width]
  let quotient := Computability.encodeNat (n / (2^width)^j)
  let residue := Computability.encodeNat (n % (2^width)^j)
  have hGet := Machine.runs_keepFrameContext quotient residue
  simp only [quotient,residue,← powerEq] at hGet
  have hQuot := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hValue hDivisor)
    (Machine.runs_compose _ _ _ _ _ hQ hGet)
  rw [powerEq] at hQuot
  have hBase := Machine.runs_constantWord w base
  have hBasePos : 0 < binaryValue base := by rw [show base = _ from rfl,binaryValue_encode]; positivity
  have hm := Machine.runs_divideBinary quotient base hBasePos
  simp only [quotient,base,binaryValue_encode] at hm
  have hr := Machine.runs_takeFramePayload
    (Computability.encodeNat (n / (2^width)^j / 2^width))
    (Computability.encodeNat (n / (2^width)^j % 2^width))
  have hf := Machine.runs_frameEntry (Computability.encodeNat (n / (2^width)^j % 2^width))
  rw [frameNat] at hf
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hQuot hBase)
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hm hr) hf)

private lemma codeDigitsLength {r : ℕ} (d : Fin (2^r)) :
    (Computability.encodeNat d.val).length ≤ r := by
  rw [binary_digits_length,Nat.size_le]
  exact d.isLt

@[expose] def paddedDigit {r : ℕ} (d : Fin (2^r)) : Word :=
  let bits := Computability.encodeNat d.val
  bits ++ List.replicate (r - bits.length) false

lemma paddedDigit_length {r : ℕ} (d : Fin (2^r)) : (paddedDigit d).length = r := by
  simp only [paddedDigit,List.length_append,List.length_replicate]
  have h := codeDigitsLength d
  omega

@[expose] def fieldWord {F : Type} {r : ℕ} (code : F ≃ Fin (2^r)) (x : F) : Word := paddedDigit (code x)

private lemma paddedDigit_value {r : ℕ} (d : Fin (2^r)) : binaryValue (paddedDigit d) = d.val := by
  simp only [paddedDigit,binary_word_value_padding,binaryValue_encode]

noncomputable def Machine.decodePaddedDigit : Machine := Machine.canonicalBinary.compose Machine.frameEntry

theorem Machine.runs_decodePaddedDigit {r : ℕ} (d : Fin (2^r)) :
    Machine.decodePaddedDigit.runs (paddedDigit d) (natWord d.val) := by
  have h := Machine.runs_frameBinaryNat (paddedDigit d)
  rwa [paddedDigit_value] at h

/-- Add two fixed-width field elements. -/
noncomputable def Machine.fieldAdd {F : Type} [Add F] {r : ℕ} (code : F ≃ Fin (2^r)) : Machine :=
  let a := Machine.keepFrameContext.compose Machine.decodePaddedDigit
  let b := Machine.takeFramePayload.compose Machine.decodePaddedDigit
  Machine.finiteDispatch a (fun i => Machine.finiteDispatch b (fun j =>
    Machine.constantWord (fieldWord code (code.symm i + code.symm j))))

theorem Machine.runs_fieldAdd {F : Type} [Add F] {r : ℕ} (code : F ≃ Fin (2^r)) (a b : F) :
    (Machine.fieldAdd code).runs (frameWord (fieldWord code a) (fieldWord code b)) (fieldWord code (a+b)) := by
  let w := frameWord (fieldWord code a) (fieldWord code b)
  have ha := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (fieldWord code a) (fieldWord code b))
    (Machine.runs_decodePaddedDigit (code a))
  have hb := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (fieldWord code a) (fieldWord code b))
    (Machine.runs_decodePaddedDigit (code b))
  exact Machine.runs_finiteDispatch _ _ (code a) ha (Machine.runs_finiteDispatch _ _ (code b) hb
    (by simpa only [Equiv.symm_apply_apply] using Machine.runs_constantWord w (fieldWord code (a+b))))

/-- Apply the two coefficients corresponding to one site coordinate. -/
noncomputable def Machine.fieldMoment {F : Type} [Field F] {r : ℕ} (code : F ≃ Fin (2^r)) : Machine :=
  let x := Machine.keepFrameContext
  let dataWord := Machine.takeFramePayload
  let a := dataWord.compose Machine.keepFrameContext
  let b := dataWord.compose Machine.takeFramePayload
  Machine.finiteDispatch x (fun i => Machine.finiteDispatch a (fun j => Machine.finiteDispatch b (fun k =>
    Machine.constantWord (fieldWord code (code.symm j * code.symm i + code.symm k * (code.symm i)^2)))))

theorem Machine.runs_fieldMoment {F : Type} [Field F] {r : ℕ} (code : F ≃ Fin (2^r)) (x a b : F) :
    (Machine.fieldMoment code).runs (frameWord (natWord (code x).val) (frameWord (natWord (code a).val) (natWord (code b).val)))
      (fieldWord code (a*x + b*x^2)) := by
  let X := natWord (code x).val
  let A := natWord (code a).val
  let B := natWord (code b).val
  let w := frameWord X (frameWord A B)
  have hx := Machine.runs_keepFrameContext X (frameWord A B)
  have hd := Machine.runs_takeFramePayload X (frameWord A B)
  have ha := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext A B)
  have hb := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload A B)
  exact Machine.runs_finiteDispatch _ _ (code x) hx (Machine.runs_finiteDispatch _ _ (code a) ha
    (Machine.runs_finiteDispatch _ _ (code b) hb (by
      simpa only [Equiv.symm_apply_apply] using Machine.runs_constantWord w (fieldWord code (a*x + b*x^2)))))

noncomputable def Machine.fieldFinish {F : Type} {r l : ℕ} (code : F ≃ Fin (2^r)) (project : F ≃ Fin l × Bool) :
    Machine :=
  Machine.finiteDispatch Machine.decodePaddedDigit (fun i =>
    let t := project (code.symm i)
    Machine.constantWord (natWord t.1.val ++ [t.2]))

theorem Machine.runs_fieldFinish {F : Type} {r l : ℕ} (code : F ≃ Fin (2^r)) (project : F ≃ Fin l × Bool) (a : F) :
    (Machine.fieldFinish code project).runs (fieldWord code a) (natWord (project a).1.val ++ [(project a).2]) :=
  Machine.runs_finiteDispatch _ _ (code a) (Machine.runs_decodePaddedDigit (code a)) (by
    simpa only [Equiv.symm_apply_apply] using Machine.runs_constantWord (fieldWord code a) (natWord (project a).1.val ++ [(project a).2]))

theorem Machine.runs_fieldSum {F : Type} [AddCommMonoid F] {r : ℕ} (code : F ≃ Fin (2^r))
    (a : F) (xs : List F) :
    (Machine.foldWords (Machine.fieldAdd code)).runs (frameWord (fieldWord code a) (wordBatch (xs.map (fieldWord code))))
      (fieldWord code (a + xs.sum)) := by
  apply Machine.runs_foldWords
  induction xs generalizing a with
  | nil => simpa only [List.map_nil,List.sum_nil,add_zero] using
      (WordFoldTrace.nil (m := Machine.fieldAdd code) (width := fun before _ after => before = after) (fieldWord code a))
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,← add_assoc]
    refine .cons (Machine.runs_fieldAdd code a x) ?_ (ih (a+x))
    exact (paddedDigit_length _).trans (paddedDigit_length _).symm

end BoundedWeights
