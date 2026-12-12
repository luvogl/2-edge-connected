module

public import Solution.Paths.FieldEncoding
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms

/-! Evaluate a site's fixed-field polynomial and write its layer and orientation. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

private def coordinateValue {F : Type} [Field F] {r : ℕ} (code : F ≃ Fin (2^r)) (rank seed j : ℕ) : F :=
  let pos : 0 < (2:ℕ)^r := pow_pos (by decide) _
  let x := fieldDigit code pos rank j
  let a := fieldDigit code pos seed (1+2*j)
  let b := fieldDigit code pos seed (1+2*j+1)
  a*x + b*x^2

private noncomputable def coordinateOutput {F : Type} [Field F] {r : ℕ} (code : F ≃ Fin (2^r)) : Machine :=
  let j := Machine.keepFrameContext
  let records := Machine.takeFramePayload
  let rank := records.compose Machine.keepFrameContext
  let seed := records.compose Machine.takeFramePayload
  let x := (j.pairOutput rank).compose (Machine.powerDigit r)
  let a := ((j.compose (Machine.unaryLengthAffine 2 1)).pairOutput seed).compose (Machine.powerDigit r)
  let b := ((j.compose (Machine.unaryLengthAffine 2 2)).pairOutput seed).compose (Machine.powerDigit r)
  ((x.pairOutput (a.pairOutput b)).compose (Machine.fieldMoment code)).compose Machine.frameEntry

private lemma runs_coordinateOutput {F : Type} [Field F] {r : ℕ} (code : F ≃ Fin (2^r)) (rank seed j : ℕ) :
    (coordinateOutput code).runs (frameWord (List.replicate j true) (frameWord (natWord rank) (natWord seed)))
      (batchEntryWord (fieldWord code (coordinateValue code rank seed j))) := by
  let I := List.replicate j true
  let R := natWord rank
  let S := natWord seed
  let w := frameWord I (frameWord R S)
  let pos : 0 < (2:ℕ)^r := pow_pos (by decide) _
  let x := fieldDigit code pos rank j
  let a := fieldDigit code pos seed (1+2*j)
  let b := fieldDigit code pos seed (1+2*j+1)
  have hI := Machine.runs_keepFrameContext I (frameWord R S)
  have hData := Machine.runs_takeFramePayload I (frameWord R S)
  have hR := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_keepFrameContext R S)
  have hS := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_takeFramePayload R S)
  have hA := Machine.runs_unaryLengthAffine 2 1 I
  have hB := Machine.runs_unaryLengthAffine 2 2 I
  simp only [I,List.length_replicate,mul_comm j 2,add_comm (2*j) 1] at hA
  have hBForm : j*2+2 = 1+2*j+1 := by omega
  simp only [I,List.length_replicate,hBForm] at hB
  have hPairA := Machine.runs_pairOutput _ _ w _ _ (Machine.runs_compose _ _ _ _ _ hI hA) hS
  have hPairB := Machine.runs_pairOutput _ _ w _ _ (Machine.runs_compose _ _ _ _ _ hI hB) hS
  have hX₀ := Machine.runs_powerDigit r j rank
  have hA₀ := Machine.runs_powerDigit r (1+2*j) seed
  have hB₀ := Machine.runs_powerDigit r (1+2*j+1) seed
  have hCode (n k : ℕ) : (code (fieldDigit code pos n k)).val = n/(2^r)^k % 2^r := by
    simp [fieldDigit]
  have hX := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hI hR) hX₀
  have hCa := Machine.runs_compose _ _ _ _ _ hPairA hA₀
  have hCb := Machine.runs_compose _ _ _ _ _ hPairB hB₀
  have hm := Machine.runs_fieldMoment code x a b
  simp only [x,a,b,hCode] at hm
  have hOut := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hX
    (Machine.runs_pairOutput _ _ w _ _ hCa hCb)) hm
  exact Machine.runs_compose _ _ _ _ _ hOut (by
    simpa only [batchEntryWord,frameWord,List.append_nil,coordinateValue] using
      Machine.runs_frameEntry (fieldWord code (coordinateValue code rank seed j)))

private noncomputable def constantCoefficient {F : Type} {r : ℕ} (code : F ≃ Fin (2^r)) : Machine :=
  let n := Machine.takeFramePayload.compose Machine.takeFramePayload
  let digit := ((Machine.constantWord []).pairOutput n).compose (Machine.powerDigit r)
  Machine.finiteDispatch digit (fun a => Machine.constantWord (fieldWord code (code.symm a)))

private lemma runs_constantCoefficient {F : Type} {r : ℕ} (code : F ≃ Fin (2^r)) (d rank seed : ℕ) :
    (constantCoefficient code).runs (frameWord (List.replicate d true) (frameWord (natWord rank) (natWord seed)))
      (fieldWord code (fieldDigit code (pow_pos (by decide : 0 < 2) _) seed 0)) := by
  let I := List.replicate d true
  let S := natWord seed
  let R := natWord rank
  let w := frameWord I (frameWord R S)
  let a := fieldDigit code (pow_pos (by decide : 0 < 2) _) seed 0
  have hn := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload I (frameWord R S))
    (Machine.runs_takeFramePayload R S)
  have hd := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ (Machine.runs_constantWord w []) hn)
    (Machine.runs_powerDigit r 0 seed)
  have hd' : (((Machine.constantWord []).pairOutput (Machine.takeFramePayload.compose Machine.takeFramePayload)).compose
      (Machine.powerDigit r)).runs w (natWord (code a).val) := by
    simpa only [a,fieldDigit,Equiv.apply_symm_apply] using hd
  exact Machine.runs_finiteDispatch _ _ (code a) hd' (by
    simpa only [Equiv.symm_apply_apply] using Machine.runs_constantWord w (fieldWord code a))

noncomputable def Machine.momentVertex {F : Type} [Field F] {r l : ℕ}
    (code : F ≃ Fin (2^r)) (project : F ≃ Fin l × Bool) : Machine :=
  ((constantCoefficient code).pairOutput (Machine.indexedBatch (coordinateOutput code))).compose
    ((Machine.foldWords (Machine.fieldAdd code)).compose (Machine.fieldFinish code project))

theorem Machine.runs_momentVertex {F : Type} [Field F] {r l : ℕ}
    (code : F ≃ Fin (2^r)) (project : F ≃ Fin l × Bool) (d rank seed : ℕ) :
    let pos : 0 < (2:ℕ)^r := pow_pos (by decide) _
    let t := project (momentEvaluation (fun _ : Unit => fun j : Fin d => fieldDigit code pos rank j.val)
      (momentCoefficients code pos d seed) ())
    (Machine.momentVertex code project).runs (frameWord (List.replicate d true) (frameWord (natWord rank) (natWord seed)))
      (natWord t.1.val ++ [t.2]) := by
  let pos : 0 < (2:ℕ)^r := pow_pos (by decide) _
  let xs := List.ofFn (fun j : Fin d => coordinateValue code rank seed j.val)
  let a := fieldDigit code pos seed 0
  let x := fun j : Fin d => fieldDigit code pos rank j.val
  let value := momentEvaluation (fun _ : Unit => x) (momentCoefficients code pos d seed) ()
  let w := frameWord (List.replicate d true) (frameWord (natWord rank) (natWord seed))
  have hValue : value = a + xs.sum := by
    rw [show value = _ from momentEvaluation_apply _ _ _]
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Finset.sum_singleton,
      Fintype.univ_punit,Fintype.sum_bool,momentFeature,momentCoefficients,momentIndexCode_constant,
      momentIndexCode_coordinate,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,mul_one]
    simp only [xs,a,List.sum_ofFn,coordinateValue,x,add_comm]
  have hx := Machine.runs_indexedBatch (coordinateOutput code) d (frameWord (natWord rank) (natWord seed)) _
    (fun j => runs_coordinateOutput code rank seed j.val)
  have hWord : (List.ofFn fun j : Fin d => batchEntryWord (fieldWord code (coordinateValue code rank seed j.val))).flatten =
      wordBatch (xs.map (fieldWord code)) := by
    simp only [xs,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def]
  rw [hWord] at hx
  have hf := Machine.runs_fieldSum code a xs
  rw [← hValue] at hf
  exact Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ (runs_constantCoefficient code d rank seed) hx)
    (Machine.runs_compose _ _ _ _ _ hf (Machine.runs_fieldFinish code project value))

end BoundedWeights
