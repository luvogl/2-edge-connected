module

public import Solution.Machines.IndexedMinimum
import Solution.Optimization.ResidueTest
import Solution.Machines.Conditional
import Solution.Machines.FrameFields
import Solution.Machines.FrameOperations
import Solution.Machines.Composition
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Return the minimum or maximum selected index of a nonempty mask. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

private noncomputable def extremumScore (greatest : Bool) : Machine :=
  let index := Machine.keepFrameContext.compose Machine.unaryRat
  let width := (Machine.frameField 1).compose Machine.unaryRat
  let mask := Machine.dropFrameFields 2
  let test := (Machine.keepFrameContext.pairOutput mask).compose Machine.bitAt
  let negative := ((Machine.mapWord (fun _ => []) (ratWord 0)).pairOutput index).compose Machine.subtractRat
  let selected := if greatest then negative else index
  test.chooseQuery selected width

private theorem runs_extremumScore (greatest : Bool) {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (extremumScore greatest).runs (frameWord (List.replicate i.val true) (frameWord (List.replicate n true) (setWord A)))
      (ratWord (if i ∈ A then if greatest then -(i.val : ℚ) else i.val else n)) := by
  let I := List.replicate i.val true
  let N := List.replicate n true
  let w := frameFields [I,N] (setWord A)
  have hi := Machine.runs_keepFrameContext I (frameWord N (setWord A))
  have hm := Machine.runs_dropFrameFields [I,N] (setWord A) 2 (by simp)
  have hN := Machine.runs_frameField [I,N] (setWord A) 1 (by simp)
  have hv := Machine.runs_compose _ _ w _ _ hi (Machine.runs_unaryRat i.val)
  have hn := Machine.runs_compose _ _ w _ _ hN (Machine.runs_unaryRat n)
  have hAt := Machine.runs_bitAt (setWord A) i.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hAt
  have ht := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hi hm) hAt
  have hzero := Machine.runs_mapWord (fun _ => []) (ratWord 0) w
  have hnil : w.flatMap (fun _ => ([] : Word)) = [] := by simp
  rw [hnil,List.nil_append] at hzero
  have hneg := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hzero hv)
    (Machine.runs_subtractRat 0 i.val)
  rw [zero_sub] at hneg
  unfold extremumScore
  apply Machine.runs_chooseQuery _ _ _ ht
  · intro ht
    simp only [ite_eq_left (of_decide_eq_true ht)]
    cases greatest <;> first | exact hv | exact hneg
  · intro ht
    simpa only [ite_eq_right (of_decide_eq_false ht)] using hn

noncomputable def Machine.maskExtremum (greatest : Bool) : Machine :=
  let retainCount := (Machine.unaryLengthAffine 1 0).pairOutput Machine.identityWord
  let duplicateCount := Machine.keepFrameContext.pairOutput Machine.identityWord
  retainCount.compose (duplicateCount.compose (Machine.indexedMinimum (extremumScore greatest) Machine.keepFrameContext))

theorem Machine.runs_maskExtremum (greatest : Bool) {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) :
    ∃ i ∈ A, (∀ j ∈ A, if greatest then j ≤ i else i ≤ j) ∧
      (Machine.maskExtremum greatest).runs (setWord A) (List.replicate i.val true) := by
  let N := List.replicate n true
  let w := setWord A
  let W := frameWord N w
  let q (i : Fin n) : ℚ := if i ∈ A then if greatest then -(i.val : ℚ) else i.val else n
  have hn : 0 < n := by obtain ⟨i,_⟩ := hA; exact i.pos
  have hlen := Machine.runs_unaryLengthAffine 1 0 w
  have hw : w.length = n := by simp [w,setWord]
  rw [hw,mul_one,add_zero] at hlen
  have hctx := Machine.runs_pairOutput _ _ w _ _ hlen (Machine.runs_identityWord w)
  have hparams := Machine.runs_pairOutput _ _ W _ _ (Machine.runs_keepFrameContext N w) (Machine.runs_identityWord W)
  obtain ⟨i,hi,hbest⟩ := Machine.runs_indexedMinimum (extremumScore greatest) Machine.keepFrameContext hn W q
    (fun i => List.replicate i.val true) (runs_extremumScore greatest A)
    (fun i => Machine.runs_keepFrameContext (List.replicate i.val true) W)
  have hI : i ∈ A := by
    by_contra hI
    obtain ⟨j,hj⟩ := hA
    have hb := hi j
    have hjn : (j.val : ℚ) < n := by exact_mod_cast j.isLt
    have hj0 : (0 : ℚ) ≤ j.val := by positivity
    have hnp : (0 : ℚ) < n := by exact_mod_cast hn
    simp only [q,ite_eq_right hI,ite_eq_left hj] at hb
    cases greatest <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hb <;> linarith only [hb,hjn,hj0,hnp]
  refine ⟨i,hI,?_,Machine.runs_compose _ _ w _ _ hctx (Machine.runs_compose _ _ W _ _ hparams hbest)⟩
  intro j hj
  have he := hi j
  simp only [q,ite_eq_left hI,ite_eq_left hj] at he
  cases greatest
  · simp only [Bool.false_eq_true,ite_false] at he ⊢
    exact_mod_cast he
  · simp only [ite_true,neg_le_neg_iff] at he ⊢
    exact_mod_cast he

end WeightedECSS
