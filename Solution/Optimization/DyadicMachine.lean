module

public import Solution.Optimization.DyadicSearch
public import Solution.Optimization.RationalArithmetic
import Solution.Machines.BinaryValues
import Solution.Machines.BinaryCanonical
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryArithmetic
import all Solution.Machines.WordFolds
import Solution.Machines.WordTransforms

/-! Run dyadic search against a Boolean threshold machine. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

private def dyadicWord (s : DyadicInterval) (dataWord : Word) : Word :=
  frameWord (ratWord (s.lower : ℚ)) (frameWord (ratWord (s.scale : ℚ)) dataWord)

private noncomputable def dyadicFirst : Machine := Machine.keepFrameContext
private noncomputable def dyadicScale : Machine := Machine.takeFramePayload.compose Machine.keepFrameContext
private noncomputable def dyadicData : Machine := Machine.takeFramePayload.compose Machine.takeFramePayload

private lemma runs_dyadicFirst (s : DyadicInterval) (w : Word) :
    dyadicFirst.runs (dyadicWord s w) (ratWord (s.lower : ℚ)) :=
  Machine.runs_keepFrameContext _ _

private lemma runs_dyadicScale (s : DyadicInterval) (w : Word) :
    dyadicScale.runs (dyadicWord s w) (ratWord (s.scale : ℚ)) :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload _ _)
    (Machine.runs_keepFrameContext _ _)

private lemma runs_dyadicData (s : DyadicInterval) (w : Word) :
    dyadicData.runs (dyadicWord s w) w :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload _ _)
    (Machine.runs_takeFramePayload _ _)

private noncomputable def shiftDyadic (a : ℚ) : Machine :=
  let num := (dyadicFirst.pairOutput (Machine.constantWord (ratWord a))).compose Machine.addRat
  let quotient := (num.pairOutput dyadicScale).compose Machine.divideRat
  quotient.pairOutput dyadicData

private lemma runs_shiftDyadic (a : ℚ) (s : DyadicInterval) (w : Word) (hs : 0 < s.scale) :
    (shiftDyadic a).runs (dyadicWord s w) (frameWord (ratWord (((s.lower : ℚ) + a) / s.scale)) w) := by
  let input := dyadicWord s w
  have hNum := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ (runs_dyadicFirst s w) (Machine.runs_constantWord input (ratWord a)))
    (Machine.runs_addRat (s.lower : ℚ) a)
  have hDiv := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ hNum (runs_dyadicScale s w))
    (Machine.runs_divideRat ((s.lower : ℚ) + a) (s.scale : ℚ) (by exact_mod_cast hs.ne'))
  exact Machine.runs_pairOutput _ _ input _ _ hDiv (runs_dyadicData s w)

private noncomputable def dyadicChoice (below : Bool) : Machine :=
  let two := Machine.constantWord (ratWord 2)
  let lower := (two.pairOutput dyadicFirst).compose Machine.multiplyRat
  let scale := (two.pairOutput dyadicScale).compose Machine.multiplyRat
  let shift := Machine.constantWord (ratWord (if below then 0 else 2))
  let lower' := (lower.pairOutput shift).compose Machine.addRat
  lower'.pairOutput (scale.pairOutput dyadicData)

private lemma runs_dyadicChoice (below : Bool) (s : DyadicInterval) (w : Word) :
    (dyadicChoice below).runs (dyadicWord s w) (dyadicWord (s.step below) w) := by
  let input := dyadicWord s w
  let q : ℚ := if below then 0 else 2
  have ht := Machine.runs_constantWord input (ratWord 2)
  have hFirst := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ ht (runs_dyadicFirst s w))
    (Machine.runs_multiplyRat 2 (s.lower : ℚ))
  have hSecond := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ ht (runs_dyadicScale s w))
    (Machine.runs_multiplyRat 2 (s.scale : ℚ))
  have hLower := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ hFirst (Machine.runs_constantWord input (ratWord q)))
    (Machine.runs_addRat (2 * (s.lower : ℚ)) q)
  have hOut := Machine.runs_pairOutput _ _ input _ _ hLower
    (Machine.runs_pairOutput _ _ input _ _ hSecond (runs_dyadicData s w))
  cases below <;> simpa only [dyadicChoice,input,dyadicWord,DyadicInterval.step,q,ite_true,ite_false,
    Bool.false_eq_true,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero] using hOut

private noncomputable def dyadicTick (query : Machine) : Machine :=
  Machine.keepFrameContext.compose (((shiftDyadic 1).compose query).chooseQuery (dyadicChoice true) (dyadicChoice false))

private lemma runs_dyadicTick (query : Machine) (s : DyadicInterval) (w entry : Word)
    (hs : 0 < s.scale) (below : Bool)
    (hRun : query.runs (frameWord (ratWord s.midpoint) w) [below]) :
    (dyadicTick query).runs (frameWord (dyadicWord s w) entry) (dyadicWord (s.step below) w) := by
  have hTest := Machine.runs_compose _ _ _ _ _ (runs_shiftDyadic 1 s w hs) hRun
  have hStep := Machine.runs_chooseQuery _ (dyadicChoice true) (dyadicChoice false)
    (out := dyadicWord (s.step below) w) hTest
    (fun h => by simpa only [h] using runs_dyadicChoice true s w)
    (fun h => by simpa only [h] using runs_dyadicChoice false s w)
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext _ _) hStep

private lemma ratWord_nat_length (n : ℕ) : (ratWord (n : ℚ)).length = 2*n.size + 5 := by
  simp only [ratWord,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,List.length_append,List.length_singleton]
  simp only [natWord,List.length_append,List.length_replicate,List.length_singleton,binary_digits_length]
  have hOne : (1:ℕ).size = 1 := by decide
  omega

private lemma step_size (n : ℕ) (b : Bool) : (2*n+(if b then 0 else 2)).size ≤ n.size+2 := by
  apply Nat.size_le.mpr
  rw [pow_add]
  have h := Nat.lt_size_self n
  cases b <;> simp at * <;> omega

private lemma dyadicTick_length (s : DyadicInterval) (w : Word) (below : Bool) :
    (dyadicWord (s.step below) w).length ≤ (dyadicWord s w).length + 16 := by
  have hLower : (s.step below).lower.size ≤ s.lower.size+2 := step_size s.lower below
  have hScale : (s.step below).scale.size ≤ s.scale.size+2 := by
    simpa only [DyadicInterval.step,ite_true,add_zero] using step_size s.scale true
  simp only [dyadicWord,frameWord_length,ratWord_nat_length]
  omega

private def dyadicPad : Word := List.replicate 16 true

noncomputable def Machine.dyadicSearch (query : Machine) : Machine :=
  let ticks := Machine.keepFrameContext
  let w := Machine.takeFramePayload
  let init := (Machine.constantWord (ratWord (0:ℚ))).pairOutput
    ((Machine.constantWord (ratWord (1:ℚ))).pairOutput w)
  let padding := (ticks.pairOutput (Machine.constantWord (batchEntryWord dyadicPad))).compose Machine.repeatWord
  (init.pairOutput padding).compose ((Machine.foldWords (dyadicTick query)).compose (shiftDyadic 2))

theorem Machine.runs_dyadicSearch (query : Machine) (w : Word) (x : ℚ) (k : ℕ)
    (hQuery : ∀ q : ℚ, query.runs (frameWord (ratWord q) w) [decide (x < q)]) :
    (Machine.dyadicSearch query).runs (frameWord (List.replicate k true) w)
      (frameWord (ratWord (DyadicInterval.search x k).upper) w) := by
  let t := fun j => DyadicInterval.search x j
  let trace (j : ℕ) := dyadicWord (t j) w
  have hScale (j : ℕ) : 0 < (t j).scale := by simp only [t,DyadicInterval.search_scale]; positivity
  have hTrace (a d : ℕ) : InputBoundedWordFold (dyadicTick query) (trace a)
      (List.replicate d dyadicPad) (trace (a+d)) := by
    induction d generalizing a with
    | zero => exact .nil _
    | succ d ih =>
      rw [List.replicate_succ,show a+(d+1) = (a+1)+d by omega]
      refine .cons (next := trace (a+1))
        (runs_dyadicTick query (t a) w dyadicPad (hScale a) _ (hQuery _)) ?_ (ih (a+1))
      exact dyadicTick_length (t a) w _
  have hFold := Machine.runs_foldWords_inputBounded (dyadicTick query) _ _ _ (hTrace 0 k)
  simp only [zero_add] at hFold
  let input := frameWord (List.replicate k true) w
  have hInit : ((Machine.constantWord (ratWord (0:ℚ))).pairOutput
      ((Machine.constantWord (ratWord (1:ℚ))).pairOutput Machine.takeFramePayload)).runs input (trace 0) := by
    exact Machine.runs_pairOutput _ _ input _ _ (Machine.runs_constantWord input _)
      (Machine.runs_pairOutput _ _ input _ _ (Machine.runs_constantWord input _) (Machine.runs_takeFramePayload _ _))
  have hPad := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ (Machine.runs_keepFrameContext _ _) (Machine.runs_constantWord input _))
    (Machine.runs_repeatWord k (batchEntryWord dyadicPad))
  have hBatch : (List.replicate k (batchEntryWord dyadicPad)).flatten = wordBatch (List.replicate k dyadicPad) := by
    simp only [wordBatch,List.flatMap_def,List.map_replicate]
  rw [hBatch] at hPad
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hInit hPad)
    (Machine.runs_compose _ _ _ _ _ hFold (runs_shiftDyadic 2 (t k) w (hScale k)))

end BoundedWeights
