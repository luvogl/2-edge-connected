module

public import Solution.Machines.BoundedIndices
public import Solution.Machines.Framing
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.WordTransforms

/-! Decode the two bounded binary endpoint fields of a trimmed edge row. -/

public section
set_option autoImplicit false

namespace BoundedWeights

noncomputable def Machine.takeUnaryField : Machine :=
  Machine.takeUnaryPrefix.compose (Machine.reverseAppend [false])

theorem Machine.runs_takeUnaryField (i : ℕ) (w : Word) :
    Machine.takeUnaryField.runs (unaryIndexWord i ++ w) (unaryIndexWord i) := by
  refine Machine.runs_compose _ _ _ (List.replicate i true) _ ?_ ?_
  · simpa [unaryIndexWord,List.append_assoc] using Machine.runs_takeUnaryPrefix i w
  · simpa [unaryIndexWord] using Machine.runs_reverseAppend [false] (List.replicate i true)

private noncomputable def decodeSecond : Machine :=
  ((Machine.takeUnaryField.pairOutput Machine.dropUnaryPrefix).compose
    boundedBinaryIndexMachine.mapFramePayload).compose Machine.dropUnaryPrefix

private lemma runs_decodeSecond (a b : ℕ) (w : Word) (hb : b ≤ w.length) :
    decodeSecond.runs (unaryIndexWord a ++ (natWord b ++ w)) (unaryIndexWord a ++ (unaryIndexWord b ++ w)) := by
  have hp : (Machine.takeUnaryField.pairOutput Machine.dropUnaryPrefix).runs (unaryIndexWord a ++ (natWord b ++ w))
      (frameWord (unaryIndexWord a) (natWord b ++ w)) := by
    apply Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_takeUnaryField a (natWord b ++ w))
    simpa [unaryIndexWord,List.append_assoc] using Machine.runs_dropUnaryPrefix a (natWord b ++ w)
  have hg := Machine.runs_mapFramePayload _ (unaryIndexWord a) (Machine.runs_boundedBinaryIndex b w hb)
  have hf : Machine.dropUnaryPrefix.runs (frameWord (unaryIndexWord a) (unaryIndexWord b ++ w))
      (unaryIndexWord a ++ (unaryIndexWord b ++ w)) :=
    Machine.runs_dropUnaryPrefix _ _
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hp hg) hf

noncomputable def Machine.decodeEdgeEndpoints : Machine :=
  (Machine.swapFrame.compose Machine.dropUnaryPrefix).compose (boundedBinaryIndexMachine.compose decodeSecond)

theorem Machine.runs_decodeEdgeEndpoints (s : Word) (a b : ℕ) (f : Bool) (ha : a ≤ s.length) (hb : b ≤ s.length) :
    Machine.decodeEdgeEndpoints.runs (frameWord s (natWord a ++ natWord b ++ [f]))
      (unaryIndexWord a ++ (unaryIndexWord b ++ f :: s)) := by
  let row := natWord a ++ natWord b ++ [f]
  have hd : Machine.dropUnaryPrefix.runs (frameWord row s) (row ++ s) := Machine.runs_dropUnaryPrefix _ _
  have hs : row ++ s = natWord a ++ (natWord b ++ f :: s) := by simp [row,List.append_assoc]
  have ha' : a ≤ (natWord b ++ f :: s).length := ha.trans (by simp only [List.length_append,List.length_cons]; omega)
  have hb' : b ≤ (f :: s).length := hb.trans (by simp)
  rw [hs] at hd
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_swapFrame s row) hd)
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_boundedBinaryIndex a (natWord b ++ f :: s) ha')
      (runs_decodeSecond a b (f :: s) hb'))

noncomputable def Machine.contextUnaryField : Machine :=
  Machine.keepFrameContext.compose (Machine.reverseAppend [false])

theorem Machine.runs_contextUnaryField (i : ℕ) (w : Word) :
    Machine.contextUnaryField.runs (frameWord (List.replicate i true) w) (unaryIndexWord i) := by
  have h := Machine.runs_reverseAppend [false] (List.replicate i true)
  rw [List.reverse_replicate] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (List.replicate i true) w) h

end BoundedWeights
