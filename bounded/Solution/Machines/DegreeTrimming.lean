module

public import Solution.Machines.DegreeState
public import Solution.Machines.WordFolds
import Solution.Machines.EdgeEndpoints
import Solution.Machines.Composition
import Solution.Machines.EdgeTable
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.WordTransforms

/-! Assemble the degree-table fold on graph encodings. -/

public section
set_option autoImplicit false

namespace BoundedWeights

/-- One input is the framed current state followed by the two endpoints and free flag. -/
noncomputable def Machine.pathTrimStep : Machine := Machine.decodeEdgeEndpoints.compose Machine.trimDegreeStep

theorem Machine.runs_pathTrimStep (cells : List DegreeCell) (mask : Word)
    (a b : ℕ) (ha : a < cells.length) (hb : b < cells.length) (f : Bool) :
    let accept := f && !cells[a].1 && !cells[b].1
    let next := if accept then (cells.modify a degreeCellNext).modify b degreeCellNext else cells
    Machine.pathTrimStep.runs
      (frameWord (degreeStateWord cells mask) (natWord a ++ natWord b ++ [f]))
      (degreeStateWord next ((f && !accept) :: mask)) := by
  have hsize : cells.length ≤ (degreeStateWord cells mask).length := by
    rw [degreeStateWord,frameWord_length,degreeCells_length]
    omega
  have h := Machine.runs_decodeEdgeEndpoints (degreeStateWord cells mask) a b f (ha.le.trans hsize) (hb.le.trans hsize)
  apply Machine.runs_compose _ _ _ _ _ h
  simpa only [unaryIndexWord,List.append_assoc,List.singleton_append] using
    Machine.runs_trimDegreeStep cells mask a b ha hb f

private noncomputable def initialState : Machine :=
  (Machine.reverseAppend [false]).compose (Machine.reverseMapped (fun b => if b then [false,false] else [false]) [])

private lemma runs_initialState (n : ℕ) :
    initialState.runs (List.replicate n true) (degreeStateWord (List.replicate n (false,false)) []) := by
  have h₁ := Machine.runs_reverseAppend [false] (List.replicate n true)
  rw [List.reverse_replicate] at h₁
  have h₂ := Machine.runs_reverseMapped (fun b => if b then [false,false] else [false]) []
    (List.replicate n true ++ [false])
  simp only [List.reverse_append,List.reverse_replicate,List.reverse_singleton,
    List.singleton_append,List.flatMap_cons,List.append_nil] at h₂
  have h : (List.replicate n true).flatMap (fun b => if b then [false,false] else [false]) =
      degreeCells (List.replicate n (false,false)) := by
    simp [degreeCells,List.flatMap_replicate]
  rw [h] at h₂
  exact Machine.runs_compose _ _ _ _ _ h₁ h₂

/-- Run the degree-trimming fold and return the rejection mask in edge order. -/
noncomputable def Machine.trimPaths : Machine :=
  Machine.readEdgeTable.compose (initialState.mapFrameContext.compose
    ((Machine.foldWords Machine.pathTrimStep).compose (Machine.keepFrameContext.compose (Machine.reverseAppend []))))

theorem Machine.runs_trimPaths (G : Graph) (suffix mask : Word) (cells : List DegreeCell)
    (h : InputBoundedWordFold Machine.pathTrimStep (degreeStateWord (List.replicate G.n (false,false)) [])
      (List.ofFn fun e : E G => natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ [decide (G.c e = 0)])
      (degreeStateWord cells mask)) :
    Machine.trimPaths.runs (graphWord G ++ suffix) mask.reverse := by
  have h₁ := Machine.runs_readEdgeTable G suffix
  have h₂ := Machine.runs_mapFrameContext initialState (List.replicate G.n true) (edgeTable G) _ (runs_initialState G.n)
  have h₃ := Machine.runs_foldWords_inputBounded Machine.pathTrimStep _ _ _ h
  have h₄ := Machine.runs_keepFrameContext mask (degreeCells cells)
  have h₅ := Machine.runs_reverseAppend [] mask
  rw [List.append_nil] at h₅
  exact Machine.runs_compose _ _ _ _ _ h₁ (Machine.runs_compose _ _ _ _ _ h₂
    (Machine.runs_compose _ _ _ _ _ h₃ (Machine.runs_compose _ _ _ _ _ h₄ h₅)))

end BoundedWeights
