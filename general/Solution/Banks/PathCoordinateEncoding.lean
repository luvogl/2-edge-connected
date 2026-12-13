module

public import Solution.Banks.PathCoordinates
public import Solution.Banks.PathOrientationEncoding
import all Solution.Banks.PathOrientationEncoding
import Solution.Banks.ComponentQuotient
import Solution.Graph.PathEncoding
import Solution.Machines.MaskOperations
import Solution.Machines.MaskRanks
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Read the path rank of each quotient vertex from its unique rooted path. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def vertexRootTicks : WordQuery pathVertexWord
    (fun p => List.replicate (p.1.graph.pathRoot p.1.paths p.2).val true) :=
  let raw := WordQuery.id pathVertexWord
  let row := raw.left.batchLookup (n := fun p : PathVertex => p.1.graph.n)
    (i := fun p => p.2) (record := fun p v => setWord (p.1.graph.component p.1.labels v))
    (raw.right.pipe (pathComponents.reindex Sigma.fst))
  let leaves := raw.right.pipe (pathLeaves.reindex Sigma.fst)
  let candidates := (row.pair leaves).mapOutput (Machine.zipMasks (· && ·)) fun p => by
    have h := Machine.runs_zipMasks (· && ·) (setWord (p.1.graph.component p.1.labels p.2)) (setWord p.1.leaves)
      (by simp [setWord])
    rwa [zipMasks_setWord (· && ·) _ _ (p.1.graph.bankTerminalMask p.1.labels (p.1.graph.component p.1.labels p.2))
      (by simp [bankTerminalMask,PathData.leaves,Bool.decide_and])] at h
  candidates.mapOutput Machine.minimumMaskIndex
    (fun p => Machine.runs_minimumMaskIndex _ (p.1.graph.path_root_mask_nonempty p.1.paths p.2))

private theorem trueFlags_ticks (w : Word) :
    w.flatMap (fun b => if b then [true] else []) = List.replicate (w.countP id) true := by
  induction w with
  | nil => simp
  | cons x w ih =>
    cases x <;> simp [ih,List.countP_cons,Nat.add_comm,List.replicate_succ]

private def localRankTicks : WordQuery pathVertexWord (fun p => List.replicate (p.1.graph.localPathRank p.1.paths p.2) true) :=
  let raw := WordQuery.id pathVertexWord
  let route := (vertexRootTicks.pair (raw.left.pair raw.right)).mapOutput Machine.pathMaskAt
    (fun p => Machine.runs_pathMaskAt p.1.graph p.1.labels (p.1.graph.pathRoot p.1.paths p.2) p.2)
  route.mapOutput (Machine.mapWord (fun b => if b then [true] else []) []) fun p => by
    simpa only [List.append_nil,trueFlags_ticks,setWord_countP,localPathRank] using
      Machine.runs_mapWord (fun b => if b then [true] else []) []
        (setWord (p.1.graph.path p.1.labels (p.1.graph.pathRoot p.1.paths p.2) p.2))

private def rankTicks : WordQuery pathVertexWord (fun p => List.replicate (p.1.graph.bankPathRank p.1.paths p.2) true) :=
  let raw := WordQuery.id pathVertexWord
  let width := (raw.right.pipe (pathLabelTicks.reindex Sigma.fst)).append (WordQuery.const pathVertexWord (List.replicate 3 true))
  let block := ((vertexRootTicks.pair width)).mapOutput (output := fun p =>
    List.replicate ((p.1.graph.pathRoot p.1.paths p.2).val*(p.1.graph.m+3)) true) Machine.repeatWord fun p => by
    change Machine.repeatWord.runs (frameWord _ (List.replicate p.1.graph.m true ++ List.replicate 3 true)) _
    rw [List.replicate_append_replicate]
    exact Machine.runs_multiplyUnary (p.1.graph.pathRoot p.1.paths p.2).val (p.1.graph.m+3)
  (block.append localRankTicks).castOutput
    (fun p => by simp only [bankPathRank,List.replicate_append_replicate])

private def pathRankTable (p : PathData) : Word :=
  wordBatch (List.ofFn fun v : V p.graph => List.replicate (p.graph.bankPathRank p.paths v) true)

private def pathRankTableQuery : WordQuery PathData.word pathRankTable :=
  (pathVertexTicks.pair (WordQuery.id PathData.word)).indexedFramed (n := fun a => a.graph.n) (dataWord := PathData.word)
    (entry := fun p v => List.replicate (p.graph.bankPathRank p.paths v) true) rankTicks

private def PathData.rankedWord (p : PathData) : Word := frameWord p.word (pathRankTable p)

private def preparePathRanks : WordQuery PathData.word PathData.rankedWord :=
  (WordQuery.id PathData.word).pair pathRankTableQuery

private def rankedEdgeWord (a : PathEdge) : Word :=
  frameWord (List.replicate a.2.val true) a.1.rankedWord

private def pathEdgeRank (side : Bool) : WordQuery rankedEdgeWord (fun a =>
    List.replicate (a.1.graph.bankPathRank a.1.paths (a.1.graph.arcEnds (a.2,side)).1) true) :=
  let raw := WordQuery.id rankedEdgeWord
  let ends := (raw.left.pair raw.right.left).pipe pathEndpoints
  let e : WordQuery rankedEdgeWord
      (fun a => List.replicate (a.1.graph.arcEnds (a.2,side)).1.val true) :=
    match side with | false => ends.left | true => ends.right
  e.batchLookup (n := fun a : PathEdge => a.1.graph.n)
    (i := fun a => (a.1.graph.arcEnds (a.2,side)).1)
    (record := fun a v => List.replicate (a.1.graph.bankPathRank a.1.paths v) true) raw.right.right

private def lowRankTicks : WordQuery rankedEdgeWord (fun a =>
    List.replicate (min (a.1.graph.bankPathRank a.1.paths (a.1.graph.ends a.2).1)
      (a.1.graph.bankPathRank a.1.paths (a.1.graph.ends a.2).2)) true) :=
  let left := pathEdgeRank false
  let right := pathEdgeRank true
  ((left.natValue.compareNat right.natValue).choose left right).castOutput fun a => by
    change (if decide (a.1.graph.bankPathRank a.1.paths (a.1.graph.ends a.2).1 <
      a.1.graph.bankPathRank a.1.paths (a.1.graph.ends a.2).2) then _ else _) = _
    split <;> rename_i h
    · exact congrArg (fun n => List.replicate n true) (min_eq_left (le_of_lt (of_decide_eq_true h))).symm
    · exact congrArg (fun n => List.replicate n true) (min_eq_right (le_of_not_gt (fun hl => h (decide_eq_true hl)))).symm

private def highRankTicks : WordQuery rankedEdgeWord
    (fun a => List.replicate (a.1.graph.bankPathPosition a.1.paths a.2) true) :=
  let left := pathEdgeRank false
  let right := pathEdgeRank true
  ((left.natValue.compareNat right.natValue).choose right left).castOutput fun a => by
    change (if decide (a.1.graph.bankPathRank a.1.paths (a.1.graph.ends a.2).1 <
      a.1.graph.bankPathRank a.1.paths (a.1.graph.ends a.2).2) then _ else _) = _
    unfold bankPathPosition
    split <;> rename_i h
    · exact congrArg (fun n => List.replicate n true) (max_eq_right (le_of_lt (of_decide_eq_true h))).symm
    · exact congrArg (fun n => List.replicate n true) (max_eq_left (le_of_not_gt (fun hl => h (decide_eq_true hl)))).symm

end WeightedECSS.Bank
