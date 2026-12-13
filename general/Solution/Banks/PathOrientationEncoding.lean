module

public import Solution.Banks.PathOrientation
public import Solution.Machines.QueryFields
import Solution.Banks.ComponentQuotient
import Solution.Graph.DegreeEncoding
import Solution.Graph.JoinEncoding
import Solution.Graph.PathEncoding
import Solution.Machines.BitFolds
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.MaskOperations
import Solution.Machines.MaskRanks
import Mathlib.Tactic

/-! Compute the direction and prefix parity of a selected quotient edge. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private structure PathData where
  graph : Graph
  labels : Edges graph
  paths : graph.paths labels

private def PathData.word (a : PathData) : Word :=
  frameWord (graphWord a.graph) (setWord a.labels)

private def pathVertexTicks : WordQuery PathData.word (fun a => List.replicate a.graph.n true) :=
  (WordQuery.id PathData.word).left.mapOutput Machine.takeUnaryPrefix (fun a => by
    simpa [graphWord,List.append_assoc] using Machine.runs_takeUnaryPrefix a.graph.n
      (natWord a.graph.m ++ (List.ofFn fun e : E a.graph =>
        natWord (a.graph.ends e).1.val ++ natWord (a.graph.ends e).2.val ++ ratWord (a.graph.c e)).flatten))

private def pathLabelTicks : WordQuery PathData.word (fun a => List.replicate a.graph.m true) :=
  (WordQuery.id PathData.word).left.mapOutput Machine.edgeCount
    (fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.graph [])

private abbrev PathVertex := (a : PathData) × V a.graph
private def pathVertexWord (p : PathVertex) : Word := frameWord (List.replicate p.2.val true) p.1.word

private def pathLeafBit : WordQuery pathVertexWord (fun p => [decide (p.1.graph.degree p.1.labels p.2 ≤ 1)]) :=
  (WordQuery.id pathVertexWord).mapOutput Machine.degreeAtMostOne fun p =>
    Machine.runs_degreeAtMostOne p.1.graph p.1.labels p.2

private def PathData.leaves (a : PathData) : Shore a.graph :=
  univ.filter (fun v => a.graph.degree a.labels v ≤ 1)

private def pathLeaves : WordQuery PathData.word (fun a => setWord a.leaves) :=
  (pathVertexTicks.pair (WordQuery.id PathData.word)).writeMask (n := fun a => a.graph.n)
    (dataWord := PathData.word) (p := fun a v => a.graph.degree a.labels v ≤ 1) pathLeafBit

private def pathComponents : WordQuery PathData.word (fun a =>
    wordBatch (List.ofFn fun v : V a.graph => setWord (a.graph.component a.labels v))) :=
  let raw := WordQuery.id PathData.word
  (raw.left.append raw.right).mapOutput Machine.markedComponentMasks
    (fun a => Machine.runs_markedComponentMasks a.graph a.labels)

private abbrev PathEdge := (a : PathData) × E a.graph
private def pathEdgeWord (p : PathEdge) : Word := frameWord (List.replicate p.2.val true) p.1.word

private def pathEndpoints : WordQuery pathEdgeWord (fun p =>
    frameWord (List.replicate (p.1.graph.ends p.2).1.val true) (List.replicate (p.1.graph.ends p.2).2.val true)) :=
  let raw := WordQuery.id pathEdgeWord
  (raw.left.pair raw.right.left).mapOutput Machine.edgeEndpointsAt fun p => Machine.runs_edgeEndpointsAt p.1.graph p.2

private def pathRootTicks : WordQuery pathEdgeWord (fun p =>
    List.replicate (p.1.graph.edgePathRoot p.1.paths p.2).val true) :=
  let raw := WordQuery.id pathEdgeWord
  let row := pathEndpoints.left.batchLookup (n := fun p : PathEdge => p.1.graph.n)
    (i := fun p => (p.1.graph.ends p.2).1)
    (record := fun p v => setWord (p.1.graph.component p.1.labels v)) (raw.right.pipe (pathComponents.reindex Sigma.fst))
  let leaves := raw.right.pipe (pathLeaves.reindex Sigma.fst)
  let candidates := (row.pair leaves).mapOutput (Machine.zipMasks (· && ·)) fun p => by
    have h := Machine.runs_zipMasks (· && ·)
      (setWord (p.1.graph.component p.1.labels (p.1.graph.ends p.2).1)) (setWord p.1.leaves) (by simp [setWord])
    rw [zipMasks_setWord (· && ·) _ _ (p.1.graph.bankTerminalMask p.1.labels
      (p.1.graph.component p.1.labels (p.1.graph.ends p.2).1)) (by simp [bankTerminalMask,PathData.leaves,Bool.decide_and])] at h
    exact h
  candidates.mapOutput Machine.minimumMaskIndex (fun p =>
    Machine.runs_minimumMaskIndex _ (p.1.graph.path_root_mask_nonempty p.1.paths (p.1.graph.ends p.2).1))

private def pathSide : WordQuery pathEdgeWord (fun p => [p.1.graph.edgeFromSide p.1.paths p.2]) :=
  let raw := WordQuery.id pathEdgeWord
  let erased := (raw.left.pair raw.right.right).mapOutput Machine.eraseMaskBit
    (fun p => Machine.runs_eraseMaskBit p.1.labels p.2)
  ((pathRootTicks.pair (pathEndpoints.left.pair (raw.right.left.pair erased))).mapOutput Machine.graphJoin
    (fun p => Machine.runs_graphJoin p.1.graph (p.1.labels.erase p.2) (p.1.graph.edgePathRoot p.1.paths p.2)
      (p.1.graph.ends p.2).1)).notBit.castOutput (fun p => by simp [edgeFromSide,Graph.mem_component_iff])

private def pathStartTicks : WordQuery pathEdgeWord (fun p =>
    List.replicate (p.1.graph.edgeStart p.1.paths p.2).val true) :=
  (pathSide.choose pathEndpoints.right pathEndpoints.left).castOutput
    (fun p => by cases h : p.1.graph.edgeFromSide p.1.paths p.2 <;> simp [edgeStart,Graph.arcEnds,h])

private def pathPrefix : WordQuery pathEdgeWord (fun p =>
    setWord (p.1.graph.path p.1.labels (p.1.graph.edgePathRoot p.1.paths p.2) (p.1.graph.edgeStart p.1.paths p.2))) :=
  (pathRootTicks.pair (pathStartTicks.pair (WordQuery.id pathEdgeWord).right)).mapOutput Machine.pathMaskAt
    (fun p => Machine.runs_pathMaskAt p.1.graph p.1.labels _ _)

private theorem parity_fold (w : Word) (b : Bool) :
    w.foldl (· ^^ ·) b = (b ^^ decide (w.countP id % 2 = 1)) := by
  induction w generalizing b with
  | nil => simp
  | cons h t ih =>
    rw [List.foldl_cons,ih,List.countP_cons]
    cases h <;> cases b <;> simp
    all_goals rw [← decide_not]; exact decide_eq_decide.mpr (by omega)

private theorem card_selected_inter {n : ℕ} (a : Finset (Fin n)) (b : Fin n → Bool) :
    (a.filter fun e => b e = true).card = ∑ e ∈ a, (if b e then 1 else 0 : ℕ) := by
  rw [← sum_filter]
  exact card_eq_sum_ones _

private def prefixParity {A : Type} {input : A → Word} (p : A → PathEdge)
    (data : WordQuery input (pathEdgeWord ∘ p)) (value : (a : A) → E (p a).1.graph → Bool)
    (bits : WordQuery input (fun a => setWord (univ.filter fun e => value a e = true))) :
    WordQuery input (fun a => [(p a).1.graph.pathParity (p a).1.labels (value a)
      ((p a).1.graph.edgePathRoot (p a).1.paths (p a).2) ((p a).1.graph.edgeStart (p a).1.paths (p a).2)]) :=
  let route := data.pipe (pathPrefix.reindex p)
  let selected := (route.pair bits).mapOutput (Machine.zipMasks (· && ·)) fun a => by
    let P := (p a).1.graph.path (p a).1.labels ((p a).1.graph.edgePathRoot (p a).1.paths (p a).2)
      ((p a).1.graph.edgeStart (p a).1.paths (p a).2)
    let T := univ.filter fun e => value a e = true
    have h := Machine.runs_zipMasks (· && ·) (setWord P) (setWord T) (by simp [setWord])
    rw [zipMasks_setWord (· && ·) P T (P.filter fun e => value a e = true) (by simp [T,Bool.decide_and])] at h
    exact h
  selected.mapOutput (Machine.foldBits (· ^^ ·) id false) fun a => by
    have h := Machine.runs_foldBits (· ^^ ·) id false
      (setWord (((p a).1.graph.path (p a).1.labels ((p a).1.graph.edgePathRoot (p a).1.paths (p a).2)
        ((p a).1.graph.edgeStart (p a).1.paths (p a).2)).filter fun e => value a e = true))
    simpa only [id_eq,parity_fold,setWord_countP,Bool.false_xor,card_selected_inter,pathParity] using h

end WeightedECSS.Bank
