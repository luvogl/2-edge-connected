module

public import Solution.Graph.MarkedFreeEncoding
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Normalization.QuotientRows
import Solution.Normalization.VertexEncoding

/-! Write a quotient graph using one row for every original edge label. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

open Graph

private noncomputable def flattenQuotientRow : Machine :=
  let row := Machine.batchAt
  let a := row.compose (Machine.frameField 0)
  let b := row.compose (Machine.frameField 1)
  let price := row.compose (Machine.dropFrameFields 2)
  a.concatOutput (b.concatOutput price)

private theorem runs_flattenQuotientRow (G : Graph) (Z : Edges G) (f : E G) :
    flattenQuotientRow.runs (frameWord (List.replicate f.val true) (wordBatch (quotientRows (G.markedFree Z))))
      (edgeRowWord (G.collapsedGraph Z) f) := by
  let N := G.markedFree Z
  let w := frameWord (List.replicate f.val true) (wordBatch (quotientRows N))
  let a := natWord (G.collapsedVertex Z (G.ends f).1).val
  let b := natWord (G.collapsedVertex Z (G.ends f).2).val
  let c := ratWord (N.c f)
  have hb := Machine.runs_batchAt (quotientRows N) f.val (by simpa only [quotientRows,List.length_ofFn,N] using f.isLt)
  simp only [quotientRows,List.getElem_ofFn,Fin.eta] at hb
  change Machine.batchAt.runs w (frameFields [a,b] c) at hb
  have ha := Machine.runs_frameField [a,b] c 0 (by simp)
  have hB := Machine.runs_frameField [a,b] c 1 (by simp)
  have hC := Machine.runs_dropFrameFields [a,b] c 2 (by simp)
  change (Machine.frameField 0).runs (frameFields [a,b] c) a at ha
  change (Machine.frameField 1).runs (frameFields [a,b] c) b at hB
  change (Machine.dropFrameFields 2).runs (frameFields [a,b] c) c at hC
  have hA := Machine.runs_compose _ _ _ _ _ hb ha
  have hv := Machine.runs_compose _ _ _ _ _ hb hB
  have hc := Machine.runs_compose _ _ _ _ _ hb hC
  simpa only [flattenQuotientRow,edgeRowWord,collapsedGraph,a,b,c,N,List.append_assoc] using
    Machine.runs_concatOutput _ _ w _ _ hA (Machine.runs_concatOutput _ _ w _ _ hv hc)

private noncomputable def contractMarkedFree : Machine :=
  let vertices := Machine.quotientVertexCount
  let count := Machine.binaryEdgeCount
  let rows := (Machine.edgeCount.pairOutput Machine.readQuotientRows).compose (Machine.indexedBatch flattenQuotientRow)
  vertices.concatOutput (count.concatOutput rows)

private theorem runs_contractMarkedFree (G : Graph) (Z : Edges G) :
    contractMarkedFree.runs (graphWord (G.markedFree Z)) (graphWord (G.collapsedGraph Z)) := by
  let N := G.markedFree Z
  let Q := G.collapsedGraph Z
  let w := graphWord N
  have hv := Machine.runs_quotientVertexCount N []
  have hn := Machine.runs_edgeCount N []
  rw [List.append_nil] at hv hn
  have hcount := Machine.runs_binaryEdgeCount N
  have ht := Machine.runs_readQuotientRows N
  have hb := Machine.runs_indexedBatch flattenQuotientRow G.m (wordBatch (quotientRows N))
    (edgeRowWord Q) (runs_flattenQuotientRow G Z)
  have hr := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hn ht) hb
  have h := Machine.runs_concatOutput _ _ w _ _ hv (Machine.runs_concatOutput _ _ w _ _ hcount hr)
  have heq : graphWord (G.collapsedGraph Z) = (List.replicate N.representatives.card true ++ [false]) ++
      (natWord N.m ++ (List.ofFn (edgeRowWord Q)).flatten) := by
    have hrows : (List.ofFn (edgeRowWord Q)).flatten = (List.ofFn fun e : E Q =>
        natWord (Q.ends e).1.val ++ natWord (Q.ends e).2.val ++ ratWord (Q.c e)).flatten := by
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext e
      simp only [edgeRowWord]
    simp only [hrows,graphWord,List.append_assoc,N,Q,collapsedGraph]
  rwa [← heq] at h

noncomputable def Machine.collapseMarkedEdges : Machine := Machine.markedFreeWord.compose contractMarkedFree

theorem Machine.runs_collapseMarkedEdges (G : Graph) (Z : Edges G) :
    Machine.collapseMarkedEdges.runs (frameWord (graphWord G) (setWord Z)) (graphWord (G.collapsedGraph Z)) :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_markedFreeWord G Z) (runs_contractMarkedFree G Z)

end WeightedECSS
