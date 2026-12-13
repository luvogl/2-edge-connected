module

public import Solution.Graph.ShoreGraph
public import Solution.Machines.FrameFields
import Solution.Graph.DegreeEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskRanks
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Reindex the vertices on a marked shore without relabelling the edge masks. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

private noncomputable def shoreIndexQuery : Machine :=
  Machine.bitAt.chooseQuery Machine.maskRank (Machine.mapWord (fun _ => []) (natWord 0))

private theorem runs_shoreIndexQuery (G : Graph) (C : Shore G) (hn : 0 < C.card) (v : V G) :
    shoreIndexQuery.runs (frameWord (List.replicate v.val true) (setWord C)) (natWord (G.shoreIndex C hn v).val) := by
  let w := frameWord (List.replicate v.val true) (setWord C)
  have hb := Machine.runs_bitAt (setWord C) v.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
  change Machine.bitAt.runs w [decide (v ∈ C)] at hb
  apply Machine.runs_chooseQuery _ _ _ hb
  · intro hm
    have hv := of_decide_eq_true hm
    rw [G.shoreIndex_val C hn hv]
    exact Machine.runs_maskRank C v hv
  · intro hm
    have hv := of_decide_eq_false hm
    have hz := Machine.runs_mapWord (fun _ => []) (natWord 0) w
    rw [show w.flatMap (fun _ => ([] : Word)) = [] by simp,List.nil_append] at hz
    simpa only [shoreIndex,dite_eq_right hv] using hz

private noncomputable def shoreEdgeRows : Machine := Machine.dropUnaryPrefix.compose Machine.dropNatWord

private theorem runs_shoreEdgeRows (G : Graph) :
    shoreEdgeRows.runs (graphWord G) ((List.finRange G.m).flatMap (edgeRowWord G)) := by
  let rows := (List.ofFn fun e : E G => edgeRowWord G e).flatten
  have heq : graphWord G = List.replicate G.n true ++ false :: (natWord G.m ++ rows) := by
    simp only [graphWord,rows,edgeRowWord,List.append_assoc,List.cons_append,List.nil_append]
  rw [heq]
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_dropUnaryPrefix G.n (natWord G.m ++ rows))
    (Machine.runs_dropNatWord G.m rows)
  simpa only [shoreEdgeRows,rows,List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using h

private noncomputable def shoreRow : Machine :=
  let label := Machine.frameField 0
  let graph := Machine.frameField 1
  let C := Machine.dropFrameFields 2
  let endpoints := (label.pairOutput graph).compose Machine.edgeEndpointsAt
  let a := ((endpoints.compose Machine.keepFrameContext).pairOutput C).compose shoreIndexQuery
  let b := ((endpoints.compose Machine.takeFramePayload).pairOutput C).compose shoreIndexQuery
  let rows := graph.compose shoreEdgeRows
  let row := (label.pairOutput rows).compose Machine.edgeRowAt
  let cost := row.compose (Machine.dropNatWord.compose Machine.dropNatWord)
  a.concatOutput (b.concatOutput cost)

private theorem runs_shoreRow (G : Graph) (C : Shore G) (hn : 0 < C.card) (f : E G) :
    shoreRow.runs (frameFields [List.replicate f.val true,graphWord G] (setWord C))
      (edgeRowWord (G.shoreGraph C hn) f) := by
  let fields := [List.replicate f.val true,graphWord G]
  let w := frameFields fields (setWord C)
  have hf := Machine.runs_frameField fields (setWord C) 0 (by simp [fields])
  have hg := Machine.runs_frameField fields (setWord C) 1 (by simp [fields])
  have hc := Machine.runs_dropFrameFields fields (setWord C) 2 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate f.val true) at hf
  change (Machine.frameField 1).runs w (graphWord G) at hg
  change (Machine.dropFrameFields 2).runs w (setWord C) at hc
  have he := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hf hg) (Machine.runs_edgeEndpointsAt G f)
  let u := (G.ends f).1
  let v := (G.ends f).2
  let a := List.replicate u.val true
  let b := List.replicate v.val true
  have hu := Machine.runs_compose _ _ _ _ _ he (Machine.runs_keepFrameContext a b)
  have hv := Machine.runs_compose _ _ _ _ _ he (Machine.runs_takeFramePayload a b)
  have hA := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hu hc) (runs_shoreIndexQuery G C hn u)
  have hB := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hv hc) (runs_shoreIndexQuery G C hn v)
  have hrows := Machine.runs_compose _ _ _ _ _ hg (runs_shoreEdgeRows G)
  have hr := Machine.runs_edgeRowAt G (List.finRange G.m) [] f.val (by simp)
  have hfget : (List.finRange G.m)[f.val]'(by simp) = f := by apply Fin.ext; simp
  rw [List.append_nil,hfget] at hr
  have hrow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hf hrows) hr
  have hdrop := Machine.runs_dropNatWord u.val (natWord v.val ++ ratWord (G.c f))
  have hdrop' : Machine.dropNatWord.runs (edgeRowWord G f) (natWord v.val ++ ratWord (G.c f)) := by
    simpa only [edgeRowWord,u,v,List.append_assoc] using hdrop
  have hcst := Machine.runs_compose _ _ _ _ _ hrow (Machine.runs_compose _ _ _ _ _ hdrop'
    (Machine.runs_dropNatWord v.val (ratWord (G.c f))))
  simpa only [shoreRow,edgeRowWord,shoreGraph,List.append_assoc] using
    Machine.runs_concatOutput _ _ w _ _ hA (Machine.runs_concatOutput _ _ w _ _ hB hcst)

noncomputable def Machine.shoreGraphWord : Machine :=
  let graph := Machine.keepFrameContext
  let C := Machine.takeFramePayload
  let header := C.compose Machine.unaryMaskCount
  let m := graph.compose (Machine.dropUnaryPrefix.compose Machine.readNatWord)
  let rows := ((graph.compose Machine.edgeCount).pairOutput Machine.identityWord).compose (Machine.indexedBatch shoreRow)
  header.concatOutput (m.concatOutput rows)

theorem Machine.runs_shoreGraphWord (G : Graph) (C : Shore G) (hn : 0 < C.card) :
    Machine.shoreGraphWord.runs (frameWord (graphWord G) (setWord C)) (graphWord (G.shoreGraph C hn)) := by
  let w := frameWord (graphWord G) (setWord C)
  let N := G.shoreGraph C hn
  let rows := (List.ofFn fun e : E G => edgeRowWord G e).flatten
  have heq : graphWord G = List.replicate G.n true ++ false :: (natWord G.m ++ rows) := by
    simp only [graphWord,rows,edgeRowWord,List.append_assoc,List.cons_append,List.nil_append]
  have hg := Machine.runs_keepFrameContext (graphWord G) (setWord C)
  have hc := Machine.runs_takeFramePayload (graphWord G) (setWord C)
  have hh := Machine.runs_unaryMaskCount (setWord C)
  rw [setWord_countP] at hh
  have hH := Machine.runs_compose _ _ _ _ _ hc hh
  have hm := Machine.runs_compose _ _ _ _ _ (Machine.runs_dropUnaryPrefix G.n (natWord G.m ++ rows))
    (Machine.runs_readNatWord G.m rows)
  rw [← heq] at hm
  have hM := Machine.runs_compose _ _ _ _ _ hg hm
  have hu := Machine.runs_edgeCount G []
  rw [List.append_nil] at hu
  have hU := Machine.runs_compose _ _ _ _ _ hg hu
  have he := Machine.runs_indexedBatch shoreRow G.m w (edgeRowWord N) (runs_shoreRow G C hn)
  have hr := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hU (Machine.runs_identityWord w)) he
  have hrows : (List.ofFn (edgeRowWord N)).flatten = (List.ofFn fun e : E N =>
      natWord (N.ends e).1.val ++ natWord (N.ends e).2.val ++ ratWord (N.c e)).flatten := by
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext e
    simp only [edgeRowWord]
  have hN : graphWord N = (List.replicate C.card true ++ [false]) ++
      (natWord G.m ++ (List.ofFn (edgeRowWord N)).flatten) := by
    simp only [hrows,graphWord,List.append_assoc,List.cons_append,List.nil_append,N,shoreGraph]
  rw [show graphWord (G.shoreGraph C hn) = graphWord N from rfl,hN]
  exact Machine.runs_concatOutput _ _ w _ _ hH (Machine.runs_concatOutput _ _ w _ _ hM hr)

end WeightedECSS
