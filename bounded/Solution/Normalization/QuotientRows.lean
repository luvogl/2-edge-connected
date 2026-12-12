module

public import Solution.Normalization.CanonicalReduction
public import Solution.Machines.Batch
public import Solution.Machines.Framing
import Solution.Graph.ArcEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Solution.Normalization.VertexEncoding

/-! Read each original edge in quotient coordinates, retaining its unscaled price. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def quotientRow (G : Graph) (e : E G) : Word :=
  frameWord (natWord (G.quotientEnds e).1.val) (frameWord (natWord (G.quotientEnds e).2.val) (ratWord (G.c e)))

@[expose] def quotientRows (G : Graph) : List Word := List.ofFn (quotientRow G)

private def quotientLabels (G : Graph) : List ℕ :=
  List.ofFn fun v => (G.quotientVertex v).val

private def quotientRowInput (G : Graph) : Word :=
  frameWord ((List.finRange G.m).flatMap (edgeRowWord G))
    (frameWord (wordBatch ((arcOrder G).map (endpointFrame G))) ((quotientLabels G).flatMap natWord))

private noncomputable def readUnscaledRow : Machine :=
  let dataWord := Machine.takeFramePayload
  let raw := dataWord.compose Machine.keepFrameContext
  let tables := dataWord.compose Machine.takeFramePayload
  let endpoints := tables.compose Machine.keepFrameContext
  let vertices := tables.compose Machine.takeFramePayload
  let index := Machine.keepFrameContext
  let original := (index.pairOutput endpoints).compose Machine.batchAt
  let first := original.compose Machine.keepFrameContext
  let last := original.compose Machine.takeFramePayload
  let a := (first.pairOutput vertices).compose Machine.natWordAt
  let b := (last.pairOutput vertices).compose Machine.natWordAt
  let cost := ((index.pairOutput raw).compose Machine.edgeRowAt).compose
    (Machine.dropNatWord.compose Machine.dropNatWord)
  (a.pairOutput (b.pairOutput cost)).compose Machine.frameEntry

private lemma runs_readUnscaledRow (G : Graph) (e : E G) :
    readUnscaledRow.runs (frameWord (List.replicate e.val true) (quotientRowInput G))
      (batchEntryWord (quotientRow G e)) := by
  let raw := (List.finRange G.m).flatMap (edgeRowWord G)
  let endpoints := (arcOrder G).map (endpointFrame G)
  let labels := (quotientLabels G).flatMap natWord
  let tables := frameWord (wordBatch endpoints) labels
  let dat := quotientRowInput G
  let index := List.replicate e.val true
  let input := frameWord index dat
  have hi := Machine.runs_keepFrameContext index dat
  have hd := Machine.runs_takeFramePayload index dat
  have hRaw := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext raw tables)
  have ht := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload raw tables)
  have hEnds := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_keepFrameContext (wordBatch endpoints) labels)
  have hV := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_takeFramePayload (wordBatch endpoints) labels)
  have hArc : e.val < endpoints.length := by
    simp only [endpoints,List.length_map,arcOrder_length]
    exact e.isLt.trans_le (Nat.le_add_right _ _)
  have hArcRow := Machine.runs_batchAt endpoints e.val hArc
  have hKey : endpoints[e.val] = endpointFrame G (e,false) := by
    simp only [endpoints,arcOrder,List.getElem_map]
    rw [List.getElem_append_left (by simp)]
    simp
  rw [hKey] at hArcRow
  have hEdge := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hEnds) hArcRow
  let u := (G.ends e).1
  let v := (G.ends e).2
  have hu := Machine.runs_compose _ _ _ _ _ hEdge
    (Machine.runs_keepFrameContext (List.replicate u.val true) (List.replicate v.val true))
  have hv := Machine.runs_compose _ _ _ _ _ hEdge
    (Machine.runs_takeFramePayload (List.replicate u.val true) (List.replicate v.val true))
  have ha := Machine.runs_natWordAt (quotientLabels G) [] u.val (by simp [quotientLabels])
  have hb := Machine.runs_natWordAt (quotientLabels G) [] v.val (by simp [quotientLabels])
  simp only [quotientLabels,List.getElem_ofFn,Fin.eta,List.append_nil] at ha hb
  have hFirst := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hu hV) ha
  have hLast := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hv hV) hb
  have hOrig := Machine.runs_edgeRowAt G (List.finRange G.m) [] e.val (by simp)
  have hOriginal : (List.finRange G.m)[e.val]'(by simp) = e := Fin.ext (by simp)
  simp only [List.append_nil,hOriginal] at hOrig
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hRaw) hOrig
  have hCost := Machine.runs_compose _ _ _ _ _ (Machine.runs_dropNatWord u.val (natWord v.val ++ ratWord (G.c e)))
    (Machine.runs_dropNatWord v.val (ratWord (G.c e)))
  have hGetCost := Machine.runs_compose _ _ _ _ _ hRow (by
    simpa only [edgeRowWord,u,v,List.append_assoc] using hCost)
  have hout := Machine.runs_pairOutput _ _ input _ _ hFirst (Machine.runs_pairOutput _ _ input _ _ hLast hGetCost)
  have hEntry : Machine.frameEntry.runs (quotientRow G e) (batchEntryWord (quotientRow G e)) := by
    simpa only [frameWord,batchEntryWord,List.append_nil] using Machine.runs_frameEntry (quotientRow G e)
  exact Machine.runs_compose _ _ _ _ _ hout hEntry

private noncomputable def readQuotientRowInput : Machine :=
  Machine.dropGraphHeader.pairOutput (Machine.arcEndpointTable.pairOutput Machine.quotientVertexMap)

private lemma runs_readQuotientRowInput (G : Graph) :
    readQuotientRowInput.runs (graphWord G) (quotientRowInput G) := by
  have raw := Machine.runs_dropGraphHeader G []
  have h : (List.ofFn fun e : E G => natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ ratWord (G.c e)).flatten =
      (List.finRange G.m).flatMap (edgeRowWord G) := by
    simp only [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq]
    rfl
  rw [List.append_nil,h,List.append_nil] at raw
  have harc := Machine.runs_arcEndpointTable G []
  have hv := Machine.runs_quotientVertexMap G []
  rw [List.append_nil] at harc hv
  have hl : (List.ofFn fun v => natWord (G.quotientVertex v).val).flatten =
      (quotientLabels G).flatMap natWord := by
    simp only [quotientLabels,List.flatMap_def,List.map_ofFn,Function.comp_def]
  rw [hl] at hv
  exact Machine.runs_pairOutput _ _ _ _ _ raw (Machine.runs_pairOutput _ _ _ _ _ harc hv)

noncomputable def Machine.readQuotientRows : Machine :=
  (Machine.edgeCount.pairOutput readQuotientRowInput).compose (Machine.indexedBatch readUnscaledRow)

theorem Machine.runs_readQuotientRows (G : Graph) :
    Machine.readQuotientRows.runs (graphWord G) (wordBatch (quotientRows G)) := by
  have hn := Machine.runs_edgeCount G []
  rw [List.append_nil] at hn
  have hp := Machine.runs_pairOutput _ _ _ _ _ hn (runs_readQuotientRowInput G)
  have hb := Machine.runs_indexedBatch readUnscaledRow G.m (quotientRowInput G)
    (fun e => batchEntryWord (quotientRow G e)) (runs_readUnscaledRow G)
  simpa only [Machine.readQuotientRows,quotientRows,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def] using
    Machine.runs_compose _ _ _ _ _ hp hb

end BoundedWeights
