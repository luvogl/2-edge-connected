module

public import Solution.Paths.AttachmentEncoding
import Solution.Paths.ConnectedShore
import Solution.Paths.SpanEncoding
import Solution.Graph.ComponentEncoding
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.IndexedQueries
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Verify induced connectivity and the extreme attachments of an encoded block. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def retentionCoreInput (G : Graph) (P X Y : Edges G) (S : Shore G) : Word :=
  frameWord (graphWord G) (frameWord (setWord P) (frameWord (setWord X) (frameWord (setWord Y) (setWord S))))

@[expose] def Graph.coreAt (G : Graph) (P X Y : Edges G) (S : Shore G) (d : V G) : Prop :=
  let C := G.component P d
  let T := S \ C
  G.shoreConnected (P ∪ Y) T ∧
    (d ∈ S → G.spansPositions P (G.attachmentMask X C T) (G.attachmentMask Y C T))

private def componentRows (G : Graph) (P : Edges G) : List Word :=
  List.ofFn fun d : V G => setWord (G.component P d)

private def deletionRows (G : Graph) (P Y : Edges G) (S : Shore G) : List Word :=
  List.ofFn fun d : V G => shoreConnectivityTable G (P ∪ Y) (S \ G.component P d)

private def coreDeletionInput (G : Graph) (P X Y : Edges G) (S : Shore G) : Word :=
  frameWord (List.replicate G.n true) (frameWord (retentionCoreInput G P X Y S)
    (frameWord (wordBatch (componentRows G P)) (wordBatch (deletionRows G P Y S))))

private noncomputable def checkDeletion : Machine :=
  let d := Machine.keepFrameContext
  let dataWord := Machine.takeFramePayload
  let count := dataWord.compose Machine.keepFrameContext
  let context := dataWord.compose Machine.takeFramePayload
  let input := context.compose Machine.keepFrameContext
  let tables := context.compose Machine.takeFramePayload
  let components := tables.compose Machine.keepFrameContext
  let deletes := tables.compose Machine.takeFramePayload
  let graph := input.compose Machine.keepFrameContext
  let args := input.compose Machine.takeFramePayload
  let P := args.compose Machine.keepFrameContext
  let links := args.compose Machine.takeFramePayload
  let X := links.compose Machine.keepFrameContext
  let more := links.compose Machine.takeFramePayload
  let Y := more.compose Machine.keepFrameContext
  let S := more.compose Machine.takeFramePayload
  let removed := (d.pairOutput components).compose Machine.batchAt
  let deletion := (d.pairOutput deletes).compose Machine.batchAt
  let connected := (count.pairOutput deletion).compose Machine.shoreConnectedQuery
  let far := deletion.compose Machine.keepFrameContext
  let endpointShore := removed.pairOutput far
  let startX := (graph.pairOutput (X.pairOutput endpointShore)).compose Machine.attachmentMask
  let startY := (graph.pairOutput (Y.pairOutput endpointShore)).compose Machine.attachmentMask
  let spans := (graph.pairOutput (P.pairOutput (startX.pairOutput startY))).compose Machine.spansPositions
  let inBlock := (d.pairOutput S).compose Machine.bitAt
  connected.andQuery (inBlock.negateBit.orQuery spans)

private lemma runs_checkDeletion (G : Graph) (P X Y : Edges G) (hP : G.forest P) (S : Shore G) (d : V G) :
    checkDeletion.runs (frameWord (List.replicate d.val true) (coreDeletionInput G P X Y S))
      [decide (G.coreAt P X Y S d)] := by
  let n := List.replicate G.n true
  let C := G.component P d
  let T := S \ C
  let more := frameWord (setWord Y) (setWord S)
  let links := frameWord (setWord X) more
  let args := frameWord (setWord P) links
  let input := retentionCoreInput G P X Y S
  let tables := frameWord (wordBatch (componentRows G P)) (wordBatch (deletionRows G P Y S))
  let context := frameWord input tables
  let dataWord := coreDeletionInput G P X Y S
  let i := List.replicate d.val true
  let w := frameWord i dataWord
  have hi := Machine.runs_keepFrameContext i dataWord
  have hd := Machine.runs_takeFramePayload i dataWord
  have hn := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext n context)
  have hc := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload n context)
  have hInput := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_keepFrameContext input tables)
  have hTables := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_takeFramePayload input tables)
  have hComponents := Machine.runs_compose _ _ _ _ _ hTables
    (Machine.runs_keepFrameContext (wordBatch (componentRows G P)) (wordBatch (deletionRows G P Y S)))
  have hDeletes := Machine.runs_compose _ _ _ _ _ hTables
    (Machine.runs_takeFramePayload (wordBatch (componentRows G P)) (wordBatch (deletionRows G P Y S)))
  have hg := Machine.runs_compose _ _ _ _ _ hInput (Machine.runs_keepFrameContext (graphWord G) args)
  have hArgs := Machine.runs_compose _ _ _ _ _ hInput (Machine.runs_takeFramePayload (graphWord G) args)
  have hp := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_keepFrameContext (setWord P) links)
  have hLinks := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_takeFramePayload (setWord P) links)
  have hx := Machine.runs_compose _ _ _ _ _ hLinks (Machine.runs_keepFrameContext (setWord X) more)
  have hMore := Machine.runs_compose _ _ _ _ _ hLinks (Machine.runs_takeFramePayload (setWord X) more)
  have hy := Machine.runs_compose _ _ _ _ _ hMore (Machine.runs_keepFrameContext (setWord Y) (setWord S))
  have hs := Machine.runs_compose _ _ _ _ _ hMore (Machine.runs_takeFramePayload (setWord Y) (setWord S))
  have hGetC := Machine.runs_batchAt (componentRows G P) d.val (by simp [componentRows])
  have hGetD := Machine.runs_batchAt (deletionRows G P Y S) d.val (by simp [deletionRows])
  simp only [componentRows,deletionRows,List.getElem_ofFn,Fin.eta] at hGetC hGetD
  have hC := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hComponents) hGetC
  have hD := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hDeletes) hGetD
  have hConnected := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hn hD)
    (Machine.runs_shoreConnectedQuery G (P ∪ Y) T)
  have hFar := Machine.runs_compose _ _ _ _ _ hD (Machine.runs_keepFrameContext (setWord T)
    (wordBatch (List.ofFn fun u : V G => setWord (G.component (G.induceEdges (P ∪ Y) T) u))))
  have hSides := Machine.runs_pairOutput _ _ w _ _ hC hFar
  have hXA := Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hx hSides)
  have hYA := Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hy hSides)
  have hX := Machine.runs_compose _ _ _ _ _ hXA (Machine.runs_attachmentMask G X C T)
  have hY := Machine.runs_compose _ _ _ _ _ hYA (Machine.runs_attachmentMask G Y C T)
  have hSpanInputs := Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hp
    (Machine.runs_pairOutput _ _ w _ _ hX hY))
  have hSpan := Machine.runs_compose _ _ _ _ _ hSpanInputs
    (Machine.runs_spansPositions G P hP (G.attachmentMask X C T) (G.attachmentMask Y C T))
  have hBit := Machine.runs_bitAt (setWord S) d.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hBit
  have hIn := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hs) hBit
  have h := Machine.runs_andQuery _ _ hConnected (Machine.runs_orQuery _ _ (Machine.runs_negateBit _ hIn) hSpan)
  have he : (decide (G.shoreConnected (P ∪ Y) T) &&
    (!decide (d ∈ S) || decide (G.spansPositions P (G.attachmentMask X C T) (G.attachmentMask Y C T)))) =
      decide (G.coreAt P X Y S d) := by
    simp only [← decide_not,← Bool.decide_and,← Bool.decide_or]
    apply decide_eq_decide.mpr
    simp only [coreAt,C,T]
    tauto
  rw [he] at h
  exact h

private noncomputable def prepareCore : Machine :=
  let graph := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let P := args.compose Machine.keepFrameContext
  let links := args.compose Machine.takeFramePayload
  let YS := links.compose Machine.takeFramePayload
  let width := graph.compose Machine.takeUnaryPrefix
  let comp := (graph.concatOutput P).compose Machine.markedComponentMasks
  let tables := (graph.pairOutput (P.pairOutput YS)).compose Machine.deletionTables
  let full := tables.compose Machine.keepFrameContext
  let deletions := tables.compose Machine.takeFramePayload
  (width.pairOutput full).pairOutput (width.pairOutput (Machine.identityWord.pairOutput (comp.pairOutput deletions)))

private lemma runs_prepareCore (G : Graph) (P X Y : Edges G) (S : Shore G) :
    prepareCore.runs (retentionCoreInput G P X Y S)
      (frameWord (frameWord (List.replicate G.n true) (shoreConnectivityTable G (P ∪ Y) S))
        (coreDeletionInput G P X Y S)) := by
  let ys := frameWord (setWord Y) (setWord S)
  let links := frameWord (setWord X) ys
  let args := frameWord (setWord P) links
  let w := retentionCoreInput G P X Y S
  let n := List.replicate G.n true
  have hg := Machine.runs_keepFrameContext (graphWord G) args
  have ha := Machine.runs_takeFramePayload (graphWord G) args
  have hp := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext (setWord P) links)
  have hl := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload (setWord P) links)
  have hY := Machine.runs_compose _ _ _ _ _ hl (Machine.runs_takeFramePayload (setWord X) ys)
  have hn : Machine.takeUnaryPrefix.runs (graphWord G) n := by
    simp only [graphWord,List.append_assoc,List.singleton_append]
    exact Machine.runs_takeUnaryPrefix G.n _
  have hCount := Machine.runs_compose _ _ _ _ _ hg hn
  have hComp := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hg hp)
    (Machine.runs_markedComponentMasks G P)
  have hTables := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hp hY))
    (Machine.runs_deletionTables G P Y S)
  let base := shoreConnectivityTable G (P ∪ Y) S
  let deleted := wordBatch (deletionRows G P Y S)
  have hBase := Machine.runs_compose _ _ _ _ _ hTables (Machine.runs_keepFrameContext base deleted)
  have hD := Machine.runs_compose _ _ _ _ _ hTables (Machine.runs_takeFramePayload base deleted)
  have hOrigin := Machine.runs_pairOutput _ _ w _ _ (Machine.runs_identityWord w)
    (Machine.runs_pairOutput _ _ w _ _ hComp hD)
  exact Machine.runs_pairOutput _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hCount hBase)
    (Machine.runs_pairOutput _ _ w _ _ hCount hOrigin)

private noncomputable def checkCore : Machine :=
  let base := Machine.keepFrameContext.compose Machine.shoreConnectedQuery
  let rest := Machine.takeFramePayload
  let all := ((rest.compose Machine.keepFrameContext).pairOutput rest).compose (Machine.indexedAll checkDeletion)
  base.andQuery all

noncomputable def Machine.retentionCore : Machine := prepareCore.compose checkCore

theorem Machine.runs_retentionCore (G : Graph) (P X Y : Edges G) (hP : G.forest P) (S : Shore G) :
    Machine.retentionCore.runs (retentionCoreInput G P X Y S)
      [decide (G.shoreConnected (P ∪ Y) S ∧ ∀ d, G.coreAt P X Y S d)] := by
  let base := frameWord (List.replicate G.n true) (shoreConnectivityTable G (P ∪ Y) S)
  let rest := coreDeletionInput G P X Y S
  let w := frameWord base rest
  have hB := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext base rest)
    (Machine.runs_shoreConnectedQuery G (P ∪ Y) S)
  have hr := Machine.runs_takeFramePayload base rest
  have hN := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext (List.replicate G.n true)
    (frameWord (retentionCoreInput G P X Y S) (frameWord (wordBatch (componentRows G P)) (wordBatch (deletionRows G P Y S)))))
  have h := Machine.runs_indexedAll checkDeletion G.n rest _ (runs_checkDeletion G P X Y hP S)
  have ha := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hN hr) h
  have hCore := Machine.runs_andQuery _ _ hB ha
  have hb : (decide (G.shoreConnected (P ∪ Y) S) && decide (∀ d, G.coreAt P X Y S d)) =
      decide (G.shoreConnected (P ∪ Y) S ∧ ∀ d, G.coreAt P X Y S d) := by
    rw [← Bool.decide_and]
  rw [hb] at hCore
  exact Machine.runs_compose _ _ _ _ _ (runs_prepareCore G P X Y S) hCore

end BoundedWeights
