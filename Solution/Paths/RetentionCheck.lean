module

public import Solution.Paths.RetentionBankEncoding
public import Solution.Paths.BlockTables
import Solution.Graph.ArcEncoding
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.IndexedQueries
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Verify retention across all exterior-edge seeds. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def retentionInput (G : Graph) (P X Y : Edges G) : Word :=
  frameWord (graphWord G) (frameWord (setWord P) (frameWord (setWord X) (setWord Y)))

private def checkInput (G : Graph) (P X Y : Edges G) : Word :=
  frameWord (wordBatch ((arcOrder G).map (endpointFrame G)))
    (frameWord (wordBatch (List.ofFn fun e : E G => setWord (G.blockShore P X e))) (retentionInput G P X Y))

private noncomputable def checkSeed : Machine :=
  let i := Machine.keepFrameContext
  let dataWord := Machine.takeFramePayload
  let ends := dataWord.compose Machine.keepFrameContext
  let rest := dataWord.compose Machine.takeFramePayload
  let blocks := rest.compose Machine.keepFrameContext
  let input := rest.compose Machine.takeFramePayload
  let graph := input.compose Machine.keepFrameContext
  let args := input.compose Machine.takeFramePayload
  let P := args.compose Machine.keepFrameContext
  let links := args.compose Machine.takeFramePayload
  let X := links.compose Machine.keepFrameContext
  let Y := links.compose Machine.takeFramePayload
  let seed := (i.pairOutput ends).compose Machine.batchAt
  let shore := (i.pairOutput blocks).compose Machine.batchAt
  let original := (i.pairOutput X).compose Machine.bitAt
  let core := graph.pairOutput (P.pairOutput (X.pairOutput (Y.pairOutput shore)))
  let test := (seed.pairOutput core).compose Machine.retentionBlock
  original.negateBit.orQuery test

private lemma runs_checkSeed (G : Graph) (P X Y : Edges G) (hP : G.forest P) (e : E G) :
    checkSeed.runs (frameWord (List.replicate e.val true) (checkInput G P X Y))
      [decide (e ∈ X → G.retainedShore P X Y e)] := by
  let ends := (arcOrder G).map (endpointFrame G)
  let blocks := List.ofFn fun e : E G => setWord (G.blockShore P X e)
  let links := frameWord (setWord X) (setWord Y)
  let args := frameWord (setWord P) links
  let input := retentionInput G P X Y
  let rest := frameWord (wordBatch blocks) input
  let dataWord := checkInput G P X Y
  let i := List.replicate e.val true
  let w := frameWord i dataWord
  have hi := Machine.runs_keepFrameContext i dataWord
  have hd := Machine.runs_takeFramePayload i dataWord
  have hEnds := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext (wordBatch ends) rest)
  have hRest := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload (wordBatch ends) rest)
  have hBlocks := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_keepFrameContext (wordBatch blocks) input)
  have hInput := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_takeFramePayload (wordBatch blocks) input)
  have hg := Machine.runs_compose _ _ _ _ _ hInput (Machine.runs_keepFrameContext (graphWord G) args)
  have hArgs := Machine.runs_compose _ _ _ _ _ hInput (Machine.runs_takeFramePayload (graphWord G) args)
  have hp := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_keepFrameContext (setWord P) links)
  have hl := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_takeFramePayload (setWord P) links)
  have hx := Machine.runs_compose _ _ _ _ _ hl (Machine.runs_keepFrameContext (setWord X) (setWord Y))
  have hy := Machine.runs_compose _ _ _ _ _ hl (Machine.runs_takeFramePayload (setWord X) (setWord Y))
  have hBound : e.val < ends.length := by
    simp only [ends,List.length_map,arcOrder_length]
    exact e.isLt.trans_le (Nat.le_add_right _ _)
  have hGet := Machine.runs_batchAt ends e.val hBound
  have hKey : ends[e.val] = endpointFrame G (e,false) := by
    simp only [ends,arcOrder,List.getElem_map]
    rw [List.getElem_append_left (by simp)]
    simp
  rw [hKey] at hGet
  have hSeed := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hEnds) hGet
  have hBlock := Machine.runs_batchAt blocks e.val (by simp [blocks])
  simp only [blocks,List.getElem_ofFn,Fin.eta] at hBlock
  have hShore := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hBlocks) hBlock
  have hBit := Machine.runs_bitAt (setWord X) e.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hBit
  have hOriginal := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hx) hBit
  have hCore := Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hp
    (Machine.runs_pairOutput _ _ w _ _ hx (Machine.runs_pairOutput _ _ w _ _ hy hShore)))
  have hTest := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hSeed hCore)
    (Machine.runs_retentionBlock G P X Y hP e)
  have h := Machine.runs_orQuery _ _ (Machine.runs_negateBit _ hOriginal) hTest
  have he : (!decide (e ∈ X) || decide (G.retainedShore P X Y e)) = decide (e ∈ X → G.retainedShore P X Y e) := by
    rw [← decide_not,← Bool.decide_or]
    exact decide_eq_decide.mpr (by tauto)
  rw [he] at h
  exact h

private noncomputable def setupRetention : Machine :=
  let graph := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let P := args.compose Machine.keepFrameContext
  let X := (args.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let blocks := (graph.pairOutput (P.pairOutput X)).compose Machine.blockMasks
  (graph.compose Machine.arcEndpointTable).pairOutput (blocks.pairOutput Machine.identityWord)

private lemma runs_setupRetention (G : Graph) (P X Y : Edges G) :
    setupRetention.runs (retentionInput G P X Y) (checkInput G P X Y) := by
  let links := frameWord (setWord X) (setWord Y)
  let args := frameWord (setWord P) links
  let w := retentionInput G P X Y
  have hg := Machine.runs_keepFrameContext (graphWord G) args
  have ha := Machine.runs_takeFramePayload (graphWord G) args
  have hp := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext (setWord P) links)
  have hL := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload (setWord P) links)
  have hx := Machine.runs_compose _ _ _ _ _ hL (Machine.runs_keepFrameContext (setWord X) (setWord Y))
  have ht := Machine.runs_arcEndpointTable G []
  rw [List.append_nil] at ht
  have hBlocks := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hg
    (Machine.runs_pairOutput _ _ w _ _ hp hx)) (Machine.runs_blockMasks G P X)
  exact Machine.runs_pairOutput _ _ w _ _ (Machine.runs_compose _ _ _ _ _ hg ht)
    (Machine.runs_pairOutput _ _ w _ _ hBlocks (Machine.runs_identityWord w))

noncomputable def Machine.checkRetention : Machine :=
  ((Machine.keepFrameContext.compose Machine.edgeCount).pairOutput setupRetention).compose (Machine.indexedAll checkSeed)

theorem Machine.runs_checkRetention (G : Graph) (P X Y : Edges G) (hP : G.forest P)
    (hx : X ⊆ G.exterior P) (hy : Y ⊆ X) :
    Machine.checkRetention.runs (retentionInput G P X Y) [decide (G.retained P X Y)] := by
  let args := frameWord (setWord P) (frameWord (setWord X) (setWord Y))
  have hm := Machine.runs_edgeCount G []
  rw [List.append_nil] at hm
  have hn := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (graphWord G) args) hm
  have hp := Machine.runs_pairOutput _ _ _ _ _ hn (runs_setupRetention G P X Y)
  have h := Machine.runs_indexedAll checkSeed G.m _ _ (runs_checkSeed G P X Y hP)
  have he : decide (∀ e ∈ X, G.retainedShore P X Y e) = decide (G.retained P X Y) :=
    decide_eq_decide.mpr (retained_iff_seed_checks G hx hy).symm
  rw [he] at h
  exact Machine.runs_compose _ _ _ _ _ hp h

end BoundedWeights
