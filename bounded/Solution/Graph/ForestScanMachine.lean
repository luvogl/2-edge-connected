module

public import Solution.Graph.ForestScan
public import Solution.Graph.ArcEncoding
import Solution.Graph.Connectivity
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskOperations
import Solution.Machines.SharedBatches
import Solution.Machines.UnaryIndices
import Solution.Machines.UnaryLookups
import Solution.Machines.WordFolds
import Solution.Graph.JoinEncoding

/-! A width-preserving forest scan using the marked-graph connectivity query. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

private def scanContext (G : Graph) (S : Edges G) : Word :=
  frameWord (graphWord G) (frameWord (setWord S) (wordBatch ((arcOrder G).map (endpointFrame G))))

private noncomputable def inspectForestEdge : Machine :=
  let state := Machine.keepFrameContext
  let entry := Machine.takeFramePayload.compose Machine.frameUnaryIndex
  let i := entry.compose Machine.keepFrameContext
  let dataWord := entry.compose Machine.takeFramePayload
  let graph := dataWord.compose Machine.keepFrameContext
  let fields := dataWord.compose Machine.takeFramePayload
  let allowed := fields.compose Machine.keepFrameContext
  let table := fields.compose Machine.takeFramePayload
  let ends := (i.pairOutput table).compose Machine.batchAt
  let u := ends.compose Machine.keepFrameContext
  let v := ends.compose Machine.takeFramePayload
  let joined := (u.pairOutput (v.pairOutput (graph.pairOutput state))).compose Machine.graphJoin
  let keep := ((i.pairOutput allowed).compose Machine.bitAt).andQuery joined.negateBit
  keep.chooseQuery ((i.pairOutput state).compose Machine.insertMaskBit) state

private lemma runs_inspectForestEdge (G : Graph) (S A : Edges G) (e : E G) :
    inspectForestEdge.runs (frameWord (setWord A) (unaryIndexWord e.val ++ scanContext G S))
      (setWord (G.forestScanStep S A e)) := by
  classical
  let i := List.replicate e.val true
  let C := scanContext G S
  let EWord := unaryIndexWord e.val ++ C
  let T := wordBatch ((arcOrder G).map (endpointFrame G))
  let fields := frameWord (setWord S) T
  let input := frameWord (setWord A) EWord
  have hState := Machine.runs_keepFrameContext (setWord A) EWord
  have hEntry := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (setWord A) EWord)
    (Machine.runs_frameUnaryIndex e.val C)
  have hi := Machine.runs_compose _ _ _ _ _ hEntry (Machine.runs_keepFrameContext i C)
  have hData := Machine.runs_compose _ _ _ _ _ hEntry (Machine.runs_takeFramePayload i C)
  have hGraph := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_keepFrameContext (graphWord G) fields)
  have hFields := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_takeFramePayload (graphWord G) fields)
  have hAllowed := Machine.runs_compose _ _ _ _ _ hFields (Machine.runs_keepFrameContext (setWord S) T)
  have hTable := Machine.runs_compose _ _ _ _ _ hFields (Machine.runs_takeFramePayload (setWord S) T)
  have hAt := Machine.runs_batchAt ((arcOrder G).map (endpointFrame G)) e.val (by
    rw [List.length_map,arcOrder_length]
    omega)
  rw [arcEndpointAt_edge G e] at hAt
  have hEnds := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hTable) hAt
  let u := List.replicate (G.ends e).1.val true
  let v := List.replicate (G.ends e).2.val true
  have hu := Machine.runs_compose _ _ _ _ _ hEnds (Machine.runs_keepFrameContext u v)
  have hv := Machine.runs_compose _ _ _ _ _ hEnds (Machine.runs_takeFramePayload u v)
  have hJ := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hu
    (Machine.runs_pairOutput _ _ input _ _ hv (Machine.runs_pairOutput _ _ input _ _ hGraph hState)))
    (Machine.runs_graphJoin G A (G.ends e).1 (G.ends e).2)
  have hFlag := Machine.runs_bitAt (setWord S) e.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hFlag
  have hIsAllowed := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hAllowed) hFlag
  have hTest := Machine.runs_andQuery _ _ hIsAllowed (Machine.runs_negateBit _ hJ)
  have hBool : (decide (e ∈ S) && !decide ((G.ends e).2 ∈ G.component A (G.ends e).1)) =
      decide (e ∈ S ∧ ¬ G.joined A (G.ends e).1 (G.ends e).2) := by
    by_cases h : G.joined A (G.ends e).1 (G.ends e).2 <;> simp [Graph.mem_component_iff,h]
  rw [hBool] at hTest
  have hAdd := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hState)
    (Machine.runs_insertMaskBit A e)
  exact Machine.runs_chooseQuery _ _ _ hTest
    (fun h => by
      have he : G.forestScanStep S A e = insert e A := ite_eq_left (of_decide_eq_true h)
      exact he.symm ▸ hAdd)
    (fun h => by
      have he : G.forestScanStep S A e = A := ite_eq_right (of_decide_eq_false h)
      exact he.symm ▸ hState)

private lemma forestScanTrace (G : Graph) (S : Edges G) (es : List (E G)) (A : Edges G) :
    WidthPreservingWordFold inspectForestEdge (setWord A)
      (es.map fun e => unaryIndexWord e.val ++ scanContext G S)
      (setWord (es.foldl (G.forestScanStep S) A)) := by
  induction es generalizing A with
  | nil => exact .nil _
  | cons e es ih =>
    exact .cons (runs_inspectForestEdge G S A e) (by simp [setWord]) (ih (G.forestScanStep S A e))

private noncomputable def prepareForestScan : Machine :=
  let graph := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let allowed := args.compose Machine.keepFrameContext
  let initial := args.compose Machine.takeFramePayload
  let endpoints := graph.compose Machine.arcEndpointTable
  let shared := graph.pairOutput (allowed.pairOutput endpoints)
  let jobs := (graph.compose Machine.edgeCount).compose Machine.listUnaryIndices
  initial.pairOutput ((shared.pairOutput jobs).compose Machine.shareBatch)

private lemma runs_prepareForestScan (G : Graph) (S A : Edges G) :
    prepareForestScan.runs (frameWord (graphWord G) (frameWord (setWord S) (setWord A)))
      (frameWord (setWord A) (wordBatch ((List.finRange G.m).map fun e => unaryIndexWord e.val ++ scanContext G S))) := by
  let g := graphWord G
  let q := frameWord (setWord S) (setWord A)
  let w := frameWord g q
  have hg := Machine.runs_keepFrameContext g q
  have hq := Machine.runs_takeFramePayload g q
  have hs := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_keepFrameContext (setWord S) (setWord A))
  have ha := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_takeFramePayload (setWord S) (setWord A))
  have he := Machine.runs_arcEndpointTable G []
  have hm := Machine.runs_edgeCount G []
  rw [List.append_nil] at he hm
  have he' := Machine.runs_compose _ _ _ _ _ hg he
  have hM := Machine.runs_compose _ _ _ _ _ hg hm
  have hl := Machine.runs_compose _ _ _ _ _ hM (Machine.runs_listUnaryIndices G.m)
  have hp := Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hs he')
  have hShare := Machine.runs_shareBatch (scanContext G S) ((List.range G.m).map unaryIndexWord)
  have hIds : (List.finRange G.m).map Fin.val = List.range G.m := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  have hWord : sharedBatchWord (scanContext G S) ((List.range G.m).map unaryIndexWord) =
      wordBatch ((List.finRange G.m).map fun e => unaryIndexWord e.val ++ scanContext G S) := by
    rw [← hIds]
    simp only [sharedBatchWord,List.map_map,Function.comp_def]
  rw [hWord] at hShare
  exact Machine.runs_pairOutput _ _ w _ _ ha (Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ w _ _ hp hl) hShare)

noncomputable def Machine.forestScan : Machine :=
  prepareForestScan.compose (Machine.foldWords inspectForestEdge)

theorem Machine.runs_forestScan (G : Graph) (S A : Edges G) :
    Machine.forestScan.runs (frameWord (graphWord G) (frameWord (setWord S) (setWord A)))
      (setWord (G.forestScan S A)) :=
  Machine.runs_compose _ _ _ _ _ (runs_prepareForestScan G S A)
    (Machine.runs_foldWords _ _ _ _ (forestScanTrace G S (List.finRange G.m) A))

end BoundedWeights
