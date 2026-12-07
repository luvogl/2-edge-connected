module

public import Solution.Paths.RetentionQueries
public import Solution.Machines.Framing
import Solution.Graph.ArcEncoding
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.IndexedQueries
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Mark vertices with an active arc to the far side of a block. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

private def arcFlags (G : Graph) (X : Edges G) : Word :=
  (arcOrder G).map fun a => decide (a.1 ∈ X)

private def attachBank (G : Graph) (X : Edges G) (S : Shore G) : Word :=
  frameWord (wordBatch ((arcOrder G).map (endpointFrame G))) (frameWord (arcFlags G X) (setWord S))

private noncomputable def entersFarSide : Machine :=
  let slot := Machine.keepFrameContext
  let dataWord := Machine.takeFramePayload
  let u := dataWord.compose Machine.keepFrameContext
  let bank := dataWord.compose Machine.takeFramePayload
  let table := bank.compose Machine.keepFrameContext
  let tail := bank.compose Machine.takeFramePayload
  let flags := tail.compose Machine.keepFrameContext
  let far := tail.compose Machine.takeFramePayload
  let row := (slot.pairOutput table).compose Machine.batchAt
  let source := row.compose Machine.keepFrameContext
  let target := row.compose Machine.takeFramePayload
  let active := (slot.pairOutput flags).compose Machine.bitAt
  let delim := Machine.reverseAppend [false]
  let atSource := (u.compose delim).equalUnaryQuery (source.compose delim)
  let atFar := (target.pairOutput far).compose Machine.bitAt
  active.andQuery (atSource.andQuery atFar)

private lemma runs_entersFarSide (G : Graph) (X : Edges G) (S : Shore G) (u : V G) (i : Fin (arcOrder G).length) :
    let a := (arcOrder G).get i
    entersFarSide.runs (frameWord (List.replicate i.val true) (frameWord (List.replicate u.val true) (attachBank G X S)))
      [decide (a.1 ∈ X ∧ (G.arcEnds a).1 = u ∧ (G.arcEnds a).2 ∈ S)] := by
  let a := (arcOrder G).get i
  let table := wordBatch ((arcOrder G).map (endpointFrame G))
  let flags := arcFlags G X
  let tail := frameWord flags (setWord S)
  let bank := attachBank G X S
  let uIndex := List.replicate u.val true
  let slot := List.replicate i.val true
  let dataWord := frameWord uIndex bank
  let input := frameWord slot dataWord
  have hI := Machine.runs_keepFrameContext slot dataWord
  have hd := Machine.runs_takeFramePayload slot dataWord
  have hU := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext uIndex bank)
  have hBank := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload uIndex bank)
  have hT := Machine.runs_compose _ _ _ _ _ hBank (Machine.runs_keepFrameContext table tail)
  have hTail := Machine.runs_compose _ _ _ _ _ hBank (Machine.runs_takeFramePayload table tail)
  have hFlags := Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_keepFrameContext flags (setWord S))
  have hFar := Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_takeFramePayload flags (setWord S))
  have ha := Machine.runs_bitAt flags i.val (by simp [flags,arcFlags])
  simp only [flags,arcFlags,List.getElem_map,← List.get_eq_getElem] at ha
  have hAct := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hI hFlags) ha
  have he := Machine.runs_batchAt ((arcOrder G).map (endpointFrame G)) i.val (by simp)
  simp only [List.getElem_map,← List.get_eq_getElem] at he
  have hR := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hI hT) he
  let source := (G.arcEnds a).1
  let target := (G.arcEnds a).2
  let l := List.replicate source.val true
  let r := List.replicate target.val true
  have hSource := Machine.runs_compose _ _ _ _ _ hR (Machine.runs_keepFrameContext l r)
  have hTarget := Machine.runs_compose _ _ _ _ _ hR (Machine.runs_takeFramePayload l r)
  have hDelim (v : V G) : (Machine.reverseAppend [false]).runs (List.replicate v.val true) (unaryIndexWord v.val) := by
    simpa only [unaryIndexWord,List.reverse_replicate] using Machine.runs_reverseAppend [false] (List.replicate v.val true)
  have hAtU := Machine.runs_equalUnaryQuery _ _ (Machine.runs_compose _ _ _ _ _ hU (hDelim u))
    (Machine.runs_compose _ _ _ _ _ hSource (hDelim source))
  have huEq : decide (u.val = source.val) = decide (source = u) := decide_eq_decide.mpr (Fin.val_inj.trans eq_comm)
  rw [huEq] at hAtU
  have hb := Machine.runs_bitAt (setWord S) target.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
  have hAtFar := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hTarget hFar) hb
  simpa only [entersFarSide,input,slot,dataWord,uIndex,bank,Bool.decide_and,source,target,a,Fin.eta] using
    Machine.runs_andQuery _ _ hAct (Machine.runs_andQuery _ _ hAtU hAtFar)

private noncomputable def attachmentBit : Machine :=
  let i := Machine.keepFrameContext
  let dataWord := Machine.takeFramePayload
  let shore := dataWord.compose Machine.keepFrameContext
  let bank := dataWord.compose Machine.takeFramePayload
  let flags := (bank.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let count := flags.compose (Machine.mapWord (fun _ => [true]) [])
  let here := (i.pairOutput shore).compose Machine.bitAt
  let there := (count.pairOutput (i.pairOutput bank)).compose (Machine.indexedExists entersFarSide)
  here.andQuery there

private lemma runs_attachmentBit (G : Graph) (X : Edges G) (C S : Shore G) (u : V G) :
    attachmentBit.runs (frameWord (List.replicate u.val true) (frameWord (setWord C) (attachBank G X S)))
      [decide (u ∈ G.attachmentMask X C S)] := by
  let i := List.replicate u.val true
  let source := setWord C
  let bank := attachBank G X S
  let shared := frameWord source bank
  let input := frameWord i shared
  let table := wordBatch ((arcOrder G).map (endpointFrame G))
  let flags := arcFlags G X
  let tail := frameWord flags (setWord S)
  have hi := Machine.runs_keepFrameContext i shared
  have hd := Machine.runs_takeFramePayload i shared
  have hC := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext source bank)
  have hBank := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload source bank)
  have hb := Machine.runs_compose _ _ _ _ _ hBank (Machine.runs_takeFramePayload table tail)
  have hFlags := Machine.runs_compose _ _ _ _ _ hb (Machine.runs_keepFrameContext flags (setWord S))
  have hn := Machine.runs_mapWord (fun _ => [true]) [] flags
  simp only [← List.map_eq_flatMap,List.map_const',List.append_nil,flags,arcFlags,List.length_map] at hn
  have hCount := Machine.runs_compose _ _ _ _ _ hFlags hn
  have hbit := Machine.runs_bitAt source u.val (by simp [source,setWord])
  simp only [source,setWord,List.getElem_ofFn,Fin.eta] at hbit
  have hHere := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hC) hbit
  let p (j : Fin (arcOrder G).length) :=
    let a := (arcOrder G).get j
    a.1 ∈ X ∧ (G.arcEnds a).1 = u ∧ (G.arcEnds a).2 ∈ S
  have h := Machine.runs_indexedExists entersFarSide (arcOrder G).length (frameWord i bank) p (runs_entersFarSide G X S u)
  have hThere := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hCount
    (Machine.runs_pairOutput _ _ input _ _ hi hBank)) h
  have hBoth := Machine.runs_andQuery _ _ hHere hThere
  have he : (decide (u ∈ C) && decide (∃ j, p j)) = decide (u ∈ G.attachmentMask X C S) := by
    rw [← Bool.decide_and]
    apply decide_eq_decide.mpr
    simp only [attachmentMask,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hu,j,hp⟩
      let a := (arcOrder G).get j
      exact ⟨hu,a.1,hp.1,a.2,hp.2⟩
    · rintro ⟨hu,e,he,b,hb⟩
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp (mem_arcOrder G (e,b))
      refine ⟨hu,j,?_⟩
      change let a := (arcOrder G).get j; a.1 ∈ X ∧ (G.arcEnds a).1 = u ∧ (G.arcEnds a).2 ∈ S
      rw [hj]
      exact ⟨he,hb⟩
  rw [he] at hBoth
  exact hBoth

private noncomputable def markAttachments : Machine :=
  let dataWord := Machine.takeFramePayload
  let graph := Machine.keepFrameContext
  let edges := dataWord.compose Machine.keepFrameContext
  let shores := dataWord.compose Machine.takeFramePayload
  let C := shores.compose Machine.keepFrameContext
  let S := shores.compose Machine.takeFramePayload
  let table := graph.compose Machine.arcEndpointTable
  let flags := edges.concatOutput edges
  let bank := table.pairOutput (flags.pairOutput S)
  (graph.compose Machine.takeUnaryPrefix).pairOutput (C.pairOutput bank)

noncomputable def Machine.attachmentMask : Machine := markAttachments.compose (Machine.indexedBatch attachmentBit)

theorem Machine.runs_attachmentMask (G : Graph) (X : Edges G) (C S : Shore G) :
    Machine.attachmentMask.runs (frameWord (graphWord G) (frameWord (setWord X) (frameWord (setWord C) (setWord S))))
      (setWord (G.attachmentMask X C S)) := by
  let shores := frameWord (setWord C) (setWord S)
  let payload := frameWord (setWord X) shores
  let input := frameWord (graphWord G) payload
  have hg := Machine.runs_keepFrameContext (graphWord G) payload
  have hd := Machine.runs_takeFramePayload (graphWord G) payload
  have hx := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext (setWord X) shores)
  have hs := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload (setWord X) shores)
  have hc := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_keepFrameContext (setWord C) (setWord S))
  have hFar := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_takeFramePayload (setWord C) (setWord S))
  have hEndpoints := Machine.runs_arcEndpointTable G []
  rw [List.append_nil] at hEndpoints
  have ht := Machine.runs_compose _ _ _ _ _ hg hEndpoints
  have hf := Machine.runs_concatOutput _ _ input _ _ hx hx
  have he : setWord X ++ setWord X = arcFlags G X := by
    simp only [arcFlags,arcOrder,List.map_append,List.map_ofFn,Function.comp_def,setWord]
  rw [he] at hf
  have hn : Machine.takeUnaryPrefix.runs (graphWord G) (List.replicate G.n true) := by
    simp only [graphWord,List.append_assoc,List.singleton_append]
    exact Machine.runs_takeUnaryPrefix G.n _
  have hCount := Machine.runs_compose _ _ _ _ _ hg hn
  have hBank := Machine.runs_pairOutput _ _ input _ _ ht (Machine.runs_pairOutput _ _ input _ _ hf hFar)
  have hp := Machine.runs_pairOutput _ _ input _ _ hCount (Machine.runs_pairOutput _ _ input _ _ hc hBank)
  have h := Machine.runs_indexedBatch attachmentBit G.n _ _ (runs_attachmentBit G X C S)
  rw [flatten_ofFn_singleton] at h
  exact Machine.runs_compose _ _ _ _ _ hp h

end BoundedWeights
