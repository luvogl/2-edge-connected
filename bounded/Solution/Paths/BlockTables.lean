module

public import Solution.Paths.ShoreQueries
import Solution.Graph.ArcEncoding
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Compute the original vertices of each block seeded by an exterior edge. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def blockTableInput (G : Graph) (P X : Edges G) : Word :=
  frameWord (graphWord G) (frameWord (setWord P) (setWord X))

private def fullDeletionRows (G : Graph) (P X : Edges G) : List Word :=
  List.ofFn fun d : V G => shoreConnectivityTable G (P ∪ X) (univ \ G.component P d)

private def seedTable (G : Graph) := wordBatch ((arcOrder G).map (endpointFrame G))

private def blockData (G : Graph) (P X : Edges G) : Word :=
  frameWord (List.replicate G.n true) (frameWord (seedTable G) (wordBatch (fullDeletionRows G P X)))

private def blockDeletionQuery (G : Graph) (P X : Edges G) (e : E G) (w : V G) : Word :=
  frameWord (List.replicate w.val true) (frameWord (endpointFrame G (e,false)) (wordBatch (fullDeletionRows G P X)))

private noncomputable def blockSurvives : Machine :=
  let d := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let w := args.compose Machine.keepFrameContext
  let children := args.compose Machine.takeFramePayload
  let seeds := children.compose Machine.keepFrameContext
  let batch := children.compose Machine.takeFramePayload
  let entry := (d.pairOutput batch).compose Machine.batchAt
  let shore := entry.compose Machine.keepFrameContext
  let dropped := ((w.pairOutput shore).compose Machine.bitAt).negateBit
  let u := seeds.compose Machine.keepFrameContext
  let v := seeds.compose Machine.takeFramePayload
  let ru := (w.pairOutput (u.pairOutput entry)).compose Machine.shoreJoinQuery
  let rv := (w.pairOutput (v.pairOutput entry)).compose Machine.shoreJoinQuery
  dropped.orQuery (ru.orQuery rv)

private lemma runs_blockSurvives (G : Graph) (P X : Edges G) (e : E G) (w d : V G) :
    let C := G.component P d
    let S := univ \ C
    blockSurvives.runs (frameWord (List.replicate d.val true) (blockDeletionQuery G P X e w))
      [decide (w ∈ C ∨ G.shoreJoined (P ∪ X) S w (G.ends e).1 ∨ G.shoreJoined (P ∪ X) S w (G.ends e).2)] := by
  let C := G.component P d
  let S := univ \ C
  let u := (G.ends e).1
  let v := (G.ends e).2
  let seeds := endpointFrame G (e,false)
  let batch := wordBatch (fullDeletionRows G P X)
  let children := frameWord seeds batch
  let args := blockDeletionQuery G P X e w
  let wIndex := List.replicate w.val true
  let dIndex := List.replicate d.val true
  let input := frameWord dIndex args
  have hD := Machine.runs_keepFrameContext dIndex args
  have ha := Machine.runs_takeFramePayload dIndex args
  have hw := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext wIndex children)
  have hc := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload wIndex children)
  have hs := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_keepFrameContext seeds batch)
  have hb := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_takeFramePayload seeds batch)
  have hd := Machine.runs_batchAt (fullDeletionRows G P X) d.val (by simp [fullDeletionRows])
  simp only [fullDeletionRows,List.getElem_ofFn,Fin.eta] at hd
  have hEntry := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hD hb) hd
  have hMask := Machine.runs_compose _ _ _ _ _ hEntry
    (Machine.runs_keepFrameContext (setWord S) (wordBatch (List.ofFn fun i : V G =>
      setWord (G.component (G.induceEdges (P ∪ X) S) i))))
  have hBit := Machine.runs_bitAt (setWord S) w.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hBit
  have hAbsent := Machine.runs_negateBit _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hw hMask) hBit)
  have he : (!decide (w ∈ S)) = decide (w ∈ C) := by simp [S,mem_sdiff]
  rw [he] at hAbsent
  have hu := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_keepFrameContext (List.replicate u.val true) (List.replicate v.val true))
  have hv := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_takeFramePayload (List.replicate u.val true) (List.replicate v.val true))
  have hReachU := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ hw (Machine.runs_pairOutput _ _ input _ _ hu hEntry))
    (Machine.runs_shoreJoinQuery G (P ∪ X) S w u)
  have hReachV := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ hw (Machine.runs_pairOutput _ _ input _ _ hv hEntry))
    (Machine.runs_shoreJoinQuery G (P ∪ X) S w v)
  simpa only [blockSurvives,C,S,u,v,input,args,dIndex,Bool.decide_or] using
    Machine.runs_orQuery _ _ hAbsent (Machine.runs_orQuery _ _ hReachU hReachV)

private noncomputable def blockMemberBit : Machine :=
  let dataWord := Machine.takeFramePayload
  let seeds := dataWord.compose Machine.keepFrameContext
  let sizeAndBatch := dataWord.compose Machine.takeFramePayload
  let count := sizeAndBatch.compose Machine.keepFrameContext
  let batch := sizeAndBatch.compose Machine.takeFramePayload
  let w := Machine.keepFrameContext
  (count.pairOutput (w.pairOutput (seeds.pairOutput batch))).compose
    ((Machine.indexedBatch blockSurvives).compose Machine.allBits)

private lemma runs_blockMemberBit (G : Graph) (P X : Edges G) (e : E G) (w : V G) :
    blockMemberBit.runs (frameWord (List.replicate w.val true)
      (frameWord (endpointFrame G (e,false)) (frameWord (List.replicate G.n true) (wordBatch (fullDeletionRows G P X)))))
      [decide (w ∈ G.blockShore P X e)] := by
  let n := List.replicate G.n true
  let seeds := endpointFrame G (e,false)
  let batch := wordBatch (fullDeletionRows G P X)
  let countBatch := frameWord n batch
  let args := frameWord seeds countBatch
  let i := List.replicate w.val true
  let input := frameWord i args
  have hw := Machine.runs_keepFrameContext i args
  have hd := Machine.runs_takeFramePayload i args
  have hSeeds := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext seeds countBatch)
  have hArgs := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload seeds countBatch)
  have hn := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_keepFrameContext n batch)
  have hBatch := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_takeFramePayload n batch)
  have hp := Machine.runs_pairOutput _ _ input _ _ hn (Machine.runs_pairOutput _ _ input _ _ hw
    (Machine.runs_pairOutput _ _ input _ _ hSeeds hBatch))
  let condition (d : V G) :=
    let S := univ \ G.component P d
    w ∈ G.component P d ∨ G.shoreJoined (P ∪ X) S w (G.ends e).1 ∨ G.shoreJoined (P ∪ X) S w (G.ends e).2
  have hResults := Machine.runs_indexedBatch blockSurvives G.n (blockDeletionQuery G P X e w)
    (fun d => [decide (condition d)]) (runs_blockSurvives G P X e w)
  rw [flatten_ofFn_singleton] at hResults
  have hAll := Machine.runs_allBits (List.ofFn fun d => decide (condition d))
  have he : (List.ofFn fun d => decide (condition d)).all id = decide (w ∈ G.blockShore P X e) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,blockShore,mem_filter,mem_univ,true_and,List.all_eq_true,id_eq,List.mem_ofFn]
    constructor
    · intro h d
      exact of_decide_eq_true (h _ ⟨d,rfl⟩)
    · intro h b hb
      obtain ⟨d,rfl⟩ := hb
      exact decide_eq_true (h d)
  rw [he] at hAll
  exact Machine.runs_compose _ _ _ _ _ hp (Machine.runs_compose _ _ _ _ _ hResults hAll)

private noncomputable def blockMaskRow : Machine :=
  let i := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let count := args.compose Machine.keepFrameContext
  let bank := args.compose Machine.takeFramePayload
  let seeds := bank.compose Machine.keepFrameContext
  let tables := bank.compose Machine.takeFramePayload
  let ends := (i.pairOutput seeds).compose Machine.batchAt
  let dataWord := ends.pairOutput (count.pairOutput tables)
  ((count.pairOutput dataWord).compose (Machine.indexedBatch blockMemberBit)).compose Machine.frameEntry

private lemma runs_blockMaskRow (G : Graph) (P X : Edges G) (e : E G) :
    blockMaskRow.runs (frameWord (List.replicate e.val true) (blockData G P X))
      (batchEntryWord (setWord (G.blockShore P X e))) := by
  let n := List.replicate G.n true
  let batch := wordBatch (fullDeletionRows G P X)
  let seeds := seedTable G
  let bank := frameWord seeds batch
  let args := blockData G P X
  let i := List.replicate e.val true
  let input := frameWord i args
  have hi := Machine.runs_keepFrameContext i args
  have ha := Machine.runs_takeFramePayload i args
  have hn := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext n bank)
  have hb := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload n bank)
  have hSeedTable := Machine.runs_compose _ _ _ _ _ hb (Machine.runs_keepFrameContext seeds batch)
  have hTables := Machine.runs_compose _ _ _ _ _ hb (Machine.runs_takeFramePayload seeds batch)
  let labels := (arcOrder G).map (endpointFrame G)
  have hIndex : e.val < labels.length := by
    simp only [labels,List.length_map,arcOrder_length]
    exact e.isLt.trans_le (Nat.le_add_right _ _)
  have he := Machine.runs_batchAt labels e.val hIndex
  have hIndexEq : labels[e.val] = endpointFrame G (e,false) := by
    simp only [labels,arcOrder,List.getElem_map]
    rw [List.getElem_append_left (by simp)]
    simp
  rw [hIndexEq] at he
  have hEnds := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hSeedTable) he
  have hp := Machine.runs_pairOutput _ _ input _ _ hn (Machine.runs_pairOutput _ _ input _ _ hEnds
    (Machine.runs_pairOutput _ _ input _ _ hn hTables))
  have h := Machine.runs_indexedBatch blockMemberBit G.n _ _ (runs_blockMemberBit G P X e)
  rw [flatten_ofFn_singleton] at h
  have hMask := Machine.runs_compose _ _ _ _ _ hp h
  have he : Machine.frameEntry.runs (setWord (G.blockShore P X e)) (batchEntryWord (setWord (G.blockShore P X e))) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (setWord (G.blockShore P X e))
  exact Machine.runs_compose _ _ _ _ _ hMask he

private noncomputable def prepareBlockData : Machine :=
  let graph := Machine.keepFrameContext
  let concat := Machine.takeFramePayload
  let P := concat.compose Machine.keepFrameContext
  let X := concat.compose Machine.takeFramePayload
  let full := Machine.mapWord (fun _ => [true]) []
  let width := graph.compose Machine.takeUnaryPrefix
  let flags := (width.compose full)
  let deletions := (graph.pairOutput (P.pairOutput (X.pairOutput flags))).compose
    (Machine.deletionTables.compose Machine.takeFramePayload)
  width.pairOutput ((graph.compose Machine.arcEndpointTable).pairOutput deletions)

private lemma runs_prepareBlockData (G : Graph) (P X : Edges G) :
    prepareBlockData.runs (blockTableInput G P X) (blockData G P X) := by
  let tail := frameWord (setWord P) (setWord X)
  let input := blockTableInput G P X
  let width := List.replicate G.n true
  have hg := Machine.runs_keepFrameContext (graphWord G) tail
  have ha := Machine.runs_takeFramePayload (graphWord G) tail
  have hp := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext (setWord P) (setWord X))
  have hx := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload (setWord P) (setWord X))
  have hn : Machine.takeUnaryPrefix.runs (graphWord G) width := by
    simp only [graphWord,List.append_assoc,List.singleton_append]
    exact Machine.runs_takeUnaryPrefix G.n _
  have hN := Machine.runs_compose _ _ _ _ _ hg hn
  have hFlags := Machine.runs_mapWord (fun _ => [true]) [] width
  have hy : width.flatMap (fun _ => [true]) ++ [] = setWord (univ : Shore G) := by
    simp [width,← List.map_eq_flatMap,setWord,List.ofFn_const]
  rw [hy] at hFlags
  have hFull := Machine.runs_compose _ _ _ _ _ hN hFlags
  have hArgs := Machine.runs_pairOutput _ _ input _ _ hg
    (Machine.runs_pairOutput _ _ input _ _ hp (Machine.runs_pairOutput _ _ input _ _ hx hFull))
  have hDelete := Machine.runs_compose _ _ _ _ _ (Machine.runs_deletionTables G P X univ)
    (Machine.runs_takeFramePayload (shoreConnectivityTable G (P ∪ X) univ) (wordBatch (fullDeletionRows G P X)))
  have hEndpoints := Machine.runs_arcEndpointTable G []
  rw [List.append_nil] at hEndpoints
  exact Machine.runs_pairOutput _ _ input _ _ hN
    (Machine.runs_pairOutput _ _ input _ _ (Machine.runs_compose _ _ _ _ _ hg hEndpoints)
      (Machine.runs_compose _ _ _ _ _ hArgs hDelete))

noncomputable def Machine.blockMasks : Machine :=
  ((Machine.keepFrameContext.compose Machine.edgeCount).pairOutput prepareBlockData).compose (Machine.indexedBatch blockMaskRow)

theorem Machine.runs_blockMasks (G : Graph) (P X : Edges G) :
    Machine.blockMasks.runs (blockTableInput G P X)
      (wordBatch (List.ofFn fun e : E G => setWord (G.blockShore P X e))) := by
  have he := Machine.runs_edgeCount G []
  rw [List.append_nil] at he
  have hn := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (graphWord G) (frameWord (setWord P) (setWord X))) he
  have hp := Machine.runs_pairOutput _ _ _ _ _ hn (runs_prepareBlockData G P X)
  have h := Machine.runs_indexedBatch blockMaskRow G.m (blockData G P X) _ (runs_blockMaskRow G P X)
  simpa only [Machine.blockMasks,blockTableInput,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def] using
    Machine.runs_compose _ _ _ _ _ hp h

end BoundedWeights
