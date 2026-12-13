module

public import Solution.Packing.PairTicks
import Solution.Machines.BoundedIndices
import Solution.Machines.ComponentMasks
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.MaskOperations
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordTransforms

/-! Extract and encode two disjoint rooted trees from an integral directed cut point. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

private lemma arcsWord_empty (G : Graph) :
    G.arcsWord ∅ = List.replicate (G.m+G.m) false := by
  simp [Graph.arcsWord,setWord,List.replicate_append_replicate]

private noncomputable def preparePair : Machine :=
  let G := Machine.keepFrameContext
  let n := G.compose Machine.takeUnaryPrefix
  let m := G.compose Machine.edgeCount
  let arcs := m.concatOutput m
  let table := G.compose Machine.arcEndpointTable
  let header := n.pairOutput (arcs.pairOutput table)
  let args := Machine.takeFramePayload
  let root := args.compose Machine.keepFrameContext
  let label := (root.concatOutput n).compose (boundedBinaryIndexMachine.compose Machine.takeUnaryPrefix)
  let available := args.compose Machine.takeFramePayload
  let rootMask := (label.pairOutput (n.pairOutput Machine.identityWord)).compose Machine.singletonMask
  let empty := arcs.compose (Machine.mapWord (fun _ => [false]) [])
  let initial := available.pairOutput (rootMask.pairOutput (rootMask.pairOutput (empty.pairOutput empty)))
  let fuel := n.concatOutput n
  let jobs := (fuel.pairOutput (header.compose Machine.frameEntry)).compose Machine.repeatWord
  initial.pairOutput jobs

private lemma runs_preparePair (G : Graph) (r : V G) (D : Arcs G) :
    preparePair.runs (frameWord (graphWord G) (frameWord (natWord r.val) (G.arcsWord D)))
      (frameWord (PairState.initial r D).word (wordBatch (List.replicate (G.n+G.n) G.directedHeader))) := by
  let n := List.replicate G.n true
  let m := List.replicate G.m true
  let arcs := List.replicate (G.m+G.m) true
  let root := natWord r.val
  let args := frameWord root (G.arcsWord D)
  let w := frameWord (graphWord G) args
  have hg := Machine.runs_keepFrameContext (graphWord G) args
  have hn₀ : Machine.takeUnaryPrefix.runs (graphWord G) n := by
    simp only [graphWord,List.append_assoc,List.singleton_append,n]
    exact Machine.runs_takeUnaryPrefix G.n _
  have hm₀ := Machine.runs_edgeCount G []
  rw [List.append_nil] at hm₀
  have ht₀ := Machine.runs_arcEndpointTable G []
  rw [List.append_nil,← G.directedTable_eq] at ht₀
  have hn := Machine.runs_compose _ _ _ _ _ hg hn₀
  have hm := Machine.runs_compose _ _ _ _ _ hg hm₀
  have hA := Machine.runs_concatOutput _ _ w _ _ hm hm
  rw [List.replicate_append_replicate] at hA
  have ht := Machine.runs_compose _ _ _ _ _ hg ht₀
  have hH := Machine.runs_pairOutput _ _ w _ _ hn (Machine.runs_pairOutput _ _ w _ _ hA ht)
  have hArgs := Machine.runs_takeFramePayload (graphWord G) args
  have hR := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_keepFrameContext root (G.arcsWord D))
  have hD := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_takeFramePayload root (G.arcsWord D))
  have hDec := Machine.runs_boundedBinaryIndex r.val n (by simpa only [n,List.length_replicate] using r.isLt.le)
  have hLabel := Machine.runs_takeUnaryPrefix r.val n
  have hUnary : Machine.takeUnaryPrefix.runs (unaryIndexWord r.val ++ n) (List.replicate r.val true) := by
    simpa only [unaryIndexWord,List.append_assoc,List.singleton_append] using hLabel
  have hL := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hR hn) (Machine.runs_compose _ _ _ _ _ hDec hUnary)
  have hMask := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hL
    (Machine.runs_pairOutput _ _ w _ _ hn (Machine.runs_identityWord w))) (Machine.runs_singletonMask r w)
  have hEmpty₀ := Machine.runs_mapWord (fun _ => [false]) [] arcs
  simp only [arcs,← List.map_eq_flatMap,List.map_replicate,List.append_nil,← arcsWord_empty G] at hEmpty₀
  have hEmpty := Machine.runs_compose _ _ _ _ _ hA hEmpty₀
  have hInit := Machine.runs_pairOutput _ _ w _ _ hD (Machine.runs_pairOutput _ _ w _ _ hMask
    (Machine.runs_pairOutput _ _ w _ _ hMask (Machine.runs_pairOutput _ _ w _ _ hEmpty hEmpty)))
  have hFuel := Machine.runs_concatOutput _ _ w _ _ hn hn
  rw [List.replicate_append_replicate] at hFuel
  have hEntry : Machine.frameEntry.runs G.directedHeader (batchEntryWord G.directedHeader) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry G.directedHeader
  have hJ := Machine.runs_compose _ _ _ _ _ hH hEntry
  have hJobs := Machine.runs_repeatWord (G.n+G.n) (batchEntryWord G.directedHeader)
  have hOut : (List.replicate (G.n+G.n) (batchEntryWord G.directedHeader)).flatten =
      wordBatch (List.replicate (G.n+G.n) G.directedHeader) := by
    simp only [wordBatch,List.flatMap_replicate]
  rw [hOut] at hJobs
  exact Machine.runs_pairOutput _ _ w _ _ hInit
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hFuel hJ) hJobs)

private noncomputable def pairOutputWord : Machine :=
  let trees := Machine.takeFramePayload.compose (Machine.takeFramePayload.compose Machine.takeFramePayload)
  trees.compose (Machine.zipMasks (· || ·))

private lemma runs_pairOutputWord {G : Graph} (q : PairState G) :
    pairOutputWord.runs q.word (G.packedUnionWord (q.firstTree,q.secondTree)) := by
  let P := G.arcsWord q.firstTree
  let Q := G.arcsWord q.secondTree
  let trees := frameWord P Q
  let rest := frameWord (setWord q.firstShore) (frameWord (setWord q.secondShore) trees)
  have h := Machine.runs_takeFramePayload (G.arcsWord q.remaining) rest
  have hs := Machine.runs_takeFramePayload (setWord q.firstShore) (frameWord (setWord q.secondShore) trees)
  have ht := Machine.runs_takeFramePayload (setWord q.secondShore) trees
  have hT := Machine.runs_compose _ _ _ _ _ h (Machine.runs_compose _ _ _ _ _ hs ht)
  have hl : P.length = Q.length := by simp [P,Q,G.arcsWord_arcMask,setWord]
  have hzip := Machine.runs_zipMasks (· || ·) P Q hl
  have he : List.zipWith (· || ·) P Q = G.packedUnionWord (q.firstTree,q.secondTree) := by
    simp only [P,Q,Graph.packedUnionWord,G.arcsWord_arcMask]
    apply zipMasks_setWord
    intro e
    simp [Bool.decide_or]
  rw [he] at hzip
  exact Machine.runs_compose _ _ _ _ _ hT hzip

noncomputable def Machine.rootedTreePair : Machine := preparePair.compose (Machine.foldPair.compose pairOutputWord)

theorem Machine.runs_rootedTreePair (G : Graph) (r : V G) (D : Arcs G)
    (hD : ∀ U : Shore G, U.Nonempty → r ∉ U → 2 ≤ (enteringArcs G D U).card) :
    ∃ P : Pair G, G.packedPair r P ∧ P.1 ∪ P.2 ⊆ D ∧
      Machine.rootedTreePair.runs (frameWord (graphWord G) (frameWord (natWord r.val) (G.arcsWord D))) (G.packedUnionWord P) := by
  let q := PairState.initial r D
  have hValid := PairState.initial_valid r D hD
  have hFuel : q.deficit ≤ G.n+G.n := by
    simp only [q,PairState.deficit,PairState.initial,card_singleton]
    omega
  obtain ⟨final,hRun,hFinal,hComplete⟩ := Machine.runs_foldPair q r D hValid (G.n+G.n) hFuel
  obtain ⟨hPair,hSub⟩ := final.packed_of_complete r D hFinal hComplete
  refine ⟨(final.firstTree,final.secondTree),hPair,hSub,?_⟩
  exact Machine.runs_compose _ _ _ _ _ (runs_preparePair G r D)
    (Machine.runs_compose _ _ _ _ _ hRun (runs_pairOutputWord final))

end WeightedECSS
