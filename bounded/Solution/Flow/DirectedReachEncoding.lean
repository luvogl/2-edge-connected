module

public import Solution.Flow.PairReachability
public import Solution.Optimization.BidirectedEncoding
public import Solution.Graph.ArcEncoding
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.EdgeEndpoints
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedMatrix
import Solution.Machines.IndexedQueries
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Reachability in a marked set of labelled directed arcs. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

@[expose] def Graph.arcMask (G : Graph) (D : Arcs G) : Finset (Fin (G.m+G.m)) :=
  univ.filter (fun i => G.bidirectedArc i ∈ D)

@[simp] lemma Graph.mem_arcMask (G : Graph) (D : Arcs G) (i : Fin (G.m+G.m)) :
    i ∈ G.arcMask D ↔ G.bidirectedArc i ∈ D := by simp [Graph.arcMask]

lemma Graph.arcMask_erase (G : Graph) (D : Arcs G) (i : Fin (G.m+G.m)) :
    G.arcMask (D.erase (G.bidirectedArc i)) = (G.arcMask D).erase i := by
  ext j
  simp [mem_erase, G.bidirectedArc.injective.eq_iff]

lemma Graph.arcsWord_arcMask (G : Graph) (D : Arcs G) : G.arcsWord D = setWord (G.arcMask D) := by
  simp only [Graph.arcsWord,setWord,mem_filter,mem_univ,true_and,Graph.mem_arcMask]
  exact (G.ofFn_bidirectedArc (fun a => decide (a ∈ D))).symm

@[expose] def Graph.directedTable (G : Graph) : Word :=
  wordBatch (List.ofFn (endpointFrame G ∘ G.bidirectedArc))

lemma Graph.directedTable_eq (G : Graph) : G.directedTable = wordBatch ((arcOrder G).map (endpointFrame G)) := by
  rw [Graph.directedTable,G.ofFn_bidirectedArc]
  simp only [arcOrder,List.map_append,List.map_ofFn,Function.comp_def]

private def directedAdjacent (G : Graph) (D : Arcs G) (v u : V G) : Bool :=
  decide (u = v ∨ ∃ a ∈ D, (G.arcEnds a).1 = u ∧ (G.arcEnds a).2 = v)

private lemma directedAdjacent_grow (G : Graph) (D : Arcs G) (A : Shore G) (v : V G) :
    (∃ u, directedAdjacent G D v u = true ∧ u ∈ A) ↔ v ∈ G.growDirected D A := by
  simp only [directedAdjacent,decide_eq_true_eq,Graph.growDirected,mem_union,mem_image,mem_filter]
  constructor
  · rintro ⟨u,rfl | ⟨a,ha,ht,hh⟩,hu⟩
    · exact Or.inl hu
    · exact Or.inr ⟨a,⟨ha,ht.symm ▸ hu⟩,hh⟩
  · rintro (h | ⟨a,⟨ha,ht⟩,hh⟩)
    · exact ⟨v,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr ⟨a,ha,rfl,hh⟩,ht⟩

@[expose] def directedArcData (G : Graph) (D : Arcs G) : Word :=
  frameWord (List.replicate (G.m+G.m) true) (frameWord (G.arcsWord D) G.directedTable)

private def directedPairInput (G : Graph) (D : Arcs G) (v u : V G) : Word :=
  frameWord (List.replicate u.val true) (frameWord (List.replicate v.val true)
    (frameWord (List.replicate G.n true) (directedArcData G D)))

private noncomputable def directedArcHere : Machine :=
  let i := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let u := args.compose Machine.contextUnaryField
  let next := args.compose Machine.takeFramePayload
  let v := next.compose Machine.contextUnaryField
  let extras := (next.compose Machine.takeFramePayload).compose Machine.takeFramePayload
  let tables := extras.compose Machine.takeFramePayload
  let flags := tables.compose Machine.keepFrameContext
  let arcs := tables.compose Machine.takeFramePayload
  let row := (i.pairOutput arcs).compose Machine.batchAt
  let low := row.compose Machine.contextUnaryField
  let high := (row.compose Machine.takeFramePayload).compose (Machine.reverseAppend [false])
  let active := (i.pairOutput flags).compose Machine.bitAt
  (low.equalUnaryQuery u).andQuery ((high.equalUnaryQuery v).andQuery active)

private lemma runs_directedArcHere (G : Graph) (D : Arcs G) (v u : V G) (i : Fin (G.m+G.m)) :
    let a := G.bidirectedArc i
    directedArcHere.runs (frameWord (List.replicate i.val true) (directedPairInput G D v u))
      [decide ((G.arcEnds a).1 = u ∧ (G.arcEnds a).2 = v ∧ a ∈ D)] := by
  let a := G.bidirectedArc i
  let I := List.replicate i.val true
  let U := List.replicate u.val true
  let V := List.replicate v.val true
  let n := List.replicate G.n true
  let m := List.replicate (G.m+G.m) true
  let tables := frameWord (G.arcsWord D) G.directedTable
  let extras := frameWord m tables
  let next := frameWord V (frameWord n extras)
  let args := directedPairInput G D v u
  let w := frameWord I args
  have hi := Machine.runs_keepFrameContext I args
  have ha := Machine.runs_takeFramePayload I args
  have hu := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_contextUnaryField u.val next)
  have hN := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload U next)
  have hv := Machine.runs_compose _ _ _ _ _ hN (Machine.runs_contextUnaryField v.val (frameWord n extras))
  have hData := Machine.runs_compose _ _ _ _ _ hN (Machine.runs_takeFramePayload V (frameWord n extras))
  have hMore := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_takeFramePayload n extras)
  have hTables := Machine.runs_compose _ _ _ _ _ hMore (Machine.runs_takeFramePayload m tables)
  have hFlags := Machine.runs_compose _ _ _ _ _ hTables (Machine.runs_keepFrameContext (G.arcsWord D) G.directedTable)
  have hArcs := Machine.runs_compose _ _ _ _ _ hTables (Machine.runs_takeFramePayload (G.arcsWord D) G.directedTable)
  have hRow := Machine.runs_batchAt (List.ofFn (endpointFrame G ∘ G.bidirectedArc)) i.val (by simp)
  simp only [List.getElem_ofFn,Function.comp_def,Fin.eta] at hRow
  have hr := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hArcs) hRow
  let lo := (G.arcEnds a).1
  let hiV := (G.arcEnds a).2
  have hLo := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_contextUnaryField lo.val (List.replicate hiV.val true))
  have hRest := Machine.runs_compose _ _ _ _ _ hr
    (Machine.runs_takeFramePayload (List.replicate lo.val true) (List.replicate hiV.val true))
  have hUnary : (Machine.reverseAppend [false]).runs (List.replicate hiV.val true) (unaryIndexWord hiV.val) := by
    simpa only [unaryIndexWord,List.reverse_replicate] using Machine.runs_reverseAppend [false] (List.replicate hiV.val true)
  have hHi := Machine.runs_compose _ _ _ _ _ hRest hUnary
  have hL := Machine.runs_equalUnaryQuery _ _ hLo hu
  have hH := Machine.runs_equalUnaryQuery _ _ hHi hv
  have hB := Machine.runs_bitAt (G.arcsWord D) i.val (by simp [G.arcsWord_arcMask,setWord])
  have hBit : Machine.bitAt.runs (frameWord I (G.arcsWord D)) [decide (a ∈ D)] := by
    simpa only [G.arcsWord_arcMask,setWord,List.getElem_ofFn,Fin.eta,Graph.mem_arcMask,a,I] using hB
  have hActive := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hFlags) hBit
  simpa only [directedArcHere,lo,hiV,a,Fin.val_inj,Bool.decide_and] using
    Machine.runs_andQuery _ _ hL (Machine.runs_andQuery _ _ hH hActive)

private noncomputable def directedMatrixBit : Machine :=
  let u := Machine.contextUnaryField
  let tail := Machine.takeFramePayload
  let v := tail.compose Machine.contextUnaryField
  let dataWord := ((tail.compose Machine.takeFramePayload).compose Machine.takeFramePayload)
  let count := dataWord.compose Machine.keepFrameContext
  let marked := (count.pairOutput Machine.identityWord).compose (Machine.indexedExists directedArcHere)
  (u.equalUnaryQuery v).orQuery marked

private lemma runs_directedMatrixBit (G : Graph) (D : Arcs G) (v u : V G) :
    directedMatrixBit.runs (directedPairInput G D v u) [directedAdjacent G D v u] := by
  let U := List.replicate u.val true
  let V := List.replicate v.val true
  let n := List.replicate G.n true
  let m := List.replicate (G.m+G.m) true
  let args := frameWord V (frameWord n (directedArcData G D))
  let w := directedPairInput G D v u
  have hu := Machine.runs_contextUnaryField u.val args
  have ht := Machine.runs_takeFramePayload U args
  have hv := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_contextUnaryField v.val (frameWord n (directedArcData G D)))
  have hd := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_takeFramePayload V (frameWord n (directedArcData G D)))
  have hData := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload n (directedArcData G D))
  have hm := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_keepFrameContext m (frameWord (G.arcsWord D) G.directedTable))
  have hExists := Machine.runs_indexedExists directedArcHere (G.m+G.m) w _ (runs_directedArcHere G D v u)
  have hActive := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hm (Machine.runs_identityWord w)) hExists
  have h := Machine.runs_orQuery _ _ (Machine.runs_equalUnaryQuery _ _ hu hv) hActive
  have hFlag : (decide (u.val = v.val) ||
      decide (∃ i : Fin (G.m+G.m), (G.arcEnds (G.bidirectedArc i)).1 = u ∧ (G.arcEnds (G.bidirectedArc i)).2 = v ∧ G.bidirectedArc i ∈ D)) =
      directedAdjacent G D v u := by
    rw [← Bool.decide_or,directedAdjacent]
    apply decide_eq_decide.mpr
    refine or_congr Fin.val_inj ?_
    constructor
    · rintro ⟨i,ht,hh,ha⟩
      exact ⟨G.bidirectedArc i,ha,ht,hh⟩
    · rintro ⟨a,ha,ht,hh⟩
      exact ⟨G.bidirectedArc.symm a,by simpa only [Equiv.apply_symm_apply] using And.intro ht (And.intro hh ha)⟩
  rw [hFlag] at h
  exact h

@[expose] def Graph.directedReachWord (G : Graph) (D : Arcs G) (A : Shore G) : Word :=
  frameWord (List.replicate G.n true) (frameWord (setWord A) (directedArcData G D))

noncomputable def Machine.markedDirectedReach : Machine :=
  let args := Machine.takeFramePayload
  let rounds := Machine.contextUnaryField
  let n := Machine.keepFrameContext
  let seed := (args.compose Machine.keepFrameContext).compose (Machine.mapWord (fun b => [true,b]) [false])
  let dataWord := args.compose Machine.takeFramePayload
  let matrix := (n.pairOutput dataWord).compose (Machine.indexedMatrix directedMatrixBit)
  (rounds.concatOutput (seed.concatOutput matrix)).compose reachabilityMachine

theorem Machine.runs_markedDirectedReach (G : Graph) (D : Arcs G) (A : Shore G) :
    Machine.markedDirectedReach.runs (G.directedReachWord D A) (setWord (G.directedReach D A)) := by
  let n := List.replicate G.n true
  let args := frameWord (setWord A) (directedArcData G D)
  let w := G.directedReachWord D A
  have hn := Machine.runs_keepFrameContext n args
  have hr := Machine.runs_contextUnaryField G.n args
  have ha := Machine.runs_takeFramePayload n args
  have hSeed := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext (setWord A) (directedArcData G D))
  have hS := Machine.runs_compose _ _ _ _ _ hSeed (Machine.runs_mapWord (fun b => [true,b]) [false] (setWord A))
  have hData := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload (setWord A) (directedArcData G D))
  have hMat' := Machine.runs_indexedMatrix directedMatrixBit G.n (directedArcData G D) (directedAdjacent G D)
    (runs_directedMatrixBit G D)
  have hMat := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hn hData) hMat'
  have h := Machine.runs_concatOutput _ _ w _ _ hr (Machine.runs_concatOutput _ _ w _ _ hS hMat)
  have hR := Machine.runs_adjacency_reachability (directedAdjacent G D) (G.growDirected D)
    (directedAdjacent_grow G D) A G.n
  simp only [reachabilityWord,maskRowWord,unaryIndexWord,List.append_assoc,List.singleton_append] at h hR
  exact Machine.runs_compose _ _ _ _ _ h hR

end BoundedWeights
