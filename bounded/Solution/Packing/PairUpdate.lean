module

public import Solution.Packing.PairState
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.MaskOperations
import Solution.Machines.UnaryLookups

/-! Apply a candidate arc to the first partial tree. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

lemma Graph.arcMask_insert (G : Graph) (D : Arcs G) (i : Fin (G.m+G.m)) :
    G.arcMask (insert (G.bidirectedArc i) D) = insert i (G.arcMask D) := by
  ext j
  simp [mem_insert,G.bidirectedArc.injective.eq_iff]

@[expose] def PairState.candidateWord {G : Graph} (q : PairState G) (i : Fin (G.m+G.m)) : Word :=
  frameWord (List.replicate i.val true) (frameWord G.directedHeader q.word)

noncomputable def Machine.pairCandidateArc : Machine :=
  let i := Machine.keepFrameContext
  let header := Machine.takeFramePayload.compose Machine.keepFrameContext
  let tables := header.compose Machine.takeFramePayload
  let arcs := tables.compose Machine.takeFramePayload
  (i.pairOutput arcs).compose Machine.batchAt

theorem Machine.runs_pairCandidateArc {G : Graph} (q : PairState G) (i : Fin (G.m+G.m)) :
    Machine.pairCandidateArc.runs (q.candidateWord i) (endpointFrame G (G.bidirectedArc i)) := by
  let I := List.replicate i.val true
  let n := List.replicate G.n true
  let m := List.replicate (G.m+G.m) true
  let args := frameWord G.directedHeader q.word
  let w := q.candidateWord i
  have hi := Machine.runs_keepFrameContext I args
  have ha := Machine.runs_takeFramePayload I args
  have hh := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext G.directedHeader q.word)
  have ht := Machine.runs_compose _ _ _ _ _ hh (Machine.runs_takeFramePayload n (frameWord m G.directedTable))
  have hArcs := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_takeFramePayload m G.directedTable)
  have hAt := Machine.runs_batchAt (List.ofFn (endpointFrame G ∘ G.bidirectedArc)) i.val (by simp)
  simp only [List.getElem_ofFn,Function.comp_def,Fin.eta] at hAt
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hArcs) hAt

noncomputable def Machine.applyFirstArc : Machine :=
  let i := Machine.keepFrameContext
  let q := Machine.takeFramePayload.compose Machine.takeFramePayload
  let D := q.compose Machine.keepFrameContext
  let rest := q.compose Machine.takeFramePayload
  let R := rest.compose Machine.keepFrameContext
  let next := rest.compose Machine.takeFramePayload
  let S := next.compose Machine.keepFrameContext
  let trees := next.compose Machine.takeFramePayload
  let T := trees.compose Machine.keepFrameContext
  let Q := trees.compose Machine.takeFramePayload
  let v := Machine.pairCandidateArc.compose Machine.takeFramePayload
  let D' := (i.pairOutput D).compose Machine.eraseMaskBit
  let R' := (v.pairOutput R).compose Machine.insertMaskBit
  let T' := (i.pairOutput T).compose Machine.insertMaskBit
  D'.pairOutput (R'.pairOutput (S.pairOutput (T'.pairOutput Q)))

theorem Machine.runs_applyFirstArc {G : Graph} (q : PairState G) (i : Fin (G.m+G.m)) :
    Machine.applyFirstArc.runs (q.candidateWord i) (q.growFirst (G.bidirectedArc i)).word := by
  let I := List.replicate i.val true
  let a := G.bidirectedArc i
  let u := List.replicate (G.arcEnds a).1.val true
  let v := (G.arcEnds a).2
  let V := List.replicate v.val true
  let T := G.arcsWord q.firstTree
  let Q := G.arcsWord q.secondTree
  let R := setWord q.firstShore
  let S := setWord q.secondShore
  let D := G.arcsWord q.remaining
  let trees := frameWord T Q
  let next := frameWord S trees
  let rest := frameWord R next
  let args := frameWord G.directedHeader q.word
  let w := q.candidateWord i
  have hi := Machine.runs_keepFrameContext I args
  have ha := Machine.runs_takeFramePayload I args
  have hq := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload G.directedHeader q.word)
  have hD := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_keepFrameContext D rest)
  have hr := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_takeFramePayload D rest)
  have hR := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext R next)
  have hn := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_takeFramePayload R next)
  have hS := Machine.runs_compose _ _ _ _ _ hn (Machine.runs_keepFrameContext S trees)
  have hTrees := Machine.runs_compose _ _ _ _ _ hn (Machine.runs_takeFramePayload S trees)
  have hT := Machine.runs_compose _ _ _ _ _ hTrees (Machine.runs_keepFrameContext T Q)
  have hQ := Machine.runs_compose _ _ _ _ _ hTrees (Machine.runs_takeFramePayload T Q)
  have hv := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairCandidateArc q i) (Machine.runs_takeFramePayload u V)
  have hErase := Machine.runs_eraseMaskBit (G.arcMask q.remaining) i
  rw [← G.arcMask_erase q.remaining i,← G.arcsWord_arcMask q.remaining,← G.arcsWord_arcMask (q.remaining.erase a)] at hErase
  have hGrowR := Machine.runs_insertMaskBit q.firstShore v
  have hGrowT := Machine.runs_insertMaskBit (G.arcMask q.firstTree) i
  rw [← G.arcMask_insert q.firstTree i,← G.arcsWord_arcMask q.firstTree,← G.arcsWord_arcMask (insert a q.firstTree)] at hGrowT
  have hDa := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hD) hErase
  have hRa := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hv hR) hGrowR
  have hTa := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hT) hGrowT
  exact Machine.runs_pairOutput _ _ w _ _ hDa (Machine.runs_pairOutput _ _ w _ _ hRa
    (Machine.runs_pairOutput _ _ w _ _ hS (Machine.runs_pairOutput _ _ w _ _ hTa hQ)))

end BoundedWeights
