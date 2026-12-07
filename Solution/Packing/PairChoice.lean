module

public import Solution.Packing.PairUpdate
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedChoice
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Choose a valid extension in the fixed arc order. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def readExtension : Machine :=
  let header := Machine.keepFrameContext
  let q := Machine.takeFramePayload
  let D := q.compose Machine.keepFrameContext
  let rest := q.compose Machine.takeFramePayload
  let R := rest.compose Machine.keepFrameContext
  let S := (rest.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  header.pairOutput (D.pairOutput (R.pairOutput S))

private lemma runs_readExtension {G : Graph} (q : PairState G) :
    readExtension.runs (frameWord G.directedHeader q.word) (G.pairExtensionWord q.remaining q.firstShore q.secondShore) := by
  let H := G.directedHeader
  let D := G.arcsWord q.remaining
  let R := setWord q.firstShore
  let S := setWord q.secondShore
  let trees := frameWord (G.arcsWord q.firstTree) (G.arcsWord q.secondTree)
  let rest := frameWord R (frameWord S trees)
  let w := frameWord H q.word
  have hH := Machine.runs_keepFrameContext H q.word
  have hq := Machine.runs_takeFramePayload H q.word
  have hD := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_keepFrameContext D rest)
  have hr := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_takeFramePayload D rest)
  have hR := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext R (frameWord S trees))
  have hS' := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_takeFramePayload R (frameWord S trees))
  have hS := Machine.runs_compose _ _ _ _ _ hS' (Machine.runs_keepFrameContext S trees)
  exact Machine.runs_pairOutput _ _ w _ _ hH (Machine.runs_pairOutput _ _ w _ _ hD (Machine.runs_pairOutput _ _ w _ _ hR hS))

private noncomputable def canApplyFirstArc : Machine :=
  let i := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let header := args.compose Machine.keepFrameContext
  let q := args.compose Machine.takeFramePayload
  let D := q.compose Machine.keepFrameContext
  let R := (q.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let u := Machine.pairCandidateArc.compose Machine.keepFrameContext
  let v := Machine.pairCandidateArc.compose Machine.takeFramePayload
  let present := (i.pairOutput D).compose Machine.bitAt
  let tail := (u.pairOutput R).compose Machine.bitAt
  let head := (v.pairOutput R).compose Machine.bitAt
  let after := (header.pairOutput Machine.applyFirstArc).compose (readExtension.compose Machine.checkPairExtension)
  present.andQuery (tail.andQuery (head.negateBit.andQuery after))

private lemma runs_canApplyFirstArc {G : Graph} (q : PairState G) (i : Fin (G.m+G.m)) :
    canApplyFirstArc.runs (q.candidateWord i) [decide (q.canGrowFirst (G.bidirectedArc i))] := by
  let a := G.bidirectedArc i
  let u := (G.arcEnds a).1
  let v := (G.arcEnds a).2
  let U := List.replicate u.val true
  let V := List.replicate v.val true
  let I := List.replicate i.val true
  let D := G.arcsWord q.remaining
  let R := setWord q.firstShore
  let rest := frameWord R (frameWord (setWord q.secondShore) (frameWord (G.arcsWord q.firstTree) (G.arcsWord q.secondTree)))
  let args := frameWord G.directedHeader q.word
  let w := q.candidateWord i
  have hi := Machine.runs_keepFrameContext I args
  have ha := Machine.runs_takeFramePayload I args
  have hh := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext G.directedHeader q.word)
  have hq := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload G.directedHeader q.word)
  have hD := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_keepFrameContext D rest)
  have hr := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_takeFramePayload D rest)
  have hR := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext R
    (frameWord (setWord q.secondShore) (frameWord (G.arcsWord q.firstTree) (G.arcsWord q.secondTree))))
  have hArc := Machine.runs_pairCandidateArc q i
  have hu := Machine.runs_compose _ _ _ _ _ hArc (Machine.runs_keepFrameContext U V)
  have hv := Machine.runs_compose _ _ _ _ _ hArc (Machine.runs_takeFramePayload U V)
  have hb := Machine.runs_bitAt D i.val (by simp [D,G.arcsWord_arcMask,setWord])
  have hBit : Machine.bitAt.runs (frameWord I D) [decide (a ∈ q.remaining)] := by
    simpa only [I,D,G.arcsWord_arcMask,setWord,List.getElem_ofFn,Fin.eta,Graph.mem_arcMask,a] using hb
  have hU := Machine.runs_bitAt R u.val (by simp [R,setWord])
  have hV := Machine.runs_bitAt R v.val (by simp [R,setWord])
  simp only [R,setWord,List.getElem_ofFn,Fin.eta] at hU hV
  have hActive := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hD) hBit
  have hFrom := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hu hR) hU
  have hTo := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hv hR) hV
  let next := q.growFirst a
  have hTest := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ w _ _ hh (Machine.runs_applyFirstArc q i))
    (Machine.runs_compose _ _ _ _ _ (runs_readExtension next)
      (Machine.runs_checkPairExtension G next.remaining next.firstShore next.secondShore))
  have h := Machine.runs_andQuery _ _ hActive (Machine.runs_andQuery _ _ hFrom
    (Machine.runs_andQuery _ _ (Machine.runs_negateBit _ hTo) hTest))
  have he : (decide (a ∈ q.remaining) && (decide (u ∈ q.firstShore) &&
      (!decide (v ∈ q.firstShore) && decide (CanExtendRootedPair G next.remaining next.firstShore next.secondShore)))) =
      decide (q.canGrowFirst a) := by
    simp only [← decide_not,← Bool.decide_and]
    exact decide_eq_decide.mpr Iff.rfl
  rw [he] at h
  exact h

noncomputable def Machine.growFirstTree : Machine :=
  let count := ((Machine.keepFrameContext.compose Machine.takeFramePayload).compose Machine.keepFrameContext)
  (count.pairOutput Machine.identityWord).compose (Machine.indexedFirst canApplyFirstArc Machine.applyFirstArc)

theorem Machine.runs_growFirstTree {G : Graph} (q : PairState G) (ha : ∃ a, q.canGrowFirst a) :
    ∃ a, q.canGrowFirst a ∧ Machine.growFirstTree.runs (frameWord G.directedHeader q.word) (q.growFirst a).word := by
  let n := List.replicate G.n true
  let m := List.replicate (G.m+G.m) true
  let w := frameWord G.directedHeader q.word
  let p (i : Fin (G.m+G.m)) := decide (q.canGrowFirst (G.bidirectedArc i))
  obtain ⟨a,ha⟩ := ha
  have hSome : ((List.finRange (G.m+G.m)).find? p).isSome := List.find?_isSome.mpr
    ⟨G.bidirectedArc.symm a,List.mem_finRange _,by simpa only [p,Equiv.apply_symm_apply,decide_eq_true_eq] using ha⟩
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp hSome
  have hOk : p i = true := List.find?_some hi
  have hn := Machine.runs_keepFrameContext G.directedHeader q.word
  have ht := Machine.runs_compose _ _ _ _ _ hn (Machine.runs_takeFramePayload n (frameWord m G.directedTable))
  have hm := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_keepFrameContext m G.directedTable)
  have hChoose := Machine.runs_indexedFirst canApplyFirstArc Machine.applyFirstArc (G.m+G.m) w p
    (fun i => (q.growFirst (G.bidirectedArc i)).word) i (runs_canApplyFirstArc q) (fun i _ => Machine.runs_applyFirstArc q i) hi
  exact ⟨G.bidirectedArc i,of_decide_eq_true hOk,
    Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hm (Machine.runs_identityWord w)) hChoose⟩

end BoundedWeights
