module

public import Solution.Frontier.QuotientPreparation
import all Solution.Frontier.StopStates
import Solution.Machines.FamilyEncoding
import Solution.Machines.MaskSlices
import Solution.Machines.BinaryFields
import Solution.Machines.CountedWords
import Solution.Machines.Composition
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.Conditional
import Mathlib.Tactic

/-! Restore the cheapest stored states and their internal exits, then
project the selected quotient labels back to the original graph. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.ChosenFrontier
open Graph

variable (f : ChosenFrontier)

@[expose] def storedMask (F : Shore f.aG) : Edges f.aG :=
  f.a.toStopData.bought F ∪ f.a.G.internal (f.a.toStopData.exits F) f.a.C

private abbrev StateJob := (f : ChosenFrontier) × f.quotient.Id

@[reducible] private def stateJob (r : StateJob) : Word :=
  frameWord (List.replicate r.2.val true) (frameWord r.1.assembleWord r.1.quotientInput.routeData)

private def stateScope : WordQuery stateJob (fun r => setWord (r.1.quotient.member r.2)) :=
  let raw := WordQuery.id stateJob
  raw.left.batchLookup (i := fun r : StateJob => r.2)
    (record := fun r i => setWord (r.1.quotient.member i)) raw.right.right.right

private abbrev StoredState := {r : StateJob // (r.1.quotient.member r.2).card ≠ 1}

private def chosenState (r : StoredState) : Fin r.val.1.a.table.length :=
  Classical.choose (r.val.1.a.toStopData.best_of_available
    ((r.val.1.front.2.2 _ (r.val.1.quotient.member_mem r.val.2)).2.2.resolve_left r.property))

private lemma chosen_spec (r : StoredState) :
    r.val.1.a.toStopData.best (r.val.1.quotient.member r.val.2) = some (chosenState r) :=
  Classical.choose_spec (r.val.1.a.toStopData.best_of_available
    ((r.val.1.front.2.2 _ (r.val.1.quotient.member_mem r.val.2)).2.2.resolve_left r.property))

private def storedStateQuery : WordQuery (stateJob ∘ (Subtype.val : StoredState → StateJob))
    (fun r => setWord (r.val.1.storedMask (r.val.1.quotient.member r.val.2))) :=
  let word := stateJob ∘ (Subtype.val : StoredState → StateJob)
  let raw := WordQuery.id word
  let x := fun r : StoredState => (⟨r.val.1.a,r.val.1.quotient.member r.val.2⟩ : StopInput)
  let args : WordQuery word (StopInput.word ∘ x) :=
    (stateScope.reindex (fun r : StoredState => r.val)).pair raw.right.left.left
  let reply := args.pipe (StopInput.bestQuery.reindex x)
  let state : WordQuery word (fun r => frameWord (ratWord (r.val.1.a.toStopData.score (chosenState r)))
      (frameWord (setWord (r.val.1.a.table.get (chosenState r)).bought)
        (setWord (r.val.1.a.table.get (chosenState r)).exits))) :=
    reply.mapOutput Machine.dropBit fun r => by
      change Machine.dropBit.runs (StopInput.reply (x r)) _
      rw [StopInput.reply,show (x r).a.toStopData.best (x r).F = some (chosenState r) from chosen_spec r]
      exact Machine.runs_dropBit true _
  let graph : WordQuery word (fun r => graphWord r.val.1.a.G) := raw.right.left.left.left
  let c : WordQuery word (fun r => setWord r.val.1.a.C) := raw.right.left.left.right.right.right.left
  (state.right.left.unionMask (graph.internalMask state.right.right c)).castOutput fun r => by
    rw [storedMask,StopData.bought,StopData.exits,StopData.state,ite_eq_right r.property,chosen_spec r]
    rfl

private def storedRow : WordQuery stateJob (fun r => setWord (r.1.storedMask (r.1.quotient.member r.2))) := by
  let raw := WordQuery.id stateJob
  let single := stateScope.maskTicks.natValue.eqNat (WordQuery.const stateJob (natWord 1))
  let X : WordQuery stateJob (fun r => setWord r.1.a.X) := raw.right.left.left.right.right.right.right.left
  let empty := X.diffMask X
  refine ⟨single.machine.chooseQuery empty.machine storedStateQuery.machine,fun r => ?_⟩
  apply Machine.runs_chooseQuery _ _ _ (single.runs r)
  · intro hm
    have h : (r.1.quotient.member r.2).card = 1 := of_decide_eq_true hm
    have hZ : r.1.storedMask (r.1.quotient.member r.2) = ∅ := by
      simp [storedMask,StopData.bought,StopData.exits,StopData.state,h,Graph.internal]
    rw [hZ]
    simpa only [sdiff_self,bot_eq_empty] using empty.runs r
  · intro hm
    exact storedStateQuery.runs ⟨r,of_decide_eq_false hm⟩

private def storedUnion : WordQuery assembleWord (fun f => setWord (f.members.biUnion f.storedMask)) :=
  let raw := WordQuery.id assembleWord
  let r := routeDataQuery
  let args : WordQuery assembleWord (fun f => frameWord (List.replicate f.members.card true)
      (frameWord f.assembleWord f.quotientInput.routeData)) := r.left.pair (raw.pair r)
  let batch : WordQuery assembleWord (fun f => wordBatch (List.ofFn fun i : f.quotient.Id =>
      setWord (f.storedMask (f.quotient.member i)))) :=
    args.mapOutput (Machine.indexedBatch storedRow.frame.machine) (fun f => by
      have h := Machine.runs_indexedBatch storedRow.frame.machine f.members.card
        (frameWord f.assembleWord f.quotientInput.routeData)
        (fun i => batchEntryWord (setWord (f.storedMask (f.quotient.member i))))
        (fun i => storedRow.frame.runs ⟨f,i⟩)
      simpa only [wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def] using h)
  let m := raw.left.left.edgeTicks (G := fun f : ChosenFrontier => f.a.G)
  (m.pair batch).mapOutput Machine.unionMasks fun f => by
    let W := List.ofFn (fun i : f.quotient.Id => f.storedMask (f.quotient.member i))
    have hLen : wordBatch (W.map setWord) = wordBatch (List.ofFn fun i : f.quotient.Id => setWord (f.storedMask (f.quotient.member i))) := by
      simp only [W,List.map_ofFn,Function.comp_def]
    have hEq : W.toFinset.biUnion id = f.members.biUnion f.storedMask := by
      ext e
      simp only [mem_biUnion,List.mem_toFinset,List.mem_ofFn,id_eq,W]
      refine ⟨?_,?_⟩
      · rintro ⟨B,⟨i,rfl⟩,hE⟩
        exact ⟨f.quotient.member i,f.quotient.member_mem i,hE⟩
      · rintro ⟨F,hF,hE⟩
        obtain ⟨i,hi⟩ := f.quotient.member_exists F hF
        exact ⟨f.storedMask F,⟨i,congrArg f.storedMask hi⟩,hE⟩
    have h := Machine.runs_unionMasks W
    rwa [hLen,hEq] at h

structure SelectedPurchase where
  frontier : ChosenFrontier
  mask : Finset frontier.quotient.Label
  run : MachineSelective.runs frontier.request (setWord mask)

namespace SelectedPurchase

variable (x : SelectedPurchase)

@[reducible, expose] def word : Word := x.frontier.assembleWord

@[reducible, expose] def purchaseView : Word := frameWord (setWord x.mask) x.word

private def selectQuery : WordQuery word purchaseView :=
  let req := requestQuery.reindex SelectedPurchase.frontier
  (req.mapOutput MachineSelective (fun x => x.run)).pair (WordQuery.id word)

private def selectedPrefix : WordQuery purchaseView
    (fun x => setWord (univ.filter fun e : E x.frontier.aG => x.frontier.quotient.physical e ∈ x.mask)) :=
  let raw := WordQuery.id purchaseView
  let m := raw.right.left.left.edgeTicks (G := fun x : SelectedPurchase => x.frontier.aG)
  (m.pair raw.left).mapOutput Machine.takeCountedPrefix fun x => by
    let Q := x.frontier.quotient
    let S := (univ : Edges x.frontier.aG).filter fun e => Q.physical e ∈ x.mask
    have he : setWord x.mask = setWord S ++ [decide (Q.virtual ∈ x.mask)] := by
      change setWord x.mask = _
      rw [setWord,ofFn_lastCases]
      congr 1
      unfold setWord
      congr 1
      funext e
      apply decide_eq_decide.mpr
      change e.castSucc ∈ x.mask ↔ e ∈ S
      rw [mem_filter]
      exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩
    have h := Machine.runs_takeCountedPrefix (setWord S) [decide (Q.virtual ∈ x.mask)]
    rw [← he] at h
    simpa only [setWord,List.length_ofFn] using h

private def projectQuery : WordQuery purchaseView (fun x => setWord (x.frontier.quotient.bought x.mask)) :=
  let raw := WordQuery.id purchaseView
  let q := raw.right.pipe (quotientInputQuery.reindex SelectedPurchase.frontier)
  let inter := q.pipe (QuotientInput.interQuery.reindex (fun x : SelectedPurchase => x.frontier.quotientInput))
  (inter.interMask selectedPrefix).castOutput fun x => by
    congr 1
    ext e
    simp [QuotientData.bought]

def purchaseQuery : WordQuery word (fun x => setWord (x.frontier.physicalPurchase x.mask)) :=
  let raw := WordQuery.id purchaseView
  let states := raw.right.pipe (storedUnion.reindex SelectedPurchase.frontier)
  selectQuery.pipe ((projectQuery.unionMask states).castOutput fun _ => rfl)

end SelectedPurchase
end WeightedECSS.Frontier.ChosenFrontier
