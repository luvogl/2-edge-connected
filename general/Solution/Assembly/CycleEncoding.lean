module

public import Solution.Assembly.SmallCycle
public import Solution.Assembly.ChildRows
public import Solution.Assembly.StateBatch
import Solution.Frontier.StopQueries
import Solution.Machines.RecordProducts
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Conditional
import Solution.Machines.Composition
import Solution.Ascending.EligibilityEncoding
import Mathlib.Tactic

/-! Match stored exit masks to a bounded joining set and combine
the selected purchases of the immediate children. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly.CycleTrial
open Graph Frontier

variable (x : CycleTrial)

@[reducible, expose] def input : Word := frameWord (setWord x.B) x.a.parsed

private abbrev FilterJob := (x : CycleTrial) × State x.G

@[reducible] private def filterJob (r : FilterJob) : Word :=
  frameWord (stateEntry r.2) r.1.input

private def filteredRow : WordQuery filterJob (fun r =>
    if r.2.exits = r.1.needs r.2.cluster then batchEntryWord (stateEntry r.2) else []) :=
  let raw := WordQuery.id filterJob
  let G := raw.right.right.left
  let X : WordQuery filterJob (fun r => setWord r.1.a.X) := raw.right.right.right.right.right.right.left
  let B : WordQuery filterJob (fun r => setWord r.1.B) := raw.right.left
  let cut := G.cutMask (B.unionMask X) raw.left.left
  let test := raw.left.right.left.equalMaskBit cut
  (test.choose raw.left.frame (WordQuery.const filterJob [])).castOutput fun r => by
    change (if decide (r.2.exits = r.1.needs r.2.cluster) then batchEntryWord (stateEntry r.2) else []) = _
    simp only [decide_eq_true_eq]

private def filteredRows : WordQuery input (fun x => stateBatch x.table) :=
  let raw := WordQuery.id input
  let rows := raw.right.pipe (tableQuery.reindex CycleTrial.a)
  (raw.pair rows).mapOutput (Machine.mapSharedRecords filteredRow.machine) fun x => by
    have h := Machine.runs_mapSharedRecords filteredRow.machine x.input x.a.table stateEntry
      (fun t => if t.exits = x.needs t.cluster then batchEntryWord (stateEntry t) else [])
      (fun t _ => filteredRow.runs ⟨x,t⟩)
    have hEq : x.a.table.flatMap (fun t => if t.exits = x.needs t.cluster then batchEntryWord (stateEntry t) else []) =
        stateBatch x.table := by
      unfold table stateBatch wordBatch
      generalize x.a.table = l
      induction l with
      | nil => rfl
      | cons t l ih =>
        by_cases ht : t.exits = x.needs t.cluster <;> simp [ht,ih]
    rwa [hEq] at h

private def filteredParsed : WordQuery input (FrontierInput.parsed ∘ refilter) :=
  let raw := (WordQuery.id input).right
  let tab := WordQuery.serializeStates (G := fun x : CycleTrial => x.G) filteredRows
  raw.left.pair (raw.right.left.pair (raw.right.right.left.pair
    (raw.right.right.right.left.pair (raw.right.right.right.right.left.pair tab))))

@[reducible, expose] def stateContext : Word :=
  frameWord (setWord x.B) (frameWord x.refilter.parsed (wordBatch (familyMasks x.members)))

private def stateContextQuery : WordQuery input stateContext :=
  let raw := WordQuery.id input
  let children := raw.right.pipe (ChildRows.batchQuery.reindex CycleTrial.a)
  raw.left.pair (filteredParsed.pair children)

private abbrev ChildJob := (x : CycleTrial) × Shore x.G

@[reducible] private def childJob (r : ChildJob) : Word := frameWord (setWord r.2)
  (frameWord (setWord r.1.B) r.1.refilter.parsed)

private def bestStored : WordQuery childJob (fun r => (⟨r.1.refilter,r.2⟩ : StopInput).reply) :=
  let raw := WordQuery.id childJob
  (raw.left.pair raw.right.right).pipe (StopInput.bestQuery.reindex (fun r : ChildJob => ⟨r.1.refilter,r.2⟩))

private lemma best_tag (r : ChildJob) (h : r.1.refilter.toStopData.best r.2 = none) :
    (⟨r.1.refilter,r.2⟩ : StopInput).reply = [false] := by
  unfold StopInput.reply
  rw [h]
  rfl

private def boughtRow : WordQuery childJob (fun r => setWord (r.1.refilter.toStopData.bought r.2)) := by
  let raw := WordQuery.id childJob
  let single := raw.left.maskTicks.natValue.eqNat (WordQuery.const childJob (natWord 1))
  let empty := raw.right.left.diffMask raw.right.left
  let yes := bestStored.machine.compose Machine.dropBit
  let bought := yes.compose (Machine.takeFramePayload.compose Machine.keepFrameContext)
  let has := bestStored.machine.compose Machine.firstBit
  let pick := has.chooseQuery bought empty.machine
  have hEmpty (r : ChildJob) : empty.machine.runs (childJob r) (setWord (∅ : Edges r.1.G)) := by
    simpa only [sdiff_self,bot_eq_empty] using empty.runs r
  refine ⟨single.machine.chooseQuery empty.machine pick,fun r => ?_⟩
  apply Machine.runs_chooseQuery _ _ _ (single.runs r)
  · intro hm
    have h : r.2.card = 1 := of_decide_eq_true hm
    rw [StopData.bought,StopData.state,ite_eq_left h]
    exact hEmpty r
  · intro hm
    have h : r.2.card ≠ 1 := of_decide_eq_false hm
    cases he : r.1.refilter.toStopData.best r.2 with
    | none =>
      have hR := bestStored.runs r
      rw [best_tag r he] at hR
      have hb := Machine.runs_compose _ _ _ _ _ hR (Machine.runs_firstBit false [])
      apply Machine.runs_chooseQuery _ _ _ hb
      · intro hc
        contradiction
      · intro _
        rw [StopData.bought,StopData.state,ite_eq_right h,he]
        exact hEmpty r
    | some i =>
      let t := r.1.table.get i
      let record := frameWord (ratWord (r.1.refilter.toStopData.score i))
        (frameWord (setWord t.bought) (setWord t.exits))
      have hR := bestStored.runs r
      have hRec : (⟨r.1.refilter,r.2⟩ : StopInput).reply = true :: record := by
        unfold StopInput.reply
        rw [he]
        rfl
      rw [hRec] at hR
      have hb := Machine.runs_compose _ _ _ _ _ hR (Machine.runs_firstBit true record)
      apply Machine.runs_chooseQuery _ _ _ hb
      · intro _
        have h₁ := Machine.runs_compose _ _ _ _ _ hR (Machine.runs_dropBit true record)
        have h₂ := Machine.runs_takeFramePayload (ratWord (r.1.refilter.toStopData.score i))
          (frameWord (setWord t.bought) (setWord t.exits))
        have h₃ := Machine.runs_keepFrameContext (setWord t.bought) (setWord t.exits)
        have hRun := Machine.runs_compose _ _ _ _ _ h₁ (Machine.runs_compose _ _ _ _ _ h₂ h₃)
        rw [StopData.bought,StopData.state,ite_eq_right h,he]
        exact hRun
      · intro hf
        contradiction

private def childModel (x : CycleTrial) (F : Shore x.G) : Edges x.G := x.refilter.toStopData.bought F

private def childPurchases : WordQuery stateContext (fun x => setWord (x.members.biUnion (childModel x))) :=
  let raw := WordQuery.id stateContext
  let shared := raw.left.pair raw.right.left
  let args := shared.pair raw.right.right
  let m := raw.right.left.left.edgeTicks (G := fun x : CycleTrial => x.G)
  let entries : WordQuery stateContext (fun x => wordBatch
      ((List.ofFn fun i : Fin x.members.card => childModel x (familyMember x.members i)).map setWord)) :=
    args.mapOutput (Machine.mapSharedRecords boughtRow.frame.machine) fun x => by
      let Fs := List.ofFn (familyMember x.members)
      have h := Machine.runs_mapSharedRecords boughtRow.frame.machine (frameWord (setWord x.B) x.refilter.parsed)
        Fs setWord (fun F => batchEntryWord (setWord (childModel x F))) (fun F _ => boughtRow.frame.runs ⟨x,F⟩)
      simpa only [Fs,List.map_ofFn,Function.comp_def,familyRows_word,wordBatch,List.flatMap_def] using h
  (m.pair entries).mapOutput Machine.unionMasks fun x => by
    let W := (List.ofFn fun i : Fin x.members.card => childModel x (familyMember x.members i))
    have hEq : W.toFinset.biUnion id = x.members.biUnion (childModel x) := by
      ext e
      simp only [mem_biUnion,List.mem_toFinset,List.mem_ofFn,id_eq,W]
      refine ⟨?_,?_⟩
      · rintro ⟨B,⟨i,rfl⟩,hE⟩
        exact ⟨familyMember x.members i,familyMember_mem _ _,hE⟩
      · rintro ⟨F,hF,hE⟩
        obtain ⟨i,hi⟩ := familyMember_exists x.members hF
        exact ⟨childModel x F,⟨i,congrArg (childModel x) hi⟩,hE⟩
    have h := Machine.runs_unionMasks W
    rwa [hEq] at h

def purchaseQuery : WordQuery input (fun x => setWord x.purchase) :=
  let raw := WordQuery.id stateContext
  stateContextQuery.pipe (raw.left.unionMask childPurchases)

end WeightedECSS.Assembly.CycleTrial
