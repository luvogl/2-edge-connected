module

public import Solution.Packing.DiscountedTreeMachine
public import Solution.Rounding.GreedyMachine
public import Solution.Rounding.OraclePurchase
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.WordTransforms
import Solution.Packing.ReferenceMachine

/-! Run the connecting-tree and greedy algorithms for one pair from the packing. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.OracleInput

open Graph

private abbrev Picked := (x : PackedInput) × Edges x.1.G

private def pickedWord (x : Picked) : Word := frameWord (setWord x.2) (packedWord x.1)

private def pickedTree : WordQuery pickedWord (fun x => setWord (x.1.1.G.free ∪ x.2)) :=
  let fields := WordQuery.id pickedWord
  let free := fields.right.right.pipe (freeMask.reindex (fun x : Picked => x.1.1))
  free.unionMask fields.left

private def initReference : WordQuery pickedWord (fun x =>
    graphWord x.1.1.G ++ natWord 0 ++ x.1.1.G.pairWord x.1.2 ++ setWord x.2) :=
  let fields := WordQuery.id pickedWord
  let graphField := fields.right.right.pipe (graph.reindex (fun x : Picked => x.1.1))
  let root := WordQuery.const pickedWord (natWord 0)
  ((graphField.append root).append fields.right.left).append fields.left

private def greedyArgs : WordQuery pickedWord (fun x => frameWord (vectorWord x.1.1.guide)
    (graphWord x.1.1.G ++ setWord (x.1.1.G.free ∪ x.2) ++ natWord 0)) :=
  let fields := WordQuery.id pickedWord
  let graphField := fields.right.right.pipe (graph.reindex (fun x : Picked => x.1.1))
  let guide := fields.right.right.pipe (guideValues.reindex (fun x : Picked => x.1.1))
  guide.pair ((graphField.append pickedTree).append (WordQuery.const pickedWord (natWord 0)))

private def runPicked (K : ℚ) : Machine :=
  let reference := initReference.machine.compose Machine.initialReference
  let run := (greedyArgs.machine.pairOutput reference).compose (GreedyInput.run K)
  ((WordQuery.id pickedWord).left.machine).pairOutput run

def runPacked (K : ℚ) : Machine :=
  ((discountedTree K).pairOutput Machine.identityWord).compose (runPicked K)

@[expose] def rationalDiscount (K : ℚ) (a : OracleInput) (e : E a.G) : ℝ :=
  if (gamma K : ℝ) ≤ a.G.slack (realPoint a.guide)/a.G.z (realPoint a.guide) then a.G.c e-1
  else a.G.c e*(1-realPoint a.guide e)

theorem runs_runPacked (K : ℚ) (a : OracleInput) (hx : a.G.context K (realPoint a.guide))
    (hn : 0 < a.G.n) (D : Pair a.G) (hD : a.G.packedPair ⟨0,hn⟩ D) :
    ∃ Q U n out, a.G.minimumTree D Q (rationalDiscount K a) ∧ a.G.initial D Q ⟨0,hn⟩ U ∧
      Greedy a.G K (realPoint a.guide) (a.G.free ∪ Q) U n out ∧
      (runPacked K).runs (packedWord ⟨a,D⟩) (frameWord (setWord Q) (GreedyInput.output out)) := by
  let r : V a.G := ⟨0,hn⟩
  obtain ⟨Q,hQ,hTree⟩ := runs_discountedTree K a hx hn D hD
  obtain ⟨U,hU,hRef⟩ := Machine.runs_initialReference a.G r D Q hx.2.1 hD hQ.1
  let T := a.G.free ∪ Q
  let g : GreedyInput := ⟨a.G,a.guide,T,r,⟨hQ.1.2.2,subset_union_left⟩⟩
  obtain ⟨n,out,hRun,hGreedy⟩ := GreedyInput.runs_greedy K hx.1 g U hU.1
  refine ⟨Q,U,n,out,hQ,hU,hRun,?_⟩
  let x : Picked := ⟨⟨a,D⟩,Q⟩
  have hArgs := Machine.runs_pairOutput _ _ (pickedWord x) _ _ (greedyArgs.runs x)
    (Machine.runs_compose _ _ _ _ _ (initReference.runs x) hRef)
  have hGo := Machine.runs_compose _ _ _ _ _ hArgs hGreedy
  have hKeep := Machine.runs_pairOutput _ _ (pickedWord x) _ _ ((WordQuery.id pickedWord).left.runs x) hGo
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hTree (Machine.runs_identityWord _)) hKeep

private abbrev Candidate := (p : Picked) × Sum (Finset (Edges p.1.1.G)) (Edges p.1.1.G)

private def candidateWord (x : Candidate) : Word :=
  frameWord (frameWord (setWord x.1.2) (GreedyInput.output x.2)) (packedWord x.1.1)

private def rejectedReply : Machine :=
  let fields := Machine.keepFrameContext
  let old := Machine.takeFramePayload
  let Q := fields.compose Machine.keepFrameContext
  let U := (fields.compose Machine.takeFramePayload).compose Machine.dropBit
  let tree := (Q.pairOutput old).compose pickedTree.machine
  let tag := Machine.constantWord (natWord 4)
  let root := Machine.constantWord (natWord 0)
  (((tag.concatOutput tree).concatOutput root).concatOutput U).compose Machine.frameEntry

private lemma runs_rejectedReply (a : OracleInput) (D : Pair a.G) (Q : Edges a.G) (U : Finset (Edges a.G))
    (hn : 0 < a.G.n) :
    rejectedReply.runs (candidateWord ⟨⟨⟨a,D⟩,Q⟩,.inl U⟩)
      (batchEntryWord (Reply.word a.G (.thin (a.G.free ∪ Q) ⟨0,hn⟩ U))) := by
  let x : Candidate := ⟨⟨⟨a,D⟩,Q⟩,.inl U⟩
  let w := candidateWord x
  let fields := frameWord (setWord Q) (true :: familyWord U)
  let old := packedWord ⟨a,D⟩
  have hf := Machine.runs_keepFrameContext fields old
  have ho := Machine.runs_takeFramePayload fields old
  have hQ := Machine.runs_compose _ _ _ _ _ hf (Machine.runs_keepFrameContext (setWord Q) (true :: familyWord U))
  have hU := Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ hf (Machine.runs_takeFramePayload (setWord Q) (true :: familyWord U)))
    (Machine.runs_dropBit true (familyWord U))
  have hT := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hQ ho) (pickedTree.runs x.1)
  have hWord := Machine.runs_concatOutput _ _ w _ _
    (Machine.runs_concatOutput _ _ w _ _
      (Machine.runs_concatOutput _ _ w _ _ (Machine.runs_constantWord w (natWord 4)) hT)
      (Machine.runs_constantWord w (natWord 0))) hU
  exact Machine.runs_compose _ _ _ _ _ hWord (by
    simpa only [x,Reply.word,List.append_assoc,frameWord,batchEntryWord,List.append_nil] using
      Machine.runs_frameEntry (natWord 4 ++ (setWord (a.G.free ∪ Q) ++ (natWord 0 ++ familyWord U))))

private abbrev Purchased := (p : Picked) × Edges p.1.1.G

private def purchasedWord (x : Purchased) : Word := candidateWord ⟨x.1,.inr x.2⟩

private def acceptedPayload : WordQuery purchasedWord (fun x => purchaseWord ⟨x.1.1.1,x.1.2 ∪ x.2⟩) :=
  let fields := WordQuery.id purchasedWord
  let bought : WordQuery purchasedWord (fun x => setWord x.2) :=
    fields.left.right.mapOutput Machine.dropBit fun x => Machine.runs_dropBit false (setWord x.2)
  (fields.left.left.unionMask bought).pair fields.right.right

private def recordCandidate (K : ℚ) : Machine :=
  let flag := (Machine.keepFrameContext.compose Machine.takeFramePayload).compose Machine.firstBit
  flag.chooseQuery rejectedReply (acceptedPayload.machine.compose (purchaseRecord K))

def answerPacked (K : ℚ) : Machine :=
  ((runPacked K).pairOutput Machine.identityWord).compose (recordCandidate K)

@[expose] def packedAnswer (K : ℚ) (a : OracleInput) (hn : 0 < a.G.n) (Q : Edges a.G) :
    Sum (Finset (Edges a.G)) (Edges a.G) → Option a.G.Reply
  | .inl U => some (.thin (a.G.free ∪ Q) ⟨0,hn⟩ U)
  | .inr H => if purchaseAffordable K a (Q ∪ H) then some (.buy (Q ∪ H)) else none

theorem runs_answerPacked (K : ℚ) (a : OracleInput) (hn : 0 < a.G.n) (D : Pair a.G)
    (Q : Edges a.G) (out : Sum (Finset (Edges a.G)) (Edges a.G))
    (hRun : (runPacked K).runs (packedWord ⟨a,D⟩) (frameWord (setWord Q) (GreedyInput.output out))) :
    (answerPacked K).runs (packedWord ⟨a,D⟩)
      ((packedAnswer K a hn Q out).elim [] (fun r => batchEntryWord (r.word a.G))) := by
  have hArgs := Machine.runs_pairOutput _ _ (packedWord ⟨a,D⟩) _ _ hRun (Machine.runs_identityWord _)
  apply Machine.runs_compose _ _ _ _ _ hArgs
  cases out with
  | inl U =>
    have ht := Machine.runs_compose _ _ _ _ _
      (Machine.runs_compose _ _ _ _ _
        (Machine.runs_keepFrameContext (frameWord (setWord Q) (true :: familyWord U)) (packedWord ⟨a,D⟩))
        (Machine.runs_takeFramePayload (setWord Q) (true :: familyWord U))) (Machine.runs_firstBit true (familyWord U))
    exact Machine.runs_chooseQuery _ _ _ ht (fun _ => runs_rejectedReply a D Q U hn) (by simp)
  | inr H =>
    have ht := Machine.runs_compose _ _ _ _ _
      (Machine.runs_compose _ _ _ _ _
        (Machine.runs_keepFrameContext (frameWord (setWord Q) (false :: setWord H)) (packedWord ⟨a,D⟩))
        (Machine.runs_takeFramePayload (setWord Q) (false :: setWord H))) (Machine.runs_firstBit false (setWord H))
    have hPurchase := Machine.runs_compose _ _ _ _ _ (acceptedPayload.runs ⟨⟨⟨a,D⟩,Q⟩,H⟩)
      (runs_purchaseRecord K a (Q ∪ H))
    have he : (packedAnswer K a hn Q (.inr H)).elim [] (fun r => batchEntryWord (r.word a.G)) =
        if purchaseAffordable K a (Q ∪ H) then batchEntryWord (Reply.word a.G (.buy (Q ∪ H))) else [] := by
      by_cases h : purchaseAffordable K a (Q ∪ H) <;> simp [packedAnswer,h]
    rw [he]
    exact Machine.runs_chooseQuery _ _ _ ht (by simp) (fun _ => hPurchase)

end BoundedWeights.OracleInput
