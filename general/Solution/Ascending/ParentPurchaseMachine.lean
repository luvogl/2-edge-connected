module

public import Solution.Ascending.BandPurchase
public import Solution.Ascending.FlagEncoding
import Solution.Ascending.LargePurchase
import Solution.Ascending.SmallPurchaseMachine
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.CountedWords
import Solution.Machines.FrameOperations
import Solution.Machines.FiniteLookup
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Dispatch one representative to the appropriate local purchase, or
return the violated terminal row that prevents continuing the pass. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph Climb

@[expose] def parentJobWord (v : BandVertex) : Word :=
  frameWord (List.replicate v.2.val true) (frameWord v.1.x.word v.1.word)

inductive ParentReply (G : Graph) where
  | skipped
  | purchased (buy : LocalPurchase G)
  | violation (word : Word)

@[expose] def ParentReply.word {G : Graph} (C : Shore G) : ParentReply G → Word
  | .skipped => [true,false]
  | .purchased b => true :: true :: frameWord (setWord b.bought) (setWord C ++ setWord b.stored ++ setWord b.connectors)
  | .violation w => false :: w

@[expose] def BandVertex.validReply (v : BandVertex) : ParentReply v.1.x.G → Prop
  | .skipped => ¬ v.rep
  | .purchased b => v.rep ∧ v.1.x.climb.localRule v.1.t v.1.i v.C b ∧
      ∀ u ∈ v.C, ∀ w ∈ v.C, v.1.x.G.joined (v.1.t.entry v.1.i ∪ b.bought) u w
  | .violation w => ∃ T, v.1.x.G.hist v.1.x.d v.1.x.p T ∧ v.1.x.G.violates T v.1.x.climb.x w

private def rawBandVertex : WordQuery parentJobWord bandVertexWord :=
  let raw := WordQuery.id parentJobWord
  raw.left.pair raw.right.right

private def largeWire : WordQuery parentJobWord (fun v =>
    v.1.x.word ++ natWord v.1.i ++ setWord v.C ++ v.1.x.climb.traceWord v.1.t v.1.i) :=
  let raw := WordQuery.id parentJobWord
  let state := raw.right.right
  let C := rawBandVertex.pipe bandParentMask
  let idx := state.pipe (prefixIndex.reindex (fun v : BandVertex => v.1.state))
  let trace := state.pipe (prefixWire.reindex (fun v : BandVertex => v.1.state))
  ((raw.right.left.append idx.natValue).append C).append trace

private def emptyPurchaseMask : WordQuery parentJobWord (fun v => setWord (∅ : Edges v.1.x.G)) :=
  let bought := (WordQuery.id parentJobWord).right.right.pipe (prefixBought.reindex (fun v : BandVertex => v.1.state))
  (bought.diffMask bought).castOutput fun _ => by rw [sdiff_self]; rfl

private def siteWire : WordQuery parentJobWord (fun v => v.siteInput.word) :=
  rawBandVertex.pipe bandSiteInput

private structure PurchaseReply where
  v : BandVertex
  item : LocalPurchase v.1.x.G

private def PurchaseReply.packet (d : PurchaseReply) : Word :=
  frameWord (parentJobWord d.v) (frameWord (setWord d.item.bought)
    (frameWord (setWord d.item.stored) (setWord d.item.connectors)))

private def outputPurchase : WordQuery PurchaseReply.packet (fun d => ParentReply.word d.v.C (.purchased d.item)) :=
  let raw := WordQuery.id PurchaseReply.packet
  let C := raw.left.pipe ((rawBandVertex.pipe bandParentMask).reindex PurchaseReply.v)
  let details := (C.append raw.right.right.left).append raw.right.right.right
  (WordQuery.const PurchaseReply.packet [true,true]).append (raw.right.left.pair details)

private def emitSmall (M : Machine) : Machine :=
  let answer := siteWire.machine.compose M
  let bought := answer.compose Machine.keepFrameContext
  let stored := answer.compose Machine.takeFramePayload
  (Machine.identityWord.pairOutput (bought.pairOutput (stored.pairOutput emptyPurchaseMask.machine))).compose
    outputPurchase.machine

private theorem emitSmall_runs (M : Machine) (v : BandVertex) (Y Z : Edges v.1.x.G)
    (h : M.runs v.siteInput.word (frameWord (setWord Y) (setWord Z))) :
    (emitSmall M).runs (parentJobWord v) (ParentReply.word v.C (.purchased ⟨Y,Z,∅⟩)) := by
  let w := parentJobWord v
  have hr := Machine.runs_compose _ _ _ _ _ (siteWire.runs v) h
  have hy := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext (setWord Y) (setWord Z))
  have hz := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_takeFramePayload (setWord Y) (setWord Z))
  have hx := Machine.runs_pairOutput _ _ w _ _ (Machine.runs_identityWord w)
    (Machine.runs_pairOutput _ _ w _ _ hy (Machine.runs_pairOutput _ _ w _ _ hz (emptyPurchaseMask.runs v)))
  exact Machine.runs_compose _ _ _ _ _ hx (outputPurchase.runs ⟨v,⟨Y,Z,∅⟩⟩)

private def emitEmpty : Machine :=
  (Machine.identityWord.pairOutput (emptyPurchaseMask.machine.pairOutput
    (emptyPurchaseMask.machine.pairOutput emptyPurchaseMask.machine))).compose outputPurchase.machine

private theorem emitEmpty_runs (v : BandVertex) :
    emitEmpty.runs (parentJobWord v) (ParentReply.word v.C (.purchased (LocalPurchase.empty v.1.x.G))) := by
  let w := parentJobWord v
  have he := emptyPurchaseMask.runs v
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ (Machine.runs_identityWord w)
    (Machine.runs_pairOutput _ _ w _ _ he (Machine.runs_pairOutput _ _ w _ _ he he)))
    (outputPurchase.runs ⟨v,LocalPurchase.empty v.1.x.G⟩)

private def largeWidths : WordQuery parentJobWord (fun v => List.replicate v.1.x.G.m true) :=
  ((WordQuery.id parentJobWord).right.right.pipe (prefixGraph.reindex (fun v : BandVertex => v.1.state))).edgeTicks
    (G := fun v : BandVertex => v.1.x.G)

private def emitLarge (M : Machine) : Machine :=
  let answer := largeWire.machine.compose M
  let raw := answer.compose Machine.dropBit
  let split := (largeWidths.machine.pairOutput raw).compose Machine.frameCountedPrefix
  let bought := split.compose Machine.keepFrameContext
  let K := split.compose Machine.takeFramePayload
  let success := (Machine.identityWord.pairOutput
    (bought.pairOutput (emptyPurchaseMask.machine.pairOutput K))).compose outputPurchase.machine
  (answer.compose Machine.firstBit).chooseQuery success answer

private theorem emitLarge_failure (M : Machine) (v : BandVertex) (w : Word)
    (h : M.runs (v.1.x.word ++ natWord v.1.i ++ setWord v.C ++ v.1.x.climb.traceWord v.1.t v.1.i) (false :: w)) :
    (emitLarge M).runs (parentJobWord v) (ParentReply.word v.C (.violation w)) := by
  have hr := Machine.runs_compose _ _ _ _ _ (largeWire.runs v) h
  have ht := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_firstBit false w)
  exact Machine.runs_chooseQuery _ _ _ ht (fun h => by contradiction) (fun _ => hr)

private theorem emitLarge_success (M : Machine) (v : BandVertex) (Y K : Edges v.1.x.G)
    (h : M.runs (v.1.x.word ++ natWord v.1.i ++ setWord v.C ++ v.1.x.climb.traceWord v.1.t v.1.i)
      (true :: (setWord Y ++ setWord K))) :
    (emitLarge M).runs (parentJobWord v) (ParentReply.word v.C (.purchased ⟨Y,∅,K⟩)) := by
  let w := parentJobWord v
  have hr := Machine.runs_compose _ _ _ _ _ (largeWire.runs v) h
  have ht := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_firstBit true (setWord Y ++ setWord K))
  have he := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_dropBit true (setWord Y ++ setWord K))
  have hFrame : Machine.frameCountedPrefix.runs (frameWord (List.replicate v.1.x.G.m true) (setWord Y ++ setWord K))
      (frameWord (setWord Y) (setWord K)) := by
    simpa only [setWord,List.length_ofFn] using Machine.runs_frameCountedPrefix (setWord Y) (setWord K)
  have hSplit := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ w _ _ (largeWidths.runs v) he) hFrame
  have hy := Machine.runs_compose _ _ _ _ _ hSplit (Machine.runs_keepFrameContext (setWord Y) (setWord K))
  have hk := Machine.runs_compose _ _ _ _ _ hSplit (Machine.runs_takeFramePayload (setWord Y) (setWord K))
  have hp := Machine.runs_pairOutput _ _ w _ _ (Machine.runs_identityWord w)
    (Machine.runs_pairOutput _ _ w _ _ hy (Machine.runs_pairOutput _ _ w _ _ (emptyPurchaseMask.runs v) hk))
  exact Machine.runs_chooseQuery _ _ _ ht (fun _ => Machine.runs_compose _ _ _ _ _ hp (outputPurchase.runs ⟨v,⟨Y,∅,K⟩⟩))
    (fun h => by contradiction)

private def fewChildren : WordQuery parentJobWord (fun v => [decide ((v.1.x.climb.kids v.1.i v.C).card < 2)]) :=
  (siteWire.pipe (siteChildren.reindex BandVertex.siteInput)).compareNat (WordQuery.const parentJobWord (natWord 2))

theorem parent_purchase : ∃ M : Machine, ∀ v : BandVertex, ∃ r : ParentReply v.1.x.G,
    M.runs (parentJobWord v) (r.word v.C) ∧ v.validReply r := by
  obtain ⟨L,hL⟩ := large_purchase
  obtain ⟨S,hS⟩ := small_site_purchase
  let skip := Machine.constantWord [true,false]
  let rep := rawBandVertex.pipe bandParentRepresentative
  let big := rawBandVertex.pipe bandLargeBit
  let small := fewChildren.machine.chooseQuery emitEmpty (emitSmall S)
  let run := big.machine.chooseQuery (emitLarge L) small
  refine ⟨rep.machine.chooseQuery run skip,fun v => ?_⟩
  have hRep := rep.runs v
  have hBig := big.runs v
  by_cases hv : v.rep
  · rw [decide_eq_true hv] at hRep
    by_cases h : v.1.x.climb.large v.1.i v.C
    · rw [decide_eq_true h] at hBig
      rcases hL v.1.x.G v.1.x.g v.1.x.d v.1.x.p v.1.t v.1.i v.C v.1.ready h with
        ⟨T,w,hT,hFail,hRun⟩ | ⟨Y,K,hRun,hRule,hCost⟩
      · have ht := emitLarge_failure L v w hRun
        refine ⟨.violation w,Machine.runs_chooseQuery _ _ _ hRep (fun _ => ?_) (fun he => by contradiction),?_⟩
        · exact Machine.runs_chooseQuery _ _ _ hBig (fun _ => ht) (fun he => by contradiction)
        · exact ⟨T,⟨v.1.x.climb.x,v.1.t,v.1.i,v.C,v.1.ready,h,hT⟩,hFail⟩
      · have ht := emitLarge_success L v Y K hRun
        refine ⟨.purchased ⟨Y,∅,K⟩,Machine.runs_chooseQuery _ _ _ hRep (fun _ => ?_) (fun he => by contradiction),
          hv,?_,hRule.2.1⟩
        · exact Machine.runs_chooseQuery _ _ _ hBig (fun _ => ht) (fun he => by contradiction)
        · unfold localRule
          rw [ite_eq_left h]
          refine ⟨rfl,hRule,?_⟩
          by_cases hs : v.C ∈ v.1.t.saving v.1.i <;>
            simpa only [largeBudget,AscendingInput.climb,hs,ite_true,ite_false] using hCost
    · rw [decide_eq_false h] at hBig
      have hFew := fewChildren.runs v
      by_cases hN : (v.1.x.climb.kids v.1.i v.C).card < 2
      · rw [decide_eq_true hN] at hFew
        have hR : v.1.x.climb.localRule v.1.t v.1.i v.C (LocalPurchase.empty v.1.x.G) := by
          unfold localRule
          rw [ite_eq_right h,ite_eq_left hN]
          exact ⟨rfl,rfl,rfl⟩
        refine ⟨.purchased (LocalPurchase.empty _),Machine.runs_chooseQuery _ _ _ hRep (fun _ => ?_) (fun he => by contradiction),
          hv,hR,?_⟩
        · exact Machine.runs_chooseQuery _ _ _ hBig (fun he => by contradiction) (fun _ =>
            Machine.runs_chooseQuery _ _ _ hFew (fun _ => emitEmpty_runs v) (fun he => by contradiction))
        · change ∀ u ∈ v.C, ∀ w ∈ v.C, v.1.x.G.joined (v.1.t.entry v.1.i ∪ ∅) u w
          rw [union_empty]
          exact v.1.x.climb.unary_conn v.1.x.valid v.1.ready.2.2.2.2.2.1 (v.1.x.climb.partAt_mem _ _) hN
      · rw [decide_eq_false hN] at hFew
        have hK : v.siteInput.site.kids.card ≤ largeL :=
          le_of_not_gt (fun h' => h ⟨v.1.x.climb.partAt_mem _ _,h'⟩)
        obtain ⟨Y,Z,hRun,hBuy,hConn⟩ := hS v.siteInput hK
        have hR : v.1.x.climb.localRule v.1.t v.1.i v.C ⟨Y,Z,∅⟩ := by
          unfold localRule
          rw [ite_eq_right h,ite_eq_right hN]
          exact ⟨rfl,hBuy⟩
        refine ⟨.purchased ⟨Y,Z,∅⟩,Machine.runs_chooseQuery _ _ _ hRep (fun _ => ?_) (fun he => by contradiction),
          hv,hR,hConn⟩
        exact Machine.runs_chooseQuery _ _ _ hBig (fun he => by contradiction) (fun _ =>
          Machine.runs_chooseQuery _ _ _ hFew (fun he => by contradiction) (fun _ => emitSmall_runs S v Y Z hRun))
  · rw [decide_eq_false hv] at hRep
    exact ⟨.skipped,Machine.runs_chooseQuery _ _ _ hRep (fun he => by contradiction)
      (fun _ => Machine.runs_constantWord _ _),hv⟩

end WeightedECSS
