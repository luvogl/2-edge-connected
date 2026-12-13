module

public import Solution.Frontier.ExpansionQueries
public import Solution.Frontier.StopQueries
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.WordTransforms
import Solution.Machines.BitFolds
import Solution.Machines.BinaryFields
import Solution.Machines.FiniteLookup
import Solution.Machines.Conditional
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Prepare every physical stop from its hierarchy mask. Its score
includes the saved state price and half of the two-sided fractional
charge used to finish the quotient. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput
open Graph

namespace ExtendJob
variable (x : ExtendJob)

@[expose] def stopInput : StopInput := ⟨x.a,x.F⟩

@[expose] def statePrice : ℚ :=
  if x.F.card = 1 then 0 else (x.a.toStopData.best x.F).elim 0 x.a.toStopData.score

@[expose] def within : Edges x.a.G := x.a.G.internal univ x.a.C
@[expose] def around : Edges x.a.G := x.a.G.cut x.within x.F

@[expose] def exteriorAtoms : Edges x.a.G := x.a.G.cut (x.a.G.cut univ x.a.C) x.F

@[expose] def exposedBit : Bool := decide ((8 : ℚ)/10 ≤ ∑ e ∈ x.exteriorAtoms,x.a.g e)

@[expose] def localPrice : ℚ :=
  x.statePrice + 200 * ∑ e ∈ x.around, x.a.d e * x.a.g e

private def singletonQuery : WordQuery word (fun x => [decide (x.F.card = 1)]) :=
  (WordQuery.id word).left.maskTicks.natValue.eqNat (WordQuery.const word (natWord 1))

private def best : WordQuery word (fun x => x.stopInput.reply) :=
  let raw := WordQuery.id word
  (raw.left.pair raw.right.left).pipe (StopInput.bestQuery.reindex stopInput)

private def hasState : WordQuery word (fun x => [(x.a.toStopData.best x.F).isSome]) :=
  best.mapOutput Machine.firstBit fun x => by
    cases h : x.a.toStopData.best x.F with
    | none => simpa only [StopInput.reply,stopInput,h,Option.elim_none,Option.isSome_none] using Machine.runs_firstBit false []
    | some i =>
      have hr : x.stopInput.reply = true :: (x.stopInput.record i).drop 1 := by
        simp only [StopInput.reply,stopInput,h,Option.elim_some,StopInput.record,List.drop_succ_cons,List.drop_zero]
      rw [hr]
      exact Machine.runs_firstBit true _

def admissible : WordQuery word (fun x => [decide (x.F ⊂ x.a.C ∧
    (x.F.card = 1 ∨ ∃ s ∈ x.a.table, x.a.G.canStop x.a.C x.a.X x.F s))]) :=
  let raw := WordQuery.id word
  let c : WordQuery word (fun x => setWord x.a.C) := raw.right.left.right.right.right.left
  let proper := (raw.left.subsetBit c).andBit ((raw.left.equalMaskBit c).notBit)
  (proper.andBit (singletonQuery.orBit hasState)).castOutput fun x => by
    have h : (x.a.toStopData.best x.F).isSome = decide (∃ s ∈ x.a.table, x.a.G.canStop x.a.C x.a.X x.F s) := by
      cases h' : x.a.toStopData.best x.F with
      | none =>
        have hn : ¬ ∃ s ∈ x.a.table, x.a.G.canStop x.a.C x.a.X x.F s := by
          intro h
          obtain ⟨i,hi⟩ := x.a.toStopData.best_of_available h
          rw [h'] at hi
          contradiction
        simp [hn]
      | some i =>
        have hi := x.a.toStopData.best_spec h' |>.1
        exact (decide_eq_true ⟨x.a.table.get i,List.get_mem _ _,hi⟩).symm
    rw [h]
    simp only [← decide_not,← Bool.decide_or,← Bool.decide_and,List.cons.injEq,and_true]
    exact decide_eq_decide.mpr (by rw [Finset.ssubset_iff_subset_ne])

private def taggedPrice : Machine := Machine.firstBit.chooseQuery
  (Machine.dropBit.compose Machine.keepFrameContext) (Machine.constantWord (ratWord 0))

private def bestPrice : WordQuery word (fun x => ratWord ((x.a.toStopData.best x.F).elim 0 x.a.toStopData.score)) :=
  best.mapOutput taggedPrice fun x => by
    cases h : x.a.toStopData.best x.F with
    | none =>
      change taggedPrice.runs (x.stopInput.reply) (ratWord 0)
      rw [show x.stopInput.reply = [false] by simp [StopInput.reply,stopInput,h]]
      exact Machine.runs_chooseQuery _ _ _ (Machine.runs_firstBit false []) (fun h => by contradiction)
        (fun _ => Machine.runs_constantWord _ _)
    | some i =>
      let suffix := frameWord (setWord (x.a.table.get i).bought) (setWord (x.a.table.get i).exits)
      have hr : x.stopInput.reply = true :: frameWord (ratWord (x.a.toStopData.score i)) suffix := by
        simp only [StopInput.reply,stopInput,h,Option.elim_some,StopInput.record,suffix]
      rw [hr]
      exact Machine.runs_chooseQuery _ _ _ (Machine.runs_firstBit true _) (fun _ => Machine.runs_compose _ _ _ _ _
        (Machine.runs_dropBit true _) (Machine.runs_keepFrameContext (ratWord (x.a.toStopData.score i)) suffix))
        (fun h => by contradiction)

def statePriceQuery : WordQuery word (fun x => ratWord x.statePrice) :=
  (singletonQuery.choose (WordQuery.const word (ratWord 0)) bestPrice).castOutput
    (fun x => by by_cases h : x.F.card = 1 <;> simp [h,statePrice])

private def atGraph : WordQuery word (fun x => graphWord x.a.G) := (WordQuery.id word).right.left.left
private def atPrices : WordQuery word (fun x => vectorWord x.a.d) := (WordQuery.id word).right.left.right.left
private def atGuide : WordQuery word (fun x => vectorWord x.a.g) := (WordQuery.id word).right.left.right.right.left
private def atCluster : WordQuery word (fun x => setWord x.a.C) := (WordQuery.id word).right.left.right.right.right.left

def exposureQuery : WordQuery word (fun x => [x.exposedBit]) :=
  let raw := WordQuery.id word
  let m := atGraph.edgeTicks (G := fun x : ExtendJob => x.a.G)
  let ext := atGraph.cutMask (G := fun x : ExtendJob => x.a.G) (B := fun _ => univ) m.univMask atCluster
  let atoms := atGraph.cutMask (G := fun x : ExtendJob => x.a.G) ext raw.left
  ((atoms.sumOn atGuide).lessRat (WordQuery.const word (ratWord (8/10)))).notBit.castOutput fun x => by
    simp only [exposedBit,exteriorAtoms,← decide_not,not_lt]
    congr 1

def localPriceQuery : WordQuery word (fun x => ratWord x.localPrice) :=
  let raw := WordQuery.id word
  let m := atGraph.edgeTicks (G := fun x : ExtendJob => x.a.G)
  let internal := atGraph.internalMask (G := fun x : ExtendJob => x.a.G) (B := fun _ => univ) m.univMask atCluster
  let around := atGraph.cutMask (G := fun x : ExtendJob => x.a.G) internal raw.left
  let caps : WordQuery word (fun x => vectorWord (fun i => if i ∈ x.around then x.a.g i else 0)) :=
    m.maskRatVector around atGuide
  let value : WordQuery word (fun x => ratWord (∑ e ∈ x.around,x.a.d e*x.a.g e)) :=
    (m.vectorDot atPrices caps).castOutput fun x => by
    have h : x.around = (univ : Edges x.a.G).filter (· ∈ x.around) := by ext e; simp
    conv_rhs => rw [h,sum_filter]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ x.around <;> simp [h]
  let prodArgs : WordQuery word (fun x => frameWord (ratWord 200) (ratWord (∑ e ∈ x.around,x.a.d e*x.a.g e))) :=
    (WordQuery.const word (ratWord 200)).pair value
  let fraction : WordQuery word (fun x => ratWord (200 * ∑ e ∈ x.around,x.a.d e*x.a.g e)) :=
    prodArgs.mapOutput Machine.multiplyRat fun x => Machine.runs_multiplyRat 200 (∑ e ∈ x.around,x.a.d e*x.a.g e)
  let sumArgs := statePriceQuery.pair fraction
  ⟨sumArgs.machine.compose Machine.addRat,fun x => by
    refine Machine.runs_compose _ _ _ _ _ (sumArgs.runs x) ?_
    unfold localPrice
    exact Machine.runs_addRat _ _⟩

end ExtendJob
end WeightedECSS.Frontier.FrontierInput
