module

public import Solution.Rounding.GreedyFamily
public import Solution.ThinSets.ThinRatioMachine
import Solution.Graph.ExteriorEncoding
import Solution.Graph.FreeEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphValues
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Solution.Rounding.RelativeGreedy
import Solution.ThinSets.Ratio

/-! Compute one relative greedy round, including its exact rational row test. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

structure GreedyRound where
  input : ThinInput
  guide : Guide input.G

namespace GreedyRound

@[expose] def word (a : GreedyRound) : Word := frameWord (vectorWord a.guide) a.input.word

private def width : WordQuery word (fun a => List.replicate a.input.G.m true) :=
  (WordQuery.id word).right.pipe (ThinInput.edgeSize.reindex GreedyRound.input)

private def table : WordQuery word (fun a => ThinInput.providerData a.input) :=
  (WordQuery.id word).right.pipe (ThinInput.inputProviderData.reindex GreedyRound.input)

private def refs : WordQuery word (fun a => wordBatch (familyMasks a.input.U)) :=
  let records := (WordQuery.id word).right.pipe (ThinInput.inputReference.reindex GreedyRound.input)
  (width.pair records).mapOutput Machine.frameFamily fun a => by
    have hm : 0 < a.input.G.m := (card_pos.mpr a.input.reference.1).trans_le
      (a.input.G.reference_card_le_edges a.input.reference)
    exact Machine.runs_frameFamily _ hm _

private def charges (a : GreedyRound) (e : E a.input.G) : ℚ := a.input.G.c e * a.guide e

private def chargeData (a : GreedyRound) : Word :=
  frameWord (vectorWord a.input.G.c) (vectorWord a.guide)

private def chargeIndex (x : (a : GreedyRound) × E a.input.G) : Word :=
  frameWord (List.replicate x.2.val true) (chargeData x.1)

private def chargeAt : WordQuery chargeIndex (fun x => ratWord (charges x.1 x.2)) :=
  let fields := WordQuery.id chargeIndex
  let c := fields.left.ratAt fields.right.left
  let g := fields.left.ratAt fields.right.right
  c.mulRat g

private def chargeVector : WordQuery word (fun a => vectorWord (charges a)) :=
  let prices := (WordQuery.id word).right.mapOutput Machine.graphPriceVector fun a =>
    a.input.word_eq ▸ Machine.runs_graphPriceVector a.input.G a.input.afterGraph
  let dataQuery : WordQuery word chargeData := prices.pair (WordQuery.id word).left
  (WordQuery.indexed (n := fun a : GreedyRound => a.input.G.m) (dataWord := chargeData)
    (entry := fun a e => ratWord (charges a e)) (width.pair dataQuery) chargeAt).castOutput fun _ => by
    simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

private def available : WordQuery word (fun a => setWord (a.input.G.links \ a.input.T)) :=
  let input := (WordQuery.id word).right
  let tree := input.pipe (ThinInput.inputTree.reindex GreedyRound.input)
  let free := input.mapOutput Machine.graphFreeMask fun a => a.input.word_eq ▸ Machine.runs_graphFreeMask a.input.G a.input.afterGraph
  let univMask : WordQuery word (fun a => setWord (univ : Edges a.input.G)) := width.castOutput fun _ =>
    by simp only [setWord,mem_univ,decide_true,List.ofFn_const]
  (univMask.subtractMask free).subtractMask tree

private def rowSpend (a : GreedyRound) : ℚ :=
  ∑ e ∈ a.input.G.links \ a.input.T, charges a e

private lemma rowSpend_eq (a : GreedyRound) :
    (rowSpend a : ℝ) = a.input.G.spend (realPoint a.guide) (a.input.G.links \ a.input.T) := by
  simp only [rowSpend,charges,Rat.cast_sum,Rat.cast_mul,Graph.spend,realPoint]

private def spend : WordQuery word (fun a => ratWord (rowSpend a)) := available.sumOn chargeVector

private def referencePrice : WordQuery word (fun a => ratWord (a.input.G.familyPrice a.input.T a.input.U)) :=
  (table.pair refs).mapOutput ThinInput.priceFamily fun a => ThinInput.runs_priceOrderedFamily a.input a.input.U

private abbrev Quote := (a : GreedyRound) × Finset (Edges a.input.G)

private def quoteWord (K : ℚ) (x : Quote) : Word :=
  frameWord (ratWord (x.1.input.G.h x.1.input.T (thinness K) x.1.input.U) ++ familyWord x.2) (word x.1)

private def rowViolated (K : ℚ) : WordQuery (quoteWord K) (fun x =>
    [decide (rowSpend x.1 < (1-eta K)*x.1.input.G.familyPrice x.1.input.T x.1.input.U *
      x.1.input.G.h x.1.input.T (thinness K) x.1.input.U)]) :=
  let fields := WordQuery.id (quoteWord K)
  let h := fields.left.mapOutput Machine.readRatWord fun x =>
    Machine.runs_readRatWord (x.1.input.G.h x.1.input.T (thinness K) x.1.input.U) (familyWord x.2)
  let weight := WordQuery.const (quoteWord K) (ratWord (1-eta K))
  let rhs := (weight.mulRat (fields.right.pipe (referencePrice.reindex Sigma.fst))).mulRat h
  (fields.right.pipe (spend.reindex Sigma.fst)).lessRat rhs

private lemma rowViolated_iff (K : ℚ) (a : GreedyRound) :
    rowSpend a < (1-eta K)*a.input.G.familyPrice a.input.T a.input.U * a.input.G.h a.input.T (thinness K) a.input.U ↔
      ¬ a.input.G.thinRow K (realPoint a.guide) a.input.T a.input.U := by
  rw [Graph.thinRow,← rowSpend_eq,not_le]
  exact Rat.cast_lt.symm

private def chosenMasks (K : ℚ) : WordQuery (quoteWord K) (fun x => wordBatch (familyMasks x.2)) :=
  let fields := WordQuery.id (quoteWord K)
  let raw := fields.left.mapOutput Machine.dropRatWord fun x =>
    Machine.runs_dropRatWord (x.1.input.G.h x.1.input.T (thinness K) x.1.input.U) (familyWord x.2)
  let size := fields.right.pipe (width.reindex Sigma.fst)
  (size.pair raw).mapOutput Machine.frameFamily fun x => by
    have hm : 0 < x.1.input.G.m := (card_pos.mpr x.1.input.reference.1).trans_le
      (x.1.input.G.reference_card_le_edges x.1.input.reference)
    exact Machine.runs_frameFamily _ hm _

private def chosenUnion (K : ℚ) : WordQuery (quoteWord K) (fun x => setWord (x.2.biUnion id)) :=
  let size := (WordQuery.id (quoteWord K)).right.pipe (width.reindex Sigma.fst)
  (size.pair (chosenMasks K)).mapOutput Machine.unionMasks fun x => by
    simpa only [orderedFamily_masks,orderedFamily_toFinset,Function.comp_apply] using Machine.runs_unionMasks (orderedFamily x.2)

private def remaining (K : ℚ) : WordQuery (quoteWord K)
    (fun x => wordBatch (familyMasks (x.1.input.U \ x.1.input.G.drop x.1.input.U x.2))) :=
  let current := (WordQuery.id (quoteWord K)).right.pipe (refs.reindex Sigma.fst)
  ((chosenUnion K).pair current).mapOutput Machine.keepUncoveredFamily fun x =>
    Machine.runs_keepUncoveredFamily x.1.input.U x.2

private def buyArgs (K : ℚ) : WordQuery (quoteWord K)
    (fun x => frameWord (ThinInput.providerData x.1.input) (wordBatch (familyMasks x.2))) :=
  ((WordQuery.id (quoteWord K)).right.pipe (table.reindex Sigma.fst)).pair (chosenMasks K)

private def chooseStep (K : ℚ) : Machine :=
  let tag := Machine.constantWord [false]
  let purchase := (buyArgs K).machine.compose ThinInput.buyFamily
  (rowViolated K).machine.chooseQuery (Machine.constantWord [true])
    (tag.concatOutput (purchase.pairOutput (remaining K).machine))

/-- A round accepts the quoted row and buys its cover, or records a violation. -/
def runStep (K : ℚ) : Machine :=
  let input := Machine.takeFramePayload
  let ratio := ThinInput.ratioMachine (ThinInput.coverOptimizer (thinness K))
  ((input.compose ratio).pairOutput Machine.identityWord).compose (chooseStep K)

theorem runs_step (K : ℚ) (hK : 1 ≤ K) (a : GreedyRound) :
    let T := a.input.T
    let U := a.input.U
    let G := a.input.G
    let x := realPoint a.guide
    (¬ G.thinRow K x T U ∧ (runStep K).runs a.word [true]) ∨
      ∃ C buy, G.thinRow K x T U ∧ G.eligible T (thinness K) U C ∧ G.ratio T U C = G.h T (thinness K) U ∧
        (∀ P ∈ C, buy P ∈ G.providers T P ∧ G.c (buy P) = G.shadowPrice T P) ∧
        (runStep K).runs a.word (false :: frameWord (setWord (C.image buy)) (wordBatch (familyMasks (U \ G.drop U C)))) := by
  obtain ⟨C,hC,hEq,_,_,hRatio⟩ := ThinInput.runs_ratioMachine _ (ThinInput.coverOptimizer_correct _) (thinness_pos hK) a.input
  let q : Quote := ⟨a,C⟩
  have hArgs := Machine.runs_pairOutput _ _ a.word _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (vectorWord a.guide) a.input.word) hRatio)
    (Machine.runs_identityWord a.word)
  have hTest := (rowViolated K).runs q
  by_cases hViol : ¬ a.input.G.thinRow K (realPoint a.guide) a.input.T a.input.U
  · have hTrue := decide_eq_true ((rowViolated_iff K a).mpr hViol)
    simp only [q,hTrue] at hTest
    exact Or.inl ⟨hViol,Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_chooseQuery _ _ _ hTest
      (fun _ => Machine.runs_constantWord _ _) (by simp))⟩
  · have hFalse := decide_eq_false (fun h => hViol ((rowViolated_iff K a).mp h))
    simp only [q,hFalse] at hTest
    have hEdge : Nonempty (E a.input.G) := by
      obtain ⟨P,hP⟩ := a.input.reference.1
      obtain ⟨e,_⟩ := (a.input.reference.2.1 P hP).1.1
      exact ⟨e⟩
    obtain ⟨buy,hbuy,hBuyRun⟩ := ThinInput.runs_buyOrderedFamily a.input C hC.1.1 hEdge
    have hBought := Machine.runs_compose _ _ _ _ _ ((buyArgs K).runs q) hBuyRun
    have hResult := Machine.runs_pairOutput _ _ (quoteWord K q) _ _ hBought ((remaining K).runs q)
    have hNext := Machine.runs_concatOutput _ _ (quoteWord K q) _ _ (Machine.runs_constantWord _ [false]) hResult
    exact Or.inr ⟨C,buy,not_not.mp hViol,hC,hEq,hbuy,
      Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_chooseQuery _ _ _ hTest (by simp) (fun _ => hNext))⟩

end GreedyRound
end BoundedWeights
