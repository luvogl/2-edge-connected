module

public import Solution.Frontier.FrontierInput
import Solution.Machines.SelectionQueries
import Solution.Ascending.EligibilityEncoding
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Inspect the state table at a potential stop. Select the least price
among compatible records with the same deterministic tie breaking. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

structure StopInput where
  a : FrontierInput
  F : Shore a.G

namespace StopInput

variable (x : StopInput)
abbrev G := x.a.G

@[reducible, expose] def word : Word := frameWord (setWord x.F) x.a.parsed

@[expose] def record (i : Fin x.a.table.length) : Word :=
  let t := x.a.table.get i
  true :: frameWord (ratWord (x.a.toStopData.score i)) (frameWord (setWord t.bought) (setWord t.exits))

@[expose] def reply : Word :=
  (x.a.toStopData.best x.F).elim [false] x.record

private abbrev Job := (x : StopInput) × Fin x.a.table.length

@[reducible] private def job (r : Job) : Word := frameWord (List.replicate r.2.val true) r.1.word

private def fields : WordQuery job (fun r => r.1.a.stateFrame r.2) :=
  let raw := WordQuery.id job
  (raw.left.pair raw.right.right).pipe (FrontierInput.stateRow.reindex (fun r : Job => ⟨r.1.a,r.2⟩))

private def graph : WordQuery job (fun r => graphWord r.1.G) := (WordQuery.id job).right.right.left

private def atCluster : WordQuery job (fun r => setWord r.1.a.C) :=
  (WordQuery.id job).right.right.right.right.right.left

private def exitMask : WordQuery job (fun r => setWord r.1.a.X) :=
  (WordQuery.id job).right.right.right.right.right.right.left

private def atPrices : WordQuery job (fun r => vectorWord r.1.a.d) :=
  (WordQuery.id job).right.right.right.left

private def compatible : WordQuery job (fun r => [decide (r.1.a.toStopData.valid r.1.F r.2)]) :=
  let raw := WordQuery.id job
  let t : WordQuery job (fun r => setWord (r.1.a.table.get r.2).cluster) := fields.left
  let belongs := t.equalMaskBit raw.right.left
  let n := graph.edgeTicks (G := fun r : Job => r.1.G)
  let internal := graph.internalMask (G := fun r : Job => r.1.G) (B := fun _ => univ) n.univMask atCluster
  let subset := fields.right.left.subsetBit (internal.unionMask exitMask)
  let exitCount := (graph.cutMask (G := fun r => r.1.G) exitMask raw.right.left).maskTicks.natValue
  let small := exitCount.compareNat (WordQuery.const job (natWord 2))
  (belongs.andBit (subset.andBit small)).castOutput fun r => by
    simp only [← Bool.decide_and,List.cons.injEq,and_true]
    exact decide_eq_decide.mpr (by
      unfold StopData.valid canStop
      have h : (r.1.G.cut r.1.a.X r.1.F).card < 2 ↔ (r.1.G.cut r.1.a.X r.1.F).card ≤ 1 := by omega
      rw [h])

private def score : WordQuery job (fun r => ratWord (r.1.a.toStopData.score r.2)) :=
  let int := graph.internalMask (G := fun r : Job => r.1.G) (B := fun r => (r.1.a.table.get r.2).exits) fields.right.left atCluster
  (fields.right.right.sumOn atPrices).addRat (int.sumOn atPrices)

private def result : WordQuery job (fun r => r.1.record r.2) :=
  (WordQuery.const job [true]).append (score.pair (fields.right.right.pair fields.right.left))

private abbrev CompareJob := (r : Job) × Fin r.1.a.table.length

@[reducible] private def compareJob (s : CompareJob) : Word := frameWord (List.replicate s.2.val true) (job s.1)

private def beats : WordQuery compareJob (fun s =>
    [decide (s.1.1.a.toStopData.valid s.1.1.F s.2 → s.1.1.a.toStopData.score s.1.2 ≤ s.1.1.a.toStopData.score s.2)]) :=
  let raw := WordQuery.id compareJob
  let other : WordQuery compareJob (fun s => job ⟨s.1.1,s.2⟩) := raw.left.pair raw.right.right
  let valid := other.pipe (compatible.reindex fun s : CompareJob => ⟨s.1.1,s.2⟩)
  let own := raw.right.pipe (score.reindex (fun s : CompareJob => s.1))
  let rival := other.pipe (score.reindex fun s : CompareJob => ⟨s.1.1,s.2⟩)
  (valid.notBit.orBit (rival.lessRat own).notBit).castOutput fun s => by
    simp only [← decide_not,← Bool.decide_or,List.cons.injEq,and_true]
    exact decide_eq_decide.mpr (by
      rw [not_lt]
      tauto)

private def minimum : WordQuery job (fun r =>
    [decide (r.1.a.toStopData.valid r.1.F r.2 ∧
      ∀ j, r.1.a.toStopData.valid r.1.F j → r.1.a.toStopData.score r.2 ≤ r.1.a.toStopData.score j)]) :=
  let raw := WordQuery.id job
  let count := raw.right.right.pipe (FrontierInput.stateTicks.reindex fun r : Job => r.1.a)
  (compatible.andBit ((count.pair raw).checkAll (dataWord := job)
    (p := fun r j => r.1.a.toStopData.valid r.1.F j → r.1.a.toStopData.score r.2 ≤ r.1.a.toStopData.score j) beats)).castOutput fun r => by
    simp only [← Bool.decide_and]

def bestQuery : WordQuery word reply :=
  let raw := WordQuery.id word
  let count := raw.right.pipe (FrontierInput.stateTicks.reindex StopInput.a)
  (count.pair raw).firstOr (dataWord := word) (v := fun x i => x.record i) minimum result (WordQuery.const word [false])

end StopInput
end WeightedECSS.Frontier
