module

public import Solution.Matching.AtomEncoding
import all Solution.Matching.AtomEncoding
import all Solution.Matching.LineBoundary
import all Solution.Matching.ResidualLine
import all Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualFeasibility
import all Solution.Optimization.ExactLP.WordEncoding
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.QueryFields
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Peel the largest feasible multiple of a perfect matching within the current face. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS
open Finset

namespace WeightedECSS.ExactLP

private def peelItemWord {m : ℕ} (a : Finset (Fin m) × ℚ) : Word :=
  WeightedECSS.setWord a.1 ++ WeightedECSS.ratWord a.2

private structure PeelSlot where
  G : Instance
  p : Option (Fin G.m) → ℚ
  J : Finset (Fin G.m)

private def PeelSlot.word (a : PeelSlot) : Word :=
  frameWord (WeightedECSS.setWord a.J) (matchingResidualInputWord a.G a.p)

private def negAtomVector (a : PeelSlot) : Point a.G :=
  fun i => (-matchingResidualAtom a.J) (some i)

private def peelLineQuery : WordQuery PeelSlot.word
    (fun a => residualLineWord a.G a.p (-matchingResidualAtom a.J)) :=
  let raw := WordQuery.id PeelSlot.word
  let encode : Bool → Word := fun b => WeightedECSS.ratWord (if b then -1 else 0)
  let d : WordQuery PeelSlot.word (fun a => pointWord (negAtomVector a)) :=
    (raw.left.mapOutput (WeightedECSS.Machine.mapWord encode []) (fun a =>
      WeightedECSS.Machine.runs_mapWord encode [] (WeightedECSS.setWord a.J))).castOutput fun a => by
        simp only [pointWord,WeightedECSS.setWord,List.append_nil,List.flatMap_def,List.map_ofFn,Function.comp_def,encode,negAtomVector]
        congr 2
        funext e
        rw [ratWord_eq]
        by_cases he : e ∈ a.J <;> simp [he,matchingResidualAtom,matchingResidual,matchingIncidence]
  (WordQuery.const PeelSlot.word (WeightedECSS.ratWord (-1))).pair (d.pair raw.right)

private def peelStepMachine : WeightedECSS.Machine :=
  let line := peelLineQuery.machine
  let t := line.compose residualLineBoundary
  let next := (t.pairOutput line).compose residualLineShift
  let item := (WeightedECSS.Machine.keepFrameContext.concatOutput t).compose WeightedECSS.Machine.frameEntry
  next.pairOutput item

set_option maxHeartbeats 850000 in
private theorem runs_peelStepMachine {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n) (ends : Fin m → Fin n × Fin n)
    (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (p : Option (Fin m) → ℚ) (hp : ScaledPerfectMatching ends p) (J : Finset (Fin m)) (t : ℚ)
    (hStep : MatchingPeelStep ends p J t) :
    let G := matchingCutInstance hn ends hEnds
    peelStepMachine.runs (PeelSlot.word ⟨G,p,J⟩)
      (frameWord (matchingResidualInputWord G (p-t • matchingResidualAtom J)) (WeightedECSS.batchEntryWord (peelItemWord (J,t)))) := by
  let G := matchingCutInstance hn ends hEnds
  let a : PeelSlot := ⟨G,p,J⟩
  let d := -matchingResidualAtom J
  have hd v : (∑ e ∈ matchingCut ends {v}, d (some e)) = d none := by
    have hh := (scaled_perfect_matching_atom ends hEnds J hStep.matching).degree v
    simpa only [d,Pi.neg_apply,sum_neg_distrib] using congrArg Neg.neg hh
  have hLine := peelLineQuery.runs a
  have hAmt := WeightedECSS.Machine.runs_compose _ _ _ _ _ hLine
    (runs_residualLineBoundary hn hEven ends hEnds p d hp hd t (peel_is_line_boundary ends p J t hStep))
  have hMove := WeightedECSS.Machine.runs_compose _ _ _ _ _
    (WeightedECSS.Machine.runs_pairOutput _ _ a.word _ _ hAmt hLine) (runs_residualLineShift G p d t)
  have he : p+t • d = p-t • matchingResidualAtom J := by simp only [d,smul_neg,sub_eq_add_neg]
  rw [he] at hMove
  have hItem := WeightedECSS.Machine.runs_compose _ _ _ _ _
    (WeightedECSS.Machine.runs_concatOutput _ _ a.word _ _
      (WeightedECSS.Machine.runs_keepFrameContext (WeightedECSS.setWord J) (matchingResidualInputWord G p)) hAmt)
    (WeightedECSS.Machine.runs_frameEntry (peelItemWord (J,t)))
  have hFrame : frameWord (peelItemWord (J,t)) [] = WeightedECSS.batchEntryWord (peelItemWord (J,t)) := by
    simp only [frameWord,WeightedECSS.batchEntryWord,List.append_nil]
  rw [hFrame] at hItem
  exact WeightedECSS.Machine.runs_pairOutput _ _ a.word _ _ hMove hItem

private def positivePeelMachine : WeightedECSS.Machine :=
  (findAtomMask.pairOutput WeightedECSS.Machine.identityWord).compose peelStepMachine

set_option maxHeartbeats 900000 in
private theorem runs_positivePeelMachine {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n) (ends : Fin m → Fin n × Fin n)
    (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (p : Option (Fin m) → ℚ) (hp : ScaledPerfectMatching ends p) (hMass : 0 < p none) :
    let G := matchingCutInstance hn ends hEnds
    ∃ (J : Finset (Fin m)) (t : ℚ), MatchingPeelStep ends p J t ∧
      positivePeelMachine.runs (matchingResidualInputWord G p)
        (frameWord (matchingResidualInputWord G (p-t • matchingResidualAtom J)) (WeightedECSS.batchEntryWord (peelItemWord (J,t)))) := by
  let G := matchingCutInstance hn ends hEnds
  let w := matchingResidualInputWord G p
  obtain ⟨J,hJ,hFace,hMask⟩ := runs_findAtomMask hn hEven ends hEnds p hp hMass
  obtain ⟨t,ht⟩ := scaled_perfect_matching_peel_atom ends hEnds p hp J hJ hFace
  refine ⟨J,t,ht,WeightedECSS.Machine.runs_compose _ _ _ _ _ ?_
    (runs_peelStepMachine hn hEven ends hEnds p hp J t ht)⟩
  exact WeightedECSS.Machine.runs_pairOutput _ _ w _ _ hMask (WeightedECSS.Machine.runs_identityWord w)

end WeightedECSS.ExactLP
