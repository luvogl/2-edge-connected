module

public import Solution.Optimization.ExactThreshold
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionBounds
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualSeparation
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import all Solution.Optimization.ExactLP.WordEncoding
import Solution.Optimization.ExactLPBridge
import Solution.Machines.BitFolds
import Solution.Machines.Conditional
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.QueryFields
import Solution.Machines.RationalComparison
import Solution.Machines.WordQueries
import Solution.Machines.UnaryArithmetic
import Mathlib.Tactic

/-! Query and follow a line that preserves all perfect-matching degree equations. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
open WeightedECSS

namespace WeightedECSS.ExactLP

private def residualLineWord (G : Instance) (z d : Option (Fin G.m) → ℚ) : Word :=
  frameWord (WeightedECSS.ratWord (d none)) (matchingDirectionPacketWord G z d)

private def residualLineInput (G : Instance) (z d : Option (Fin G.m) → ℚ) (s : ℚ) : Word :=
  frameWord (WeightedECSS.ratWord s) (residualLineWord G z d)

private structure LineSlot where
  G : Instance
  z : Option (Fin G.m) → ℚ
  d : Option (Fin G.m) → ℚ
  s : ℚ

private def LineSlot.word (a : LineSlot) : Word := residualLineInput a.G a.z a.d a.s

private def LineSlot.zeroMassDirection (a : LineSlot) : Option (Fin a.G.m) → ℚ :=
  matchingResidual 0 (fun e => a.d (some e))

set_option maxHeartbeats 800000 in
private def lineShiftQuery : WordQuery LineSlot.word (fun a => matchingResidualInputWord a.G (a.z+a.s • a.d)) :=
  let raw := WordQuery.id LineSlot.word
  let mul := (raw.left.pair raw.right.left).mapOutput WeightedECSS.Machine.multiplyRat
    (fun a => WeightedECSS.Machine.runs_multiplyRat a.s (a.d none))
  let base : WordQuery LineSlot.word (fun a => WeightedECSS.ratWord (a.z none)) :=
    raw.right.right.right.right.left.castOutput fun _ => ratWord_eq _
  let mass := (base.pair mul).mapOutput WeightedECSS.Machine.addRat
    (fun a => WeightedECSS.Machine.runs_addRat (a.z none) (a.s*a.d none))
  let shifted : WordQuery LineSlot.word (fun a => matchingResidualInputWord a.G (a.z+a.s • a.zeroMassDirection)) :=
    (raw.left.pair raw.right.right).mapOutput matchingDirectedResidualMachine.toMachine fun a => by
      have h := matchingDirectedResidualMachine.runs_toMachine
        (matching_directed_residual_machine_computes a.G a.z a.zeroMassDirection a.s rfl)
      rwa [ratWord_eq] at h
  (shifted.left.pair (mass.pair shifted.right.right)).castOutput fun a => by
    simp only [matchingResidualInputWord,slackContextWord,frameWord,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ratWord_eq]
    rfl

private def residualLineShift : WeightedECSS.Machine := lineShiftQuery.machine

private theorem runs_residualLineShift (G : Instance) (z d : Option (Fin G.m) → ℚ) (s : ℚ) :
    residualLineShift.runs (residualLineInput G z d s) (matchingResidualInputWord G (z+s • d)) :=
  lineShiftQuery.runs ⟨G,z,d,s⟩

private def residualLineSeparator : WeightedECSS.Machine :=
  residualLineShift.compose matchingResidualSeparationMachine.toMachine

private theorem residual_line_degree {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (z d : Option (Fin m) → ℚ) (hz : ScaledPerfectMatching ends z)
    (hd : ∀ v, ∑ e ∈ matchingCut ends {v}, d (some e) = d none) (s : ℚ) :
    ∀ v, ∑ e ∈ matchingCut ends {v}, (z+s • d) (some e) = (z+s • d) none := by
  intro v
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,hz.degree v,hd v]

set_option maxHeartbeats 1600000 in
private theorem runs_residualLineSeparator {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (z d : Option (Fin m) → ℚ) (hz : ScaledPerfectMatching ends z)
    (hd : ∀ v, ∑ e ∈ matchingCut ends {v}, d (some e) = d none) (s : ℚ) :
    let G := matchingCutInstance hn ends hEnds
    ∃ reply, MatchingSeparationReply ends (z+s • d) reply ∧
      residualLineSeparator.runs (residualLineInput G z d s) (matchingSeparationReplyWord G reply) := by
  let G := matchingCutInstance hn ends hEnds
  obtain ⟨r,hR,hRun⟩ := matching_residual_separation_machine_computes hn hEven ends hEnds (z+s • d)
    (residual_line_degree ends z d hz hd s)
  have hShift := runs_residualLineShift G z d s
  have hSep : matchingResidualSeparationMachine.toMachine.runs
      (matchingResidualInputWord G (z+s • d)) (matchingSeparationReplyWord G r) :=
    matchingResidualSeparationMachine.runs_toMachine hRun
  refine ⟨r,hR,?_⟩
  exact WeightedECSS.Machine.runs_compose residualLineShift matchingResidualSeparationMachine.toMachine
    (residualLineInput G z d s) (matchingResidualInputWord G (z+s • d)) (matchingSeparationReplyWord G r) hShift hSep

private def residualLineCompare : WeightedECSS.Machine :=
  let negative := (WeightedECSS.Machine.keepFrameContext.concatOutput
    (WeightedECSS.Machine.constantWord (WeightedECSS.ratWord 0))).compose WeightedECSS.Machine.lessRat
  negative.chooseQuery (WeightedECSS.Machine.constantWord [false]) (residualLineSeparator.compose WeightedECSS.Machine.firstBit)

private theorem runs_residualLineCompare {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (z d : Option (Fin m) → ℚ) (hz : ScaledPerfectMatching ends z)
    (hd : ∀ v, ∑ e ∈ matchingCut ends {v}, d (some e) = d none)
    (t : ℚ) (ht : 0 ≤ t) (hMax : ∀ s, 0 ≤ s → (ScaledPerfectMatching ends (z+s • d) ↔ s ≤ t))
    (s : ℚ) :
    residualLineCompare.runs (residualLineInput (matchingCutInstance hn ends hEnds) z d s) [decide (t < s)] := by
  let G := matchingCutInstance hn ends hEnds
  let packet := residualLineWord G z d
  let input := residualLineInput G z d s
  have hTest := WeightedECSS.Machine.runs_compose _ _ _ _ _
    (WeightedECSS.Machine.runs_concatOutput _ _ input _ _
      (WeightedECSS.Machine.runs_keepFrameContext (WeightedECSS.ratWord s) packet)
      (WeightedECSS.Machine.runs_constantWord input (WeightedECSS.ratWord 0)))
    (WeightedECSS.Machine.runs_lessRat s 0)
  refine WeightedECSS.Machine.runs_chooseQuery _ _ _ hTest ?_ ?_
  · intro h
    have hs := of_decide_eq_true h
    rw [decide_eq_false (not_lt_of_ge (hs.le.trans ht))]
    exact WeightedECSS.Machine.runs_constantWord input [false]
  · intro h
    have hs : 0 ≤ s := le_of_not_gt (of_decide_eq_false h)
    obtain ⟨r,hReply,hRun⟩ := runs_residualLineSeparator hn hEven ends hEnds z d hz hd s
    obtain ⟨tail, hTail⟩ := matching_separation_reply_word_head G r
    rw [hTail] at hRun
    have he : r.isSome = decide (t < s) := by
      cases r with
      | none =>
        have hl := (hMax s hs).mp hReply
        exact (decide_eq_false (not_lt_of_ge hl)).symm
      | some row =>
        have hl : t < s := lt_of_not_ge fun hle => (hReply.not_ge ((hMax s hs).mpr hle |>.nonneg row))
        exact (decide_eq_true hl).symm
    rw [← he]
    exact WeightedECSS.Machine.runs_compose _ _ _ _ _ hRun (WeightedECSS.Machine.runs_firstBit r.isSome tail)

end WeightedECSS.ExactLP
