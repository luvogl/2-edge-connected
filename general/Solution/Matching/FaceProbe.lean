module

public import Solution.Matching.VertexFace
import all Solution.Matching.LineBoundary
import all Solution.Matching.ResidualLine
import all Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionBounds
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionBoundary
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualSeparation
import all Solution.Optimization.ExactLP.TerminalCover.MatchingTightDirections
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Inspect a small step in both directions for a new tight matching row. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS

namespace WeightedECSS.ExactLP

private def faceProbeSize (w : Word) : ℚ := 1 / (2:ℚ)^(3*w.length+1)

private def faceProbeMagnitude : WeightedECSS.Machine :=
  (WeightedECSS.Machine.unaryLengthAffine 3 1).compose WeightedECSS.Machine.inversePowerOfTwo

private def faceProbeAmount (plus : Bool) : WeightedECSS.Machine :=
  if plus then faceProbeMagnitude else
    ((WeightedECSS.Machine.constantWord (WeightedECSS.ratWord 0)).pairOutput faceProbeMagnitude).compose WeightedECSS.Machine.subtractRat

private def faceProbeQuery (plus : Bool) : WeightedECSS.Machine :=
  ((faceProbeAmount plus).pairOutput WeightedECSS.Machine.identityWord).compose residualLineSeparator

private theorem runs_faceProbeQuery {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (p d : Option (Fin m) → ℚ) (hp : ScaledPerfectMatching ends p) (hd : MatchingDegreeDirection ends d)
    (plus : Bool) :
    let G := matchingCutInstance hn ends hEnds
    let w := residualLineWord G p d
    let eps := faceProbeSize w
    ∃ r, MatchingSeparationReply ends (p+(if plus then eps else -eps) • d) r ∧
      (faceProbeQuery plus).runs w (matchingSeparationReplyWord G r) := by
  let G := matchingCutInstance hn ends hEnds
  let w := residualLineWord G p d
  let eps := faceProbeSize w
  have hWidth := WeightedECSS.Machine.runs_unaryLengthAffine 3 1 w
  rw [Nat.mul_comm] at hWidth
  have hMagnitude := WeightedECSS.Machine.runs_compose _ _ _ _ _ hWidth
    (WeightedECSS.Machine.runs_inversePowerOfTwo (3*w.length+1))
  have hNeg := WeightedECSS.Machine.runs_compose _ _ _ _ _
    (WeightedECSS.Machine.runs_pairOutput _ _ w _ _ (WeightedECSS.Machine.runs_constantWord w (WeightedECSS.ratWord 0)) hMagnitude)
    (WeightedECSS.Machine.runs_subtractRat 0 eps)
  have hAmount : (faceProbeAmount plus).runs w (WeightedECSS.ratWord (if plus then eps else -eps)) := by
    cases plus
    · simpa only [faceProbeAmount,faceProbeMagnitude,Bool.false_eq_true,ite_false,zero_sub] using hNeg
    · simpa only [faceProbeAmount,faceProbeMagnitude,ite_true,eps,faceProbeSize] using hMagnitude
  have hDir v : (∑ e ∈ matchingCut ends {v}, d (some e)) = d none := (hd.2 v).trans hd.1.symm
  obtain ⟨r,hReply,hRun⟩ := runs_residualLineSeparator hn hEven ends hEnds p d hp hDir
    (if plus then eps else -eps)
  exact ⟨r,hReply,WeightedECSS.Machine.runs_compose _ _ _ _ _
    (WeightedECSS.Machine.runs_pairOutput _ _ w _ _ hAmount (WeightedECSS.Machine.runs_identityWord w)) hRun⟩

private def faceProbe : WeightedECSS.Machine :=
  let plus := faceProbeQuery true
  (plus.compose WeightedECSS.Machine.firstBit).chooseQuery plus (faceProbeQuery false)

set_option maxHeartbeats 800000 in
private theorem runs_faceProbe {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (p d : Option (Fin m) → ℚ) (known : List (MatchingConeRow (Fin n) (Fin m)))
    (hp : ScaledPerfectMatching ends p) (hd : MatchingDegreeDirection ends d)
    (hKnown : d ∈ matchingKnownDirections ends known) :
    let G := matchingCutInstance hn ends hEnds
    ∃ r, MatchingProbeCertificate ends p d known r ∧
      faceProbe.runs (residualLineWord G p d) (matchingSeparationReplyWord G r) := by
  let G := matchingCutInstance hn ends hEnds
  let w := residualLineWord G p d
  let L := w.length
  let eps := faceProbeSize w
  obtain ⟨D,K,hD,hK⟩ := residual_line_grids G p d
  have hPos : 0 < eps := by unfold eps faceProbeSize; positivity
  have hdQ : (D : ℚ) ≤ (2:ℚ)^L := by exact_mod_cast hD.denominator
  have hSmall : eps * matchingDirectionSize d < 1 / (D : ℚ) := by
    calc
      _ ≤ eps * (2:ℚ)^(2*L) := mul_le_mul_of_nonneg_left hK.size hPos.le
      _ < 1 / (2:ℚ)^L := by
        change (1 / (2:ℚ)^(3*L+1)) * (2:ℚ)^(2*L) < _
        rw [show 3*L+1 = 2*L+L+1 by omega,pow_succ,pow_add]
        have hPower (k : ℕ) : (0:ℚ) < 2^k := by positivity
        field_simp [ne_of_gt (hPower _), (hPower _).le]
        nlinarith only [hPower L,hPower (2*L),mul_pos (hPower L) (hPower (2*L))]
      _ ≤ _ := one_div_le_one_div_of_le (by exact_mod_cast hD.positive) hdQ
  obtain ⟨plus,hP,hPlus⟩ := runs_faceProbeQuery hn hEven ends hEnds p d hp hd true
  obtain ⟨minus,hM,hMinus⟩ := runs_faceProbeQuery hn hEven ends hEnds p d hp hd false
  change MatchingSeparationReply ends (p+eps • d) plus at hP
  change MatchingSeparationReply ends (p+(-eps) • d) minus at hM
  have hCert := matching_signed_probes_certify_direction ends p d hp D hD.positive hD.grid known hKnown eps hPos hSmall
    plus minus hP hM
  obtain ⟨tail, hTail⟩ := matching_separation_reply_word_head G plus
  have hFirst := WeightedECSS.Machine.runs_compose _ _ _ _ _ (hTail ▸ hPlus)
    (WeightedECSS.Machine.runs_firstBit plus.isSome tail)
  refine ⟨plus.or minus,hCert,WeightedECSS.Machine.runs_chooseQuery _ _ _ hFirst ?_ ?_⟩
  · intro h
    cases plus with
    | none => contradiction
    | some row => exact hPlus
  · intro h
    cases plus with
    | none => exact hMinus
    | some row => contradiction

end WeightedECSS.ExactLP
