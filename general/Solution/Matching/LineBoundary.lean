module

public import Solution.Matching.ResidualLine
import all Solution.Matching.ResidualLine
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionBounds
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionBoundary
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.Slack.PotentialReport
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Exact boundary discovery with bit lengths computed from the encoded line. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS

namespace WeightedECSS.ExactLP

private theorem residual_line_grids (G : Instance) (z d : Option (Fin G.m) → ℚ) :
    let L := (residualLineWord G z d).length
    ∃ D K, MatchingDirectionGrid z L D ∧ MatchingDirectionGrid d L K := by
  let L := (residualLineWord G z d).length
  let zx : Point G := fun e => z (some e)
  let dx : Point G := fun e => d (some e)
  have hw : L = 2*(ratWord (d none)).length+1 +
      (2*(pointWord dx).length+1 +
       (2*(graphWord G).length+1+(2*(ratWord (z none)).length+1+(pointWord zx).length))) := by
    simp only [L,residualLineWord,matchingDirectionPacketWord,matchingResidualInputWord,slack_context_word_length,
      frameWord_length,ratWord_eq,zx,dx]
  have hz : (∑ i, (ratWord (z i)).length) ≤ L := by
    rw [Fintype.sum_option]
    change (ratWord (z none)).length + (∑ i, (ratWord (zx i)).length) ≤ L
    rw [← matching_point_wire_length G zx,hw]
    omega
  have hd : (∑ i, (ratWord (d i)).length) ≤ L := by
    rw [Fintype.sum_option]
    change (ratWord (d none)).length + (∑ i, (ratWord (dx i)).length) ≤ L
    rw [← matching_point_wire_length G dx,hw]
    omega
  obtain ⟨D,hD⟩ := matching_direction_grid_of_wire_length z L hz
  obtain ⟨K,hK⟩ := matching_direction_grid_of_wire_length d L hd
  exact ⟨D,K,hD,hK⟩

private def residualLineBoundary : WeightedECSS.Machine :=
  let ticks := WeightedECSS.Machine.unaryLengthAffine 4 0
  (ticks.pairOutput WeightedECSS.Machine.identityWord).compose (WeightedECSS.Machine.exactThreshold residualLineCompare)

private theorem runs_residualLineBoundary {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (z d : Option (Fin m) → ℚ) (hz : ScaledPerfectMatching ends z)
    (hd : ∀ v, ∑ e ∈ matchingCut ends {v}, d (some e) = d none)
    (t : ℚ) (hB : MatchingDirectionBoundary ends z d t) :
    residualLineBoundary.runs (residualLineWord (matchingCutInstance hn ends hEnds) z d) (WeightedECSS.ratWord t) := by
  let G := matchingCutInstance hn ends hEnds
  let w := residualLineWord G z d
  let L := w.length
  obtain ⟨D,K,hD,hK⟩ := residual_line_grids G z d
  obtain ⟨r,hSlope,ht⟩ := hB.limiting
  have hRat := matching_direction_ratio_size ends z d L D K hD hK r hSlope
  dsimp only at hRat
  rw [← ht] at hRat
  have hTicks := WeightedECSS.Machine.runs_unaryLengthAffine 4 0 w
  rw [add_zero,Nat.mul_comm] at hTicks
  have hInput := WeightedECSS.Machine.runs_pairOutput _ _ w _ _ hTicks (WeightedECSS.Machine.runs_identityWord w)
  exact WeightedECSS.Machine.runs_compose _ _ _ _ _ hInput
    (WeightedECSS.Machine.runs_exactThreshold residualLineCompare w t (4*L) hB.positive.le hRat.2 hRat.1
      (runs_residualLineCompare hn hEven ends hEnds z d hz hd t hB.positive.le hB.maximal))

private theorem peel_is_line_boundary {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (z : Option (Fin m) → ℚ) (J : Finset (Fin m)) (t : ℚ)
    (h : MatchingPeelStep ends z J t) : MatchingDirectionBoundary ends z (-matchingResidualAtom J) t := by
  refine ⟨h.positive,fun s _ => ?_,?_⟩
  · simpa only [smul_neg,← sub_eq_add_neg] using h.maximal s
  · obtain ⟨r,hr,hEq⟩ := h.limiting
    exact ⟨r,by simpa only [map_neg,neg_neg_iff_pos] using hr,by simpa only [map_neg,neg_neg] using hEq⟩

end WeightedECSS.ExactLP
