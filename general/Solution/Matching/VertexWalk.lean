module

public import Solution.Matching.VertexBounds
import all Solution.Matching.VertexTick
import all Solution.Matching.VertexEncoding
import all Solution.Matching.VertexFace
import all Solution.Matching.VertexBounds
import all Solution.Optimization.ExactLP.TerminalCover.ConePeeling
import all Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionBounds
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionSearch
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.WordEncoding
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Run the vertex walk for the combined dimension bound and read the matching mask. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS
open Finset

namespace WeightedECSS.ExactLP

private def faceJob : WeightedECSS.Machine := WeightedECSS.Machine.keepFrameContext.compose faceTick

private def facePad (l : ℕ) : Word := List.replicate (faceWidth.eval l) true

private theorem face_stable_trace (state : Word) (l k : ℕ) (h : faceTick.runs state state) :
    InputBoundedWordFold faceJob state (List.replicate k (facePad l)) state := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    rw [List.replicate_succ]
    exact .cons (WeightedECSS.Machine.runs_compose _ _ _ _ _
      (WeightedECSS.Machine.runs_keepFrameContext state (facePad l)) h) (Nat.le_add_right _ _) ih

set_option maxHeartbeats 1600000 in
private theorem face_walk_trace {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (start : FacePoint m) (l : ℕ)
    (hnL : n ≤ l) (hmL : m ≤ l) (hgL : (graphWord (matchingCutInstance hn ends hEnds)).length ≤ l)
    (remaining : ℕ) (p : FacePoint m) (known : FaceRows n m)
    (h : FacePointOK ends start p known)
    (D : ℕ) (hD : 0 < D) (hGrid : ∀ i, OnRationalGrid D (p i))
    (hRank : faceRank ends p known < remaining)
    (hRows : known.length+remaining ≤ faceSteps.eval l)
    (hB : D ≤ 2^(l+3*faceDirectionBound.eval l*(faceSteps.eval l-remaining))) :
    let G := matchingCutInstance hn ends hEnds
    ∃ (J : Finset (Fin m)) (rows : FaceRows n m), LabelPerfectMatching ends J ∧
      matchingResidualAtom J ∈ coneTightSpace (matchingConeRows ends) start ∧
      InputBoundedWordFold faceJob (faceStateWord G p known) (List.replicate remaining (facePad l))
        (faceStateWord G (matchingResidualAtom J) rows) := by
  let G := matchingCutInstance hn ends hEnds
  let L := faceDirectionBound.eval l
  let N := faceSteps.eval l
  induction remaining generalizing p known D with
  | zero => omega
  | succ k ih =>
    have hLen := face_len_direction_bound G known l hnL hmL hgL (by omega)
    rcases runs_faceTick hn hEven ends hEnds start p known h D L hGrid hLen with hDone | hNext
    · obtain ⟨J,hJ,hAtom,hStable⟩ := hDone
      exact ⟨J,known,hJ,hAtom ▸ h.tight,hAtom ▸ face_stable_trace _ l (k+1) hStable⟩
    · obtain ⟨p',rows,hStep,hMove⟩ := hNext
      obtain ⟨f,hf,hFBound,hNew⟩ := hMove.grid
      have hDB : D*f ≤ 2^(l+3*L*(N-k)) := by
        apply (Nat.mul_le_mul hB hFBound).trans
        rw [← pow_add]
        have hN : N-k = N-(k+1)+1 := by dsimp [N]; omega
        rw [hN,Nat.mul_add,Nat.mul_one,← Nat.add_assoc]
      have hR : rows.length+k ≤ N := by
        have hW := hMove.rows_le
        omega
      obtain ⟨J,last,hJ,hTight,hTrace⟩ := ih p' rows hMove.valid (D*f) (Nat.mul_pos hD hf) hNew
        (by have he := hMove.smaller; omega) hR hDB
      have hBig : D*f ≤ 2^faceGridBound.eval l := by
        rw [face_grid_bound_eval]
        exact hDB.trans (Nat.pow_le_pow_right (by decide)
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _))
      have hWidth := face_state_length G p' rows l (D*f) hgL hnL hmL (by omega)
        (Nat.mul_pos hD hf) hBig hNew hMove.valid.feasible hMove.valid.unit.le
      have hWidth' : (faceStateWord G p' rows).length ≤ (faceStateWord G p known).length + (facePad l).length :=
        hWidth.trans (by simp only [facePad,List.length_replicate]; exact Nat.le_add_left _ _)
      refine ⟨J,last,hJ,hTight,?_⟩
      rw [List.replicate_succ]
      exact .cons (WeightedECSS.Machine.runs_compose _ _ _ _ _
        (WeightedECSS.Machine.runs_keepFrameContext (faceStateWord G p known) (facePad l)) hStep) hWidth' hTrace

private def faceWalkPrepare : WeightedECSS.Machine :=
  let copy := WeightedECSS.Machine.identityWord
  let initial := copy.pairOutput (WeightedECSS.Machine.constantWord [])
  let pad := (WeightedECSS.Machine.unaryPolynomial faceWidth).compose WeightedECSS.Machine.frameEntry
  let jobs := ((WeightedECSS.Machine.unaryPolynomial faceSteps).pairOutput pad).compose WeightedECSS.Machine.repeatWord
  initial.pairOutput jobs

private theorem runs_faceWalkPrepare (w : Word) :
    faceWalkPrepare.runs w (frameWord (frameWord w []) (WeightedECSS.wordBatch
      (List.replicate (faceSteps.eval w.length) (facePad w.length)))) := by
  let p := facePad w.length
  let k := faceSteps.eval w.length
  have hPad := WeightedECSS.Machine.runs_compose _ _ _ _ _
    (WeightedECSS.Machine.runs_unaryPolynomial faceWidth w) (WeightedECSS.Machine.runs_frameEntry p)
  have he : (List.replicate k (WeightedECSS.batchEntryWord p)).flatten =
      WeightedECSS.wordBatch (List.replicate k p) := by
    simp only [WeightedECSS.wordBatch,List.flatMap_def,List.map_replicate]
  have hJobs := WeightedECSS.Machine.runs_repeatWord k (WeightedECSS.batchEntryWord p)
  rw [he] at hJobs
  have hPad' : ((WeightedECSS.Machine.unaryPolynomial faceWidth).compose WeightedECSS.Machine.frameEntry).runs
      w (WeightedECSS.batchEntryWord p) := by simpa only [frameWord,WeightedECSS.batchEntryWord,List.append_nil] using hPad
  exact WeightedECSS.Machine.runs_pairOutput _ _ w _ _
    (WeightedECSS.Machine.runs_pairOutput _ _ w _ _
      (WeightedECSS.Machine.runs_identityWord w) (WeightedECSS.Machine.runs_constantWord w []))
    (WeightedECSS.Machine.runs_compose _ _ _ _ _ (WeightedECSS.Machine.runs_pairOutput _ _ w _ _
      (WeightedECSS.Machine.runs_unaryPolynomial faceSteps w) hPad') hJobs)

private def faceWalk : WeightedECSS.Machine :=
  faceWalkPrepare.compose ((WeightedECSS.Machine.foldWords faceJob).compose WeightedECSS.Machine.keepFrameContext)

set_option maxHeartbeats 1200000 in
private theorem runs_faceWalk {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n) (ends : Fin m → Fin n × Fin n)
    (hEnds : ∀ e, (ends e).1 ≠ (ends e).2) (p : FacePoint m) (hp : ScaledPerfectMatching ends p) (hUnit : p none = 1) :
    let G := matchingCutInstance hn ends hEnds
    ∃ J : Finset (Fin m), LabelPerfectMatching ends J ∧
      matchingResidualAtom J ∈ coneTightSpace (matchingConeRows ends) p ∧
      faceWalk.runs (matchingResidualInputWord G p) (matchingResidualInputWord G (matchingResidualAtom J)) := by
  let G := matchingCutInstance hn ends hEnds
  let w := matchingResidualInputWord G p
  let l := w.length
  let N := faceSteps.eval l
  obtain ⟨hnL,hmL,hgL,hRats⟩ := residual_packet_sizes G p
  change m ≤ l at hmL
  obtain ⟨D,hD⟩ := matching_direction_grid_of_wire_length p l hRats
  have hRank : faceRank ends p [] < N := by
    have hr := face_rank_le ends p []
    rw [show N = 2*l+3 from face_steps_eval l]
    omega
  have hBase : FacePointOK ends p p [] :=
    ⟨hp,hUnit,(mem_cone_tight_space _ _ _).mpr (fun _ h => h),by simp⟩
  have hDSize : D ≤ 2^(l+3*faceDirectionBound.eval l*(faceSteps.eval l-N)) := by
    simpa only [N,Nat.sub_self,Nat.mul_zero,add_zero] using hD.denominator
  obtain ⟨J,rows,hJ,hFace,hTrace⟩ := face_walk_trace hn hEven ends hEnds p l hnL hmL hgL N p [] hBase
    D hD.positive hD.grid hRank (by simp [N]) hDSize
  have hFold := WeightedECSS.Machine.runs_foldWords_inputBounded faceJob _ _ _ hTrace
  refine ⟨J,hJ,hFace,WeightedECSS.Machine.runs_compose _ _ _ _ _ (runs_faceWalkPrepare w) ?_⟩
  exact WeightedECSS.Machine.runs_compose _ _ _ _ _ hFold
    (WeightedECSS.Machine.runs_keepFrameContext (matchingResidualInputWord G (matchingResidualAtom J))
      (matchingDirectionKnownRowsWord G rows))

end WeightedECSS.ExactLP
