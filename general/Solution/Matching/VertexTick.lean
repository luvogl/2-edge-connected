module

public import Solution.Matching.VertexEncoding
import all Solution.Matching.VertexEncoding
import all Solution.Matching.FaceProbe
import all Solution.Matching.VertexFace
import all Solution.Matching.LineBoundary
import all Solution.Matching.ResidualLine
import all Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionSearch
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionBoundary
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionLPEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualSeparation
import all Solution.Optimization.ExactLP.TerminalCover.MatchingTightDirections
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeelBounds
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! A vertex walk either recognizes a perfect matching, records a tight row, or reaches a smaller face. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS
open Finset

namespace WeightedECSS.ExactLP

private def faceAdvanceMachine : WeightedECSS.Machine :=
  let prepared := WeightedECSS.Machine.takeFramePayload
  let line := prepared.compose faceLineQuery.machine
  let step := line.compose residualLineBoundary
  let moved := (step.pairOutput line).compose residualLineShift
  let known := prepared.compose (WeightedECSS.Machine.takeFramePayload.compose WeightedECSS.Machine.takeFramePayload)
  moved.pairOutput known

set_option maxHeartbeats 850000 in
private theorem runs_faceAdvanceMachine {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (p : FacePoint m) (x : Fin m → ℚ) (known : FaceRows n m)
    (hp : ScaledPerfectMatching ends p) (hd : MatchingDegreeDirection ends (matchingResidual 0 x))
    (t : ℚ) (ht : MatchingDirectionBoundary ends p (matchingResidual 0 x) t) :
    let G := matchingCutInstance hn ends hEnds
    let b : FaceDirectionPacket := ⟨⟨G,p,known⟩,x⟩
    faceAdvanceMachine.runs (FaceProbePacket.word ⟨b,none⟩) (faceStateWord G (p+t • b.direction) known) := by
  let G := matchingCutInstance hn ends hEnds
  let b : FaceDirectionPacket := ⟨⟨G,p,known⟩,x⟩
  let input := FaceProbePacket.word ⟨b,none⟩
  have hPacket := WeightedECSS.Machine.runs_takeFramePayload (matchingSeparationReplyWord G none) b.word
  have hLine := WeightedECSS.Machine.runs_compose _ _ _ _ _ hPacket (faceLineQuery.runs b)
  have he v : (∑ e ∈ matchingCut ends {v}, b.direction (some e)) = b.direction none := (hd.2 v).trans hd.1.symm
  have hBoundary := runs_residualLineBoundary hn hEven ends hEnds p b.direction hp he t ht
  have hStep := WeightedECSS.Machine.runs_compose _ _ _ _ _ hLine hBoundary
  have hReply := WeightedECSS.Machine.runs_pairOutput _ _ input _ _ hStep hLine
  have hMoved := WeightedECSS.Machine.runs_compose _ _ _ _ _ hReply (runs_residualLineShift G p b.direction t)
  have hKnown := WeightedECSS.Machine.runs_compose _ _ _ _ _ hPacket
    (WeightedECSS.Machine.runs_compose _ _ _ _ _
      (WeightedECSS.Machine.runs_takeFramePayload b.classifiedWord b.state.word)
      (WeightedECSS.Machine.runs_takeFramePayload (matchingResidualInputWord G p) (matchingDirectionKnownRowsWord G known)))
  exact WeightedECSS.Machine.runs_pairOutput _ _ input _ _ hMoved hKnown

private def faceFollow : WeightedECSS.Machine :=
  let probe := faceLineQuery.machine.compose faceProbe
  let read := WeightedECSS.Machine.keepFrameContext.compose WeightedECSS.Machine.firstBit
  (probe.pairOutput WeightedECSS.Machine.identityWord).compose (read.chooseQuery faceRecordRow.machine faceAdvanceMachine)

private def faceTick : WeightedECSS.Machine :=
  let classified := WeightedECSS.Machine.keepFrameContext.compose
    (WeightedECSS.Machine.keepFrameContext.compose WeightedECSS.Machine.firstBit)
  faceDirectionPrepare.compose (classified.chooseQuery WeightedECSS.Machine.takeFramePayload faceFollow)

private def DirectionLength (G : Instance) (known : FaceRows G.n G.m) : ℕ :=
  (polyMachineOutputBound matchingDirectionSearchMachine).eval (matchingDirectionSearchWord G known).length + 5

private structure FaceProgress {n m : ℕ} (ends : Fin m → Fin n × Fin n) (start p : FacePoint m)
    (known : FaceRows n m) (D L : ℕ) (next : FacePoint m) (rows : FaceRows n m) : Prop where
  valid : FacePointOK ends start next rows
  smaller : faceRank ends next rows < faceRank ends p known
  rows_le : rows.length ≤ known.length+1
  grid : ∃ b : ℕ, 0 < b ∧ b ≤ 2^(3*L) ∧ ∀ i, OnRationalGrid (D*b) (next i)

private theorem runs_classifiedFlag (b : FaceDirectionPacket) :
    (WeightedECSS.Machine.keepFrameContext.compose
      (WeightedECSS.Machine.keepFrameContext.compose WeightedECSS.Machine.firstBit)).runs b.word [decide (b.x = 0)] := by
  exact WeightedECSS.Machine.runs_compose _ _ _ _ _
    (WeightedECSS.Machine.runs_keepFrameContext b.classifiedWord b.state.word)
    (WeightedECSS.Machine.runs_compose _ _ _ _ _
      (WeightedECSS.Machine.runs_keepFrameContext b.flagWord (pointWord b.x))
      (WeightedECSS.Machine.runs_firstBit (decide (b.x = 0)) []))

set_option maxHeartbeats 1100000 in
private theorem runs_faceFollow {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (start p : FacePoint m) (known : FaceRows n m) (x : Fin m → ℚ)
    (h : FacePointOK ends start p known) (hX : x ≠ 0)
    (hd : MatchingDegreeDirection ends (matchingResidual 0 x))
    (hKnown : matchingResidual 0 x ∈ matchingKnownDirections ends known)
    (D K L : ℕ) (hLen : (pointWord (G := matchingCutInstance hn ends hEnds) x).length+5 ≤ L)
    (hGrid : ∀ i, OnRationalGrid D (p i))
    (hDir : MatchingDirectionGrid (matchingResidual 0 x) ((pointWord (G := matchingCutInstance hn ends hEnds) x).length+5) K) :
    let G := matchingCutInstance hn ends hEnds
    let b : FaceDirectionPacket := ⟨⟨G,p,known⟩,x⟩
    ∃ next rows, faceFollow.runs b.word (faceStateWord G next rows) ∧
      FaceProgress ends start p known D L next rows := by
  let G := matchingCutInstance hn ends hEnds
  let b : FaceDirectionPacket := ⟨⟨G,p,known⟩,x⟩
  let d := matchingResidual 0 x
  obtain ⟨r,hCert,hProbe⟩ := runs_faceProbe hn hEven ends hEnds p d known h.feasible hd hKnown
  have hProbeWord := WeightedECSS.Machine.runs_pairOutput _ _ b.word _ _
    (WeightedECSS.Machine.runs_compose _ _ _ _ _ (faceLineQuery.runs b) hProbe)
    (WeightedECSS.Machine.runs_identityWord b.word)
  obtain ⟨tail, hTail⟩ := matching_separation_reply_word_head G r
  have hFlag := WeightedECSS.Machine.runs_compose _ _ _ _ _
    (WeightedECSS.Machine.runs_keepFrameContext (matchingSeparationReplyWord G r) b.word)
    (hTail ▸ WeightedECSS.Machine.runs_firstBit r.isSome tail)
  cases r with
  | none =>
    have hNonzero : d ≠ 0 := fun he => hX (funext fun e => congrFun he (some e))
    obtain ⟨t,ht⟩ := matching_direction_reaches_boundary ends hEnds p d h.feasible hd hNonzero hCert
    obtain ⟨hValid,hRank⟩ := face_advance ends start p d known h hd hCert t ht
    obtain ⟨f,hf,hFSize,hNew⟩ := face_boundary_grid ends p d D K _ hGrid hDir t ht
    refine ⟨p+t • d, known,?_ ,hValid,hRank,Nat.le_succ _,⟨f,hf,?_,hNew⟩⟩
    · have hRun := runs_faceAdvanceMachine hn hEven ends hEnds p x known h.feasible hd t ht
      exact WeightedECSS.Machine.runs_compose _ _ _ _ _ hProbeWord
        (WeightedECSS.Machine.runs_chooseQuery _ _ _ hFlag (by simp) (fun _ => hRun))
    · exact hFSize.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hLen))
  | some row =>
    obtain ⟨hValid,hRank⟩ := face_add_row ends start p known h row hCert
    refine ⟨p,row::known,?_,hValid,hRank,le_rfl,⟨1,by decide,Nat.one_le_pow _ _ (by decide),?_⟩⟩
    · exact WeightedECSS.Machine.runs_compose _ _ _ _ _ hProbeWord
        (WeightedECSS.Machine.runs_chooseQuery _ _ _ hFlag (fun _ => faceRecordRow.runs ⟨b,row⟩) (by simp))
    · simpa only [Nat.mul_one] using hGrid

set_option maxHeartbeats 1500000 in
private theorem runs_faceTick {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (start p : FacePoint m) (known : FaceRows n m) (h : FacePointOK ends start p known)
    (D L : ℕ) (hGrid : ∀ i, OnRationalGrid D (p i))
    (hBound : DirectionLength (matchingCutInstance hn ends hEnds) known ≤ L) :
    let G := matchingCutInstance hn ends hEnds
    (∃ J : Finset (Fin m), LabelPerfectMatching ends J ∧ p = matchingResidualAtom J ∧
      faceTick.runs (faceStateWord G p known) (faceStateWord G p known)) ∨
    ∃ next rows, faceTick.runs (faceStateWord G p known) (faceStateWord G next rows) ∧
      FaceProgress ends start p known D L next rows := by
  let G := matchingCutInstance hn ends hEnds
  let a : FaceState := ⟨G,p,known⟩
  obtain ⟨x,hRun,hd,hKnown,hUnique,hLength,K,hDir⟩ := matching_classified_direction_machine_computes G known
  let b : FaceDirectionPacket := ⟨a,x⟩
  have hPrep := runs_faceDirectionPrepare a x hRun
  have hFlag := runs_classifiedFlag b
  by_cases he : x = 0
  · rw [decide_eq_true he] at hFlag
    obtain ⟨J,hJ,hAtom⟩ := matching_determined_point_is_integral ends hEnds p h.feasible h.unit known h.known (hUnique he)
    exact Or.inl ⟨J,hJ,hAtom,WeightedECSS.Machine.runs_compose _ _ _ _ _ hPrep
      (WeightedECSS.Machine.runs_chooseQuery _ _ _ hFlag
        (fun _ => WeightedECSS.Machine.runs_takeFramePayload b.classifiedWord a.word) (by simp))⟩
  · rw [decide_eq_false he] at hFlag
    have hLen := (Nat.add_le_add_right hLength 5).trans hBound
    obtain ⟨next,rows,hFollow,hProgress⟩ := runs_faceFollow hn hEven ends hEnds start p known x h he hd hKnown D K L hLen hGrid hDir
    exact Or.inr ⟨next,rows,WeightedECSS.Machine.runs_compose _ _ _ _ _ hPrep
      (WeightedECSS.Machine.runs_chooseQuery _ _ _ hFlag (by simp) (fun _ => hFollow)),hProgress⟩

end WeightedECSS.ExactLP
