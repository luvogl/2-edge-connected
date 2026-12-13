module

public import Solution.Ascending.PassBounds
public import Solution.Ascending.ResetEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Conditional
import Solution.Machines.UnaryPolynomial
import Solution.Machines.WordFolds
import Solution.Machines.FrameOperations
import Solution.Machines.Composition
import Mathlib.Tactic

/-! Iterate the band machine over the chosen grid. Once a row is found,
the remaining iterations preserve it. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph Climb

@[expose] def AscendingInput.job (x : AscendingInput) : Word :=
  frameWord (frameWord x.word x.context) (List.replicate (passPadding.eval (graphWord x.G).length) true)

theorem AscendingInput.job_length (x : AscendingInput) :
    passPadding.eval (graphWord x.G).length ≤ x.job.length := by
  simp only [AscendingInput.job,frameWord_length,List.length_replicate]
  omega

private def PrefixInput.loopInput (d : PrefixInput) : Word := frameWord (true :: d.payload) d.x.job

private def readAlive : WordQuery PrefixInput.loopInput PrefixInput.word :=
  let raw := WordQuery.id PrefixInput.loopInput
  let state := raw.left.mapOutput Machine.dropBit (fun d => Machine.runs_dropBit true d.payload)
  raw.right.left.right.pair state

private def resetInput (d : PrefixInput) : PrefixInput :=
  {d with t := d.updated, plan := d.updated_plan, hist := d.updated_prefix}

private def advanceInput : WordQuery PrefixInput.loopInput
    (fun d => frameWord d.x.word (resetInput d).word) :=
  ((WordQuery.id PrefixInput.loopInput).right.left.left.pair (readAlive.pipe resetPrefix)).castOutput fun _ => rfl

private def passStep (purchase : Machine) : Machine :=
  let test := Machine.keepFrameContext.compose Machine.firstBit
  let step := advanceInput.machine.compose (purchase.compose advanceReply)
  test.chooseQuery step Machine.keepFrameContext

private theorem passStep_alive {P : Machine}
    (hp : ∀ d : ActiveBand, ∃ b : BandReplies, b.band = d ∧ P.runs d.jobWord b.word)
    (d : PrefixInput) (hi : d.i < d.x.p.count) :
    (∃ T w, d.x.G.hist d.x.d d.x.p T ∧ d.x.G.violates T d.x.climb.x w ∧
      (passStep P).runs d.loopInput (false :: w)) ∨
    ∃ e : PrefixInput, e.x = d.x ∧ e.i = d.i+1 ∧ e.t.residue = d.t.residue ∧
      (passStep P).runs d.loopInput (true :: e.payload) := by
  let a : ActiveBand := ⟨resetInput d,d.updated_ready hi⟩
  obtain ⟨b,hb,hRun⟩ := hp a
  have hInput := advanceInput.runs d
  have hFirst := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (true :: d.payload) d.x.job)
    (Machine.runs_firstBit true d.payload)
  rcases advance_reply b with ⟨T,w,hHist,hViol,hReply⟩ | ⟨s,hs,hReply⟩
  · have hField : b.band.x = d.x := congrArg ActiveBand.x hb
    have hCert : ∃ T : Terminal d.x.G, d.x.G.hist d.x.d d.x.p T ∧ d.x.G.violates T d.x.climb.x w := by
      have he : ∃ T : Terminal b.band.x.G, b.band.x.G.hist b.band.x.d b.band.x.p T ∧
          b.band.x.G.violates T b.band.x.climb.x w := ⟨T,hHist,hViol⟩
      rwa [hField] at he
    obtain ⟨T,hHist,hViol⟩ := hCert
    refine Or.inl ⟨T,w,hHist,hViol,?_⟩
    exact Machine.runs_chooseQuery _ _ _ hFirst (fun _ => Machine.runs_compose _ _ _ _ _ hInput
      (Machine.runs_compose _ _ _ _ _ hRun hReply)) (fun h => by contradiction)
  · have hBand : s.band = a := (congrArg BandReplies.band hs).trans hb
    refine Or.inr ⟨s.nextPrefix,congrArg ActiveBand.x hBand,congrArg (fun y : ActiveBand => y.i+1) hBand,
      congrArg (fun y : ActiveBand => y.t.residue) hBand,?_⟩
    exact Machine.runs_chooseQuery _ _ _ hFirst (fun _ => Machine.runs_compose _ _ _ _ _ hInput
      (Machine.runs_compose _ _ _ _ _ hRun hReply)) (fun h => by contradiction)

private theorem passStep_stopped (P : Machine) (x : AscendingInput) (w : Word) :
    (passStep P).runs (frameWord (false :: w) x.job) (false :: w) := by
  have h := Machine.runs_keepFrameContext (false :: w) x.job
  have hTest := Machine.runs_compose _ _ _ _ _ h (Machine.runs_firstBit false w)
  exact Machine.runs_chooseQuery _ _ _ hTest (fun h => by contradiction) (fun _ => h)

private theorem stopped_fold (P : Machine) (x : AscendingInput) (w : Word) (k : ℕ) :
    InputBoundedWordFold (passStep P) (false :: w) (List.replicate k x.job) (false :: w) := by
  induction k with
  | zero => exact WordFoldTrace.nil _
  | succ k ih =>
    rw [List.replicate_succ]
    exact WordFoldTrace.cons (passStep_stopped P x w) (Nat.le_add_right _ _) ih

private theorem alive_fold {P : Machine}
    (hp : ∀ d : ActiveBand, ∃ b : BandReplies, b.band = d ∧ P.runs d.jobWord b.word)
    (x : AscendingInput) (k : ℕ) (d : PrefixInput) (hx : d.x = x) (hi : d.i+k ≤ x.p.count) :
    (∃ T w, x.G.hist x.d x.p T ∧ x.G.violates T x.climb.x w ∧
      InputBoundedWordFold (passStep P) (true :: d.payload) (List.replicate k x.job) (false :: w)) ∨
    ∃ e : PrefixInput, e.x = x ∧ e.i = d.i+k ∧ e.t.residue = d.t.residue ∧
      InputBoundedWordFold (passStep P) (true :: d.payload) (List.replicate k x.job) (true :: e.payload) := by
  induction k generalizing d with
  | zero => exact Or.inr ⟨d,hx,(Nat.add_zero _).symm,rfl,WordFoldTrace.nil _⟩
  | succ k ih =>
    subst x
    have h : d.i < d.x.p.count := by omega
    rcases passStep_alive hp d h with ⟨T,w,hT,hViol,hRun⟩ | ⟨e,he,hI,hr,hRun⟩
    · refine Or.inl ⟨T,w,hT,hViol,?_⟩
      rw [List.replicate_succ]
      have hSize := (violation_bound hT hViol).trans d.x.job_length
      exact WordFoldTrace.cons hRun (hSize.trans (Nat.le_add_left _ _)) (stopped_fold P d.x w k)
    · have hSize := e.payload_bound
      rw [he] at hSize
      have hFit := hSize.trans d.x.job_length
      have hNext : e.i+k ≤ d.x.p.count := by omega
      rcases ih e he hNext with ⟨T,w,hT,hViol,hLater⟩ | ⟨f,hX,hIndex,hRes,hLater⟩
      · refine Or.inl ⟨T,w,hT,hViol,?_⟩
        rw [List.replicate_succ]
        exact WordFoldTrace.cons hRun (hFit.trans (Nat.le_add_left _ _)) hLater
      · refine Or.inr ⟨f,hX,by omega,hRes.trans hr,?_⟩
        rw [List.replicate_succ]
        exact WordFoldTrace.cons hRun (hFit.trans (Nat.le_add_left _ _)) hLater

theorem run_pass : ∃ M : Machine, ∀ (d : PrefixInput), d.i = 0 →
    let input := frameWord (true :: d.payload) (wordBatch (List.replicate d.x.p.count d.x.job))
    (∃ T w, d.x.G.hist d.x.d d.x.p T ∧ d.x.G.violates T d.x.climb.x w ∧ M.runs input (false :: w)) ∨
    ∃ e : PrefixInput, e.x = d.x ∧ e.i = d.x.p.count ∧ e.t.residue = d.t.residue ∧
      M.runs input (true :: e.payload) := by
  obtain ⟨P,hP⟩ := purchase_replies
  refine ⟨Machine.foldWords (passStep P),fun d h0 => ?_⟩
  have h : d.i+d.x.p.count ≤ d.x.p.count := by rw [h0,zero_add]
  rcases alive_fold hP d.x d.x.p.count d rfl h with ⟨T,w,hT,hViol,hTrace⟩ | ⟨e,hX,hI,hRes,hTrace⟩
  · exact Or.inl ⟨T,w,hT,hViol,Machine.runs_foldWords_inputBounded _ _ _ _ hTrace⟩
  · exact Or.inr ⟨e,hX,by omega,hRes,Machine.runs_foldWords_inputBounded _ _ _ _ hTrace⟩

end WeightedECSS
