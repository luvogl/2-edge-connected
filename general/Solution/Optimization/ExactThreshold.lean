module

public import Solution.Optimization.DyadicMachine
public import Solution.Flow.FacePrecision
import all Solution.Optimization.ExactLP.Slack.BinaryLPObjectiveValue
import Solution.Optimization.ExactLPBridge
import Solution.Machines.Composition
import Solution.Machines.WordQueries
import Solution.Machines.UnaryArithmetic
import Solution.ThinSets.RatioPrecision
import Mathlib.Tactic

/-! Recover a nonnegative rational threshold from a Boolean comparison oracle and a bit bound. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

private structure ThresholdInput where
  n : ℕ
  data : Word

private def ThresholdInput.word (a : ThresholdInput) : Word :=
  frameWord (List.replicate a.n true) a.data

private def eps (n : ℕ) : ℚ := 1 / (2:ℚ)^n

private theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

private def inversePowerQuery {A : Type} {input : A → Word} {n : A → ℕ}
    (unary : WordQuery input (fun a => List.replicate (n a) true)) :
    WordQuery input (fun a => ratWord (eps (n a))) :=
  unary.mapOutput Machine.inversePowerOfTwo fun a => Machine.runs_inversePowerOfTwo (n a)

private def scaleInput (b : ℚ × ThresholdInput) : Word :=
  frameWord (ratWord b.1) (frameWord (ratWord (eps b.2.n)) b.2.data)

private def scaleOperands : WordQuery scaleInput
    (fun b => frameWord (ratWord (b.1 / eps b.2.n)) b.2.data) :=
  let raw := WordQuery.id scaleInput
  let div := (raw.left.pair raw.right.left).mapOutput Machine.divideRat
    (fun b => Machine.runs_divideRat b.1 (eps b.2.n) (eps_pos _).ne')
  div.pair raw.right.right

private def scaleQuery (probe : Machine) : Machine := scaleOperands.machine.compose probe

private theorem runs_scaleQuery (probe : Machine) (q : ℚ) (a : ThresholdInput) (answer : Bool)
    (h : probe.runs (frameWord (ratWord (q / eps a.n)) a.data) [answer]) :
    (scaleQuery probe).runs (frameWord (ratWord q) (frameWord (ratWord (eps a.n)) a.data)) [answer] := by
  exact Machine.runs_compose _ _ _ _ _ (scaleOperands.runs (q,a)) h

private def thresholdSteps (n : ℕ) : ℕ := 3*n+2

private def scaledInput : WordQuery ThresholdInput.word (fun a =>
    frameWord (List.replicate (thresholdSteps a.n) true) (frameWord (ratWord (eps a.n)) a.data)) :=
  let raw := WordQuery.id ThresholdInput.word
  let ticks := raw.left.mapOutput (Machine.unaryLengthAffine 3 2) fun a => by
    simpa only [List.length_replicate,Nat.mul_comm,thresholdSteps] using
      Machine.runs_unaryLengthAffine 3 2 (List.replicate a.n true)
  ticks.pair ((inversePowerQuery raw.left).pair raw.right)

private def undoScale (probe : Machine) : Machine :=
  let result := scaledInput.machine.compose (Machine.dyadicSearch (scaleQuery probe))
  (result.compose Machine.keepFrameContext).pairOutput
    (result.compose (Machine.takeFramePayload.compose Machine.keepFrameContext)) |>.compose Machine.divideRat

private theorem runs_undoScale (probe : Machine) (a : ThresholdInput) (t : ℚ)
    (hProbe : ∀ q : ℚ, probe.runs (frameWord (ratWord q) a.data) [decide (t < q)]) :
    (undoScale probe).runs a.word (ratWord ((DyadicInterval.search (t * eps a.n) (thresholdSteps a.n)).upper / eps a.n)) := by
  let upper := (DyadicInterval.search (t * eps a.n) (thresholdSteps a.n)).upper
  let packet := frameWord (ratWord (eps a.n)) a.data
  have hb (q : ℚ) : (scaleQuery probe).runs (frameWord (ratWord q) packet) [decide (t * eps a.n < q)] := by
    rw [← decide_eq_decide.mpr (lt_div_iff₀ (eps_pos a.n) : t < q / eps a.n ↔ t * eps a.n < q)]
    exact runs_scaleQuery probe q a _ (hProbe _)
  have hSearch := Machine.runs_compose _ _ _ _ _ (scaledInput.runs a)
    (Machine.runs_dyadicSearch (scaleQuery probe) packet (t * eps a.n) (thresholdSteps a.n) hb)
  have hUpper := Machine.runs_compose _ _ _ _ _ hSearch (Machine.runs_keepFrameContext (ratWord upper) packet)
  have hScale := Machine.runs_compose _ _ _ _ _ hSearch
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (ratWord upper) packet)
      (Machine.runs_keepFrameContext (ratWord (eps a.n)) a.data))
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ a.word _ _ hUpper hScale)
    (Machine.runs_divideRat upper (eps a.n) (eps_pos _).ne')

private def bracketWidth (n : ℕ) : ℚ := eps (2*n+1)

private def makeBracket (probe : Machine) : Machine :=
  let width := Machine.keepFrameContext.compose ((Machine.unaryLengthAffine 2 1).compose Machine.inversePowerOfTwo)
  let hi := undoScale probe
  ((hi.pairOutput width).compose Machine.subtractRat).pairOutput hi

private theorem runs_makeBracket (probe : Machine) (a : ThresholdInput) (t : ℚ)
    (hProbe : ∀ q : ℚ, probe.runs (frameWord (ratWord q) a.data) [decide (t < q)]) :
    let hi := (DyadicInterval.search (t * eps a.n) (thresholdSteps a.n)).upper / eps a.n
    (makeBracket probe).runs a.word (frameWord (ratWord (hi-bracketWidth a.n)) (ratWord hi)) := by
  let hi := (DyadicInterval.search (t * eps a.n) (thresholdSteps a.n)).upper / eps a.n
  have hBits := Machine.runs_unaryLengthAffine 2 1 (List.replicate a.n true)
  simp only [List.length_replicate,Nat.mul_comm a.n 2] at hBits
  have hWidth := Machine.runs_compose _ _ _ _ _
    (Machine.runs_keepFrameContext (List.replicate a.n true) a.data)
    (Machine.runs_compose _ _ _ _ _ hBits (Machine.runs_inversePowerOfTwo (2*a.n+1)))
  have hHi := runs_undoScale probe a t hProbe
  exact Machine.runs_pairOutput _ _ a.word _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ a.word _ _ hHi hWidth)
      (Machine.runs_subtractRat hi (bracketWidth a.n))) hHi

def Machine.exactThreshold (probe : Machine) : Machine :=
  (makeBracket probe).compose ExactLP.binarySignedIntervalRecoverMachine.toMachine

private theorem bracket_width_eq (n : ℕ) : (2:ℚ) / 2^thresholdSteps n = bracketWidth n * eps n := by
  unfold thresholdSteps bracketWidth eps
  rw [show 3*n+2 = (2*n+1)+n+1 by omega,pow_succ,pow_add]
  field_simp

theorem Machine.runs_exactThreshold (probe : Machine) (w : Word) (t : ℚ) (n : ℕ)
    (ht : 0 ≤ t) (hnum : t.num.natAbs ≤ 2^n) (hden : t.den ≤ 2^n)
    (hProbe : ∀ q : ℚ, probe.runs (frameWord (ratWord q) w) [decide (t < q)]) :
    (Machine.exactThreshold probe).runs (frameWord (List.replicate n true) w) (ratWord t) := by
  let x := t * eps n
  let hi := (DyadicInterval.search x (thresholdSteps n)).upper / eps n
  let lo := hi - bracketWidth n
  have hBound : t ≤ (2:ℚ)^n := by
    have hc : (t.num : ℚ) ≤ (2:ℚ)^n := by
      exact_mod_cast (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr ht) ▸ (Int.ofNat_le.mpr hnum))
    have hOne : (1:ℚ) ≤ t.den := by exact_mod_cast t.pos
    calc
      t = (t.num:ℚ)/t.den := t.num_div_den.symm
      _ ≤ (2:ℚ)^n := (div_le_iff₀ (by exact_mod_cast t.pos)).mpr
        (hc.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne (show (0:ℚ) ≤ 2^n by positivity)))
  have hX : 0 ≤ x ∧ x < 2 := by
    refine ⟨mul_nonneg ht (eps_pos n).le,?_⟩
    change t * (1/(2:ℚ)^n) < 2
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one_of_le₀ hBound (by positivity)).trans_lt (by norm_num)
  obtain ⟨hUpper,hWidth⟩ := DyadicInterval.search_upper x hX (thresholdSteps n)
  have hh : t ≤ hi := (le_div_iff₀ (eps_pos n)).mpr hUpper.le
  have hl : lo ≤ t := by
    rw [bracket_width_eq] at hWidth
    have h := (div_le_iff₀ (eps_pos n)).mpr (by rwa [add_mul] : (DyadicInterval.search x (thresholdSteps n)).upper ≤
      (t+bracketWidth n)*eps n)
    exact sub_le_iff_le_add.mpr h
  have hGap : hi-lo < 1 / (((2^n : ℕ) : ℚ)^2) := by
    change hi-(hi-bracketWidth n) < _
    rw [sub_sub_cancel,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
    unfold bracketWidth eps
    rw [show n*2 = 2*n by omega,pow_succ]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith only [show (0:ℚ) < 2^(2*n) by positivity])
  have hUnique (q : ℚ) (hq : q.den ≤ 2^n) (hLo : lo ≤ q) (hHi : q ≤ hi) : q = t := by
    rcases lt_trichotomy q t with h | h | h
    · exact False.elim (not_lt_of_ge (rational_gap hq hden h) ((sub_le_sub hh hLo).trans_lt hGap))
    · exact h
    · exact False.elim (not_lt_of_ge (rational_gap hden hq h) ((sub_le_sub hHi hl).trans_lt hGap))
  have hRun := ExactLP.binarySignedIntervalRecoverMachine.runs_toMachine
    (ExactLP.binary_signed_interval_recover_machine_computes lo hi t (2^n) hl hh hden hUnique)
  simp only [ExactLP.ratWord_eq] at hRun
  exact Machine.runs_compose _ _ _ _ _ (runs_makeBracket probe ⟨n,w⟩ t hProbe) hRun

end WeightedECSS
