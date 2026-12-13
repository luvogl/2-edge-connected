module

public import Solution.Matching.PeelTick
import all Solution.Matching.PeelTick
import all Solution.Matching.VertexBounds
import all Solution.Matching.VertexFace
import all Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionBounds
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeelBounds
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualFeasibility
import all Solution.Optimization.ExactLP.WordEncoding
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryPolynomial
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Output a polynomial-size mixture of perfect matchings with exact residual marginals. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS
open Finset
open Polynomial

namespace WeightedECSS.ExactLP

private def peelWalkSteps : Polynomial ℕ := X+2
private def peelWalkGrid : Polynomial ℕ := X+(X+1)*peelWalkSteps
private def peelWalkRational : Polynomial ℕ := 4*peelWalkGrid+7
private def peelWalkPad : Polynomial ℕ := 2*(2*X+2+(X+2)*peelWalkRational)+1 + (2*(X+peelWalkRational)+1)
private def peelPad (l : ℕ) : Word := List.replicate (peelWalkPad.eval l) true

private def peelWalkState (G : Instance) (p : Option (Fin G.m) → ℚ) (acc : Word) : Word :=
  frameWord (matchingResidualInputWord G p) acc

private def peelAdvance : WeightedECSS.Machine :=
  let peel := WeightedECSS.Machine.keepFrameContext.compose positivePeelMachine
  let next := peel.compose WeightedECSS.Machine.keepFrameContext
  let item := peel.compose WeightedECSS.Machine.takeFramePayload
  let acc := WeightedECSS.Machine.takeFramePayload.concatOutput item
  next.pairOutput acc

private def peelJob : WeightedECSS.Machine :=
  let mass := WeightedECSS.Machine.keepFrameContext.compose matchingResidualPositiveMassMachine.toMachine
  WeightedECSS.Machine.keepFrameContext.compose
    (mass.chooseQuery peelAdvance WeightedECSS.Machine.identityWord)

private theorem runs_peelJob_zero (G : Instance) (p : Option (Fin G.m) → ℚ) (acc pad : Word) (hm : p none = 0) :
    peelJob.runs (frameWord (peelWalkState G p acc) pad) (peelWalkState G p acc) := by
  let w := matchingResidualInputWord G p
  let state := peelWalkState G p acc
  have hMass := matchingResidualPositiveMassMachine.runs_toMachine (matching_residual_positive_mass_machine_computes G p)
  rw [decide_eq_false (by rw [hm]; exact lt_irrefl _)] at hMass
  have hFlag := WeightedECSS.Machine.runs_compose _ _ _ _ _ (WeightedECSS.Machine.runs_keepFrameContext w acc) hMass
  exact WeightedECSS.Machine.runs_compose _ _ _ _ _ (WeightedECSS.Machine.runs_keepFrameContext state pad)
    (WeightedECSS.Machine.runs_chooseQuery _ _ _ hFlag (by simp) (fun _ => WeightedECSS.Machine.runs_identityWord state))

set_option maxHeartbeats 850000 in
private theorem runs_peelJob_positive {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n) (ends : Fin m → Fin n × Fin n)
    (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (p : Option (Fin m) → ℚ) (hp : ScaledPerfectMatching ends p) (hMass : 0 < p none) (acc pad : Word) :
    let G := matchingCutInstance hn ends hEnds
    ∃ (J : Finset (Fin m)) (t : ℚ), MatchingPeelStep ends p J t ∧
      peelJob.runs (frameWord (peelWalkState G p acc) pad)
        (peelWalkState G (p-t • matchingResidualAtom J) (acc ++ WeightedECSS.batchEntryWord (peelItemWord (J,t)))) := by
  let G := matchingCutInstance hn ends hEnds
  let w := matchingResidualInputWord G p
  let state := peelWalkState G p acc
  obtain ⟨J,t,hStep,hRun⟩ := runs_positivePeelMachine hn hEven ends hEnds p hp hMass
  let next := matchingResidualInputWord G (p-t • matchingResidualAtom J)
  let item := WeightedECSS.batchEntryWord (peelItemWord (J,t))
  have hCut := WeightedECSS.Machine.runs_keepFrameContext w acc
  have hFlag := WeightedECSS.Machine.runs_compose _ _ _ _ _ hCut
    (matchingResidualPositiveMassMachine.runs_toMachine (matching_residual_positive_mass_machine_computes G p))
  rw [decide_eq_true hMass] at hFlag
  have hPeel := WeightedECSS.Machine.runs_compose _ _ _ _ _ hCut hRun
  have hNext := WeightedECSS.Machine.runs_compose _ _ _ _ _ hPeel (WeightedECSS.Machine.runs_keepFrameContext next item)
  have hItem := WeightedECSS.Machine.runs_compose _ _ _ _ _ hPeel (WeightedECSS.Machine.runs_takeFramePayload next item)
  have hAdvance := WeightedECSS.Machine.runs_pairOutput _ _ state _ _ hNext
    (WeightedECSS.Machine.runs_concatOutput _ _ state _ _ (WeightedECSS.Machine.runs_takeFramePayload w acc) hItem)
  exact ⟨J,t,hStep,WeightedECSS.Machine.runs_compose _ _ _ _ _ (WeightedECSS.Machine.runs_keepFrameContext state pad)
    (WeightedECSS.Machine.runs_chooseQuery _ _ _ hFlag (fun _ => hAdvance) (by simp))⟩

private theorem peel_zero_fold (G : Instance) (p : Option (Fin G.m) → ℚ) (acc : Word) (l k : ℕ)
    (hp : p none = 0) :
    InputBoundedWordFold peelJob (peelWalkState G p acc) (List.replicate k (peelPad l)) (peelWalkState G p acc) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    rw [List.replicate_succ]
    exact .cons (runs_peelJob_zero G p acc (peelPad l) hp) (Nat.le_add_right _ _) ih

private theorem peel_walk_pad_bound (G : Instance) (p : Option (Fin G.m) → ℚ)
    (l D : ℕ) (hg : (graphWord G).length ≤ l) (hm : G.m ≤ l)
    (hD : 0 < D) (hB : D ≤ 2^peelWalkGrid.eval l) (hGrid : ∀ i, OnRationalGrid D (p i))
    (hFeas : ScaledPerfectMatching G.link p) (hMass : p none ≤ 1) (J : Finset (Fin G.m)) (t : ℚ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ht : OnRationalGrid D t) (acc : Word) :
    (peelWalkState G p (acc ++ WeightedECSS.batchEntryWord (peelItemWord (J,t)))).length ≤
      acc.length + (peelPad l).length := by
  have hr := grid_residual_word_length G p l D (peelWalkGrid.eval l) hg hm hD hB hGrid hFeas hMass
  have ht' := rational_grid_word_length D (peelWalkGrid.eval l) hD hB t ht ht0 ht1
  rw [ratWord_eq] at ht'
  simp only [peelWalkState,frameWord_length,List.length_append,WeightedECSS.batch_entry_word_length,peelItemWord,
    WeightedECSS.setWord,List.length_ofFn,peelPad,List.length_replicate,peelWalkPad,peelWalkRational,
    eval_add,eval_mul,eval_X,eval_ofNat,eval_one]
  omega

set_option maxHeartbeats 1800000 in
private theorem peel_walk_trace {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n) (ends : Fin m → Fin n × Fin n)
    (hEnds : ∀ e, (ends e).1 ≠ (ends e).2) (l : ℕ) (hmL : m ≤ l)
    (hgL : (graphWord (matchingCutInstance hn ends hEnds)).length ≤ l)
    (remaining : ℕ) (p : Option (Fin m) → ℚ) (hp : ScaledPerfectMatching ends p) (hUnit : p none ≤ 1)
    (acc : Word) (D : ℕ) (hD : 0 < D) (hGrid : ∀ i, OnRationalGrid D (p i))
    (hRank : matchingPeelDimension ends p < remaining)
    (hRemain : remaining ≤ peelWalkSteps.eval l)
    (hB : D ≤ 2^(l+(l+1)*(peelWalkSteps.eval l-remaining))) :
    let G := matchingCutInstance hn ends hEnds
    ∃ entries : List (Finset (Fin m) × ℚ), MatchingPeelTrace ends p entries ∧
      InputBoundedWordFold peelJob (peelWalkState G p acc) (List.replicate remaining (peelPad l))
        (peelWalkState G 0 (acc ++ WeightedECSS.wordBatch (entries.map peelItemWord))) := by
  let G := matchingCutInstance hn ends hEnds
  let N := peelWalkSteps.eval l
  induction remaining generalizing p acc D with
  | zero => omega
  | succ k ih =>
    by_cases h0 : p none = 0
    · have hp0 := scaled_perfect_matching_zero_of_mass_zero ends hEnds p hp h0
      subst p
      refine ⟨[],.done,?_⟩
      simpa only [List.map_nil,WeightedECSS.wordBatch,List.flatMap_nil,List.append_nil] using
        (peel_zero_fold G 0 acc l (k+1) rfl)
    · have hPos : 0 < p none := lt_of_le_of_ne (hp.nonneg none) (Ne.symm h0)
      obtain ⟨J,t,hStep,hRun⟩ := runs_peelJob_positive hn hEven ends hEnds p hp hPos acc (peelPad l)
      let next := p-t • matchingResidualAtom J
      let item := WeightedECSS.batchEntryWord (peelItemWord (J,t))
      have hFeas : ScaledPerfectMatching ends next := (hStep.maximal t).mpr le_rfl
      have hMass : next none ≤ 1 := by
        change p none-t*1 ≤ 1
        linarith [hStep.positive]
      obtain ⟨b,hb,hbSmall,ht,hNew⟩ := matching_peel_step_on_grid hStep D hGrid
      have hbB : b ≤ 2^(l+1) := by
        rw [Fintype.card_fin] at hbSmall
        exact hbSmall.trans ((Nat.add_le_add_right hmL 1).trans Nat.lt_two_pow_self.le)
      have hBD : D*b ≤ 2^(l+(l+1)*(N-k)) := by
        apply (Nat.mul_le_mul hB hbB).trans
        rw [← pow_add]
        have hN : N-k = N-(k+1)+1 := by dsimp [N]; omega
        rw [hN,Nat.mul_add,Nat.mul_one,← Nat.add_assoc]
        apply Nat.pow_le_pow_right (by decide)
        change l + (l+1)*(N-(k+1)) + l + 1 ≤ l + ((l+1)*(N-(k+1))+(l+1))
        omega
      have hBig : D*b ≤ 2^peelWalkGrid.eval l := by
        simp only [peelWalkGrid,eval_add,eval_mul,eval_X,eval_one]
        exact hBD.trans (Nat.pow_le_pow_right (by decide)
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _))
      have hWidth := peel_walk_pad_bound G next l (D*b) hgL hmL (Nat.mul_pos hD hb) hBig hNew hFeas hMass J t
        hStep.positive.le ((matching_peel_step_mass_le hStep).trans hUnit) ht acc
      have hWidth' : (peelWalkState G next (acc++item)).length ≤ (peelWalkState G p acc).length+(peelPad l).length :=
        hWidth.trans (Nat.add_le_add_right (by simp only [peelWalkState,frameWord_length]; omega) _)
      obtain ⟨tail,hTail,hFold⟩ := ih next hFeas hMass (acc++item) (D*b) (Nat.mul_pos hD hb) hNew
        (by have he := hStep.progress; change matchingPeelDimension ends next < _ at he; omega)
        (by omega) hBD
      refine ⟨(J,t)::tail,.peel hStep hTail,?_⟩
      rw [List.replicate_succ]
      simp only [WeightedECSS.wordBatch,List.map_cons,List.flatMap_cons,← List.append_assoc] at hFold ⊢
      exact .cons hRun hWidth' hFold

private def peelWalkPrepare : WeightedECSS.Machine :=
  let initial := WeightedECSS.Machine.identityWord.pairOutput (WeightedECSS.Machine.constantWord [])
  let pad := (WeightedECSS.Machine.unaryPolynomial peelWalkPad).compose WeightedECSS.Machine.frameEntry
  let jobs := ((WeightedECSS.Machine.unaryPolynomial peelWalkSteps).pairOutput pad).compose WeightedECSS.Machine.repeatWord
  initial.pairOutput jobs

private theorem runs_peelWalkPrepare (w : Word) :
    peelWalkPrepare.runs w (frameWord (frameWord w []) (WeightedECSS.wordBatch
      (List.replicate (peelWalkSteps.eval w.length) (peelPad w.length)))) := by
  let pad := peelPad w.length
  let k := peelWalkSteps.eval w.length
  have hPad := WeightedECSS.Machine.runs_compose _ _ _ _ _
    (WeightedECSS.Machine.runs_unaryPolynomial peelWalkPad w) (WeightedECSS.Machine.runs_frameEntry pad)
  have hPad' : ((WeightedECSS.Machine.unaryPolynomial peelWalkPad).compose WeightedECSS.Machine.frameEntry).runs
      w (WeightedECSS.batchEntryWord pad) := by simpa only [frameWord,WeightedECSS.batchEntryWord,List.append_nil] using hPad
  have he : (List.replicate k (WeightedECSS.batchEntryWord pad)).flatten =
      WeightedECSS.wordBatch (List.replicate k pad) := by simp only [WeightedECSS.wordBatch,List.flatMap_def,List.map_replicate]
  have hJobs := WeightedECSS.Machine.runs_repeatWord k (WeightedECSS.batchEntryWord pad)
  rw [he] at hJobs
  exact WeightedECSS.Machine.runs_pairOutput _ _ w _ _
    (WeightedECSS.Machine.runs_pairOutput _ _ w _ _
      (WeightedECSS.Machine.runs_identityWord w) (WeightedECSS.Machine.runs_constantWord w []))
    (WeightedECSS.Machine.runs_compose _ _ _ _ _ (WeightedECSS.Machine.runs_pairOutput _ _ w _ _
      (WeightedECSS.Machine.runs_unaryPolynomial peelWalkSteps w) hPad') hJobs)

private def perfectMatchingMixture : WeightedECSS.Machine :=
  peelWalkPrepare.compose ((WeightedECSS.Machine.foldWords peelJob).compose WeightedECSS.Machine.takeFramePayload)

set_option maxHeartbeats 1100000 in
private theorem runs_perfectMatchingMixture {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n)
    (ends : Fin m → Fin n × Fin n) (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (p : Option (Fin m) → ℚ) (hp : ScaledPerfectMatching ends p) (hUnit : p none = 1) :
    let G := matchingCutInstance hn ends hEnds
    ∃ entries : List (Finset (Fin m) × ℚ), MatchingPeelTrace ends p entries ∧
      perfectMatchingMixture.runs (matchingResidualInputWord G p) (WeightedECSS.wordBatch (entries.map peelItemWord)) := by
  let G := matchingCutInstance hn ends hEnds
  let w := matchingResidualInputWord G p
  let l := w.length
  let N := peelWalkSteps.eval l
  obtain ⟨_,hmL,hgL,hRats⟩ := residual_packet_sizes G p
  change m ≤ l at hmL
  obtain ⟨D,hD⟩ := matching_direction_grid_of_wire_length p l hRats
  have hRank : matchingPeelDimension ends p < N := by
    have hr := matching_peel_dimension_le ends p
    rw [Fintype.card_fin] at hr
    change matchingPeelDimension ends p < peelWalkSteps.eval l
    simp only [peelWalkSteps,eval_add,eval_X,eval_ofNat]
    omega
  have hDSize : D ≤ 2^(l+(l+1)*(peelWalkSteps.eval l-N)) := by
    simpa only [N,Nat.sub_self,Nat.mul_zero,add_zero] using hD.denominator
  obtain ⟨entries,hTrace,hFold⟩ := peel_walk_trace hn hEven ends hEnds l hmL hgL N p hp hUnit.le [] D hD.positive hD.grid
    hRank le_rfl hDSize
  simp only [List.nil_append] at hFold
  have hRun := WeightedECSS.Machine.runs_foldWords_inputBounded peelJob _ _ _ hFold
  exact ⟨entries,hTrace,WeightedECSS.Machine.runs_compose _ _ _ _ _ (runs_peelWalkPrepare w)
    (WeightedECSS.Machine.runs_compose _ _ _ _ _ hRun
      (WeightedECSS.Machine.runs_takeFramePayload (matchingResidualInputWord G 0) _))⟩

end WeightedECSS.ExactLP
