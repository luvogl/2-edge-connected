module

public import Solution.Surplus.JoinDecision
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphValues
import Solution.Machines.NaturalQueries
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms

/-! Exact budget feasibility for an integral, polynomially bounded join cost. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.JoinBudget

open Graph

@[expose] def word (a : JoinBudget) : Word :=
  frameWord a.graph.word (frameWord (setWord a.enabled) (frameWord (setWord a.terminals) (ratWord a.threshold)))

private def width : WordQuery word (fun a => List.replicate a.G.m true) :=
  (WordQuery.id word).left.pipe (JoinGraph.edgeWidth.reindex JoinBudget.graph)

private def sizePlus : WordQuery word (fun a => List.replicate (a.G.m+1) true) :=
  width.unaryAdd (n := fun _ => 1) (WordQuery.const word [true])

private def mulWidth {p q : JoinBudget → ℕ} (x : WordQuery word (fun a => List.replicate (p a) true))
    (y : WordQuery word (fun a => List.replicate (q a) true)) : WordQuery word (fun a => List.replicate (p a*q a) true) :=
  (x.pair y).mapOutput Machine.repeatWord fun a => Machine.runs_multiplyUnary (p a) (q a)

private def cubeWidth {p : JoinBudget → ℕ} (x : WordQuery word (fun a => List.replicate (p a) true)) :
    WordQuery word (fun a => List.replicate ((p a)^3) true) :=
  (mulWidth (mulWidth x x) x).castOutput fun _ => by simp only [pow_succ,pow_zero,one_mul]

private def capWidth : WordQuery word (fun a => List.replicate (joinCap a.G.m) true) :=
  mulWidth (mulWidth (p := fun _ => 4) (WordQuery.const word [true,true,true,true]) sizePlus) sizePlus

private def stepQuery : WordQuery word (fun a => ratWord (joinStep a.G.m)) :=
  let c := capWidth.natValue.ratNaturals
  let m := sizePlus.natValue.ratNaturals
  let twentyFour := WordQuery.const word (ratWord 24)
  let den := ((twentyFour.mulRat c).mulRat m).mulRat c
  ((WordQuery.const word (ratWord 1)).pair den).mapOutput Machine.divideRat fun a => by
    have hc : (0 : ℚ) < joinCap a.G.m := by exact_mod_cast joinCap_pos a.G.m
    have h : ((24 : ℚ)*(joinCap a.G.m : ℚ)*((a.G.m+1 : ℕ) : ℚ)*(joinCap a.G.m : ℚ)) ≠ 0 :=
      (by positivity : (0 : ℚ) < _).ne'
    simpa only [joinStep,joinRadius,div_div] using Machine.runs_divideRat 1 _ h

private def roundData (a : JoinBudget) : Word :=
  frameWord (List.replicate (6*a.G.m) true) (frameWord a.word
    (frameWord (ratWord (joinStep a.G.m)) (vectorWord a.G.c)))

private def dataQuery : WordQuery word roundData :=
  let padding := width.mapOutput (Machine.unaryLengthAffine 6 0) fun a => by
    simpa only [List.length_replicate,Nat.add_zero,Nat.mul_comm] using Machine.runs_unaryLengthAffine 6 0 (List.replicate a.G.m true)
  let prices := (WordQuery.id word).left.mapOutput Machine.graphPriceVector fun a => by
    simpa only [JoinGraph.word,List.append_nil] using Machine.runs_graphPriceVector a.G []
  padding.pair ((WordQuery.id word).pair (stepQuery.pair prices))

private def activeWord (x : (a : JoinBudget) × SearchCounters a.G) : Word :=
  frameWord (false :: x.2.word) (roundData x.1)

private def activeCounters : WordQuery activeWord (fun x => x.2.word) :=
  (WordQuery.id activeWord).left.mapOutput Machine.dropBit fun x => Machine.runs_dropBit false x.2.word

private def decisionInput : WordQuery activeWord (fun x => (Job.mk x.1 (x.2.point (joinStep x.1.G.m))).word) :=
  let f := WordQuery.id activeWord
  let data := f.right.right
  let raw := data.left
  let guide := (data.right.left.pair (data.right.right.pair activeCounters)).mapOutput SearchCounters.Machine.searchGuide
    (fun x => SearchCounters.Machine.runs_searchPoint x.2 (joinStep x.1.G.m))
  (raw.left.pair (raw.right.left.pair (raw.right.right.left.pair guide))).pair raw.right.right.right

private def afterDecision : Machine :=
  let answer := Machine.keepFrameContext
  let arg := Machine.takeFramePayload
  let counters := arg.compose activeCounters.machine
  let mask := answer.compose Machine.dropBit
  let advance := ((counters.pairOutput mask).compose SearchCounters.Machine.updateSearchCounters)
  (answer.compose Machine.firstBit).chooseQuery answer ((Machine.constantWord [false]).concatOutput advance)

private def tick : Machine :=
  let state := Machine.keepFrameContext
  let next := (decisionInput.machine.compose Job.decideRegion).pairOutput Machine.identityWord
  (state.compose Machine.firstBit).chooseQuery state (next.compose afterDecision)

private lemma runs_tick_finished (a : JoinBudget) : tick.runs (frameWord [true] (roundData a)) [true] := by
  have h := Machine.runs_keepFrameContext [true] (roundData a)
  exact Machine.runs_chooseQuery _ _ _ (Machine.runs_compose _ _ _ _ _ h (Machine.runs_firstBit true [])) (fun _ => h) (by simp)

private lemma runs_tick_active (a : JoinBudget) (c : SearchCounters a.G) {w : Word}
    (h : Job.decideRegion.runs (Job.mk a (c.point (joinStep a.G.m))).word w)
    {r : Word} (hr : afterDecision.runs (frameWord w (activeWord ⟨a,c⟩)) r) :
    tick.runs (activeWord ⟨a,c⟩) r := by
  have hRead := Machine.runs_keepFrameContext (false :: c.word) (roundData a)
  have hTick := Machine.runs_compose _ _ _ _ _ (decisionInput.runs ⟨a,c⟩) h
  have hArg := Machine.runs_pairOutput _ _ _ _ _ hTick (Machine.runs_identityWord (activeWord ⟨a,c⟩))
  exact Machine.runs_chooseQuery _ _ _ (Machine.runs_compose _ _ _ _ _ hRead (Machine.runs_firstBit false c.word))
    (by simp) (fun _ => Machine.runs_compose _ _ _ _ _ hArg hr)

private lemma runs_tick_accepts (a : JoinBudget) (c : SearchCounters a.G)
    (h : Job.decideRegion.runs (Job.mk a (c.point (joinStep a.G.m))).word [true]) :
    tick.runs (activeWord ⟨a,c⟩) [true] := by
  have hRead := Machine.runs_keepFrameContext [true] (activeWord ⟨a,c⟩)
  exact runs_tick_active a c h (Machine.runs_chooseQuery _ _ _
    (Machine.runs_compose _ _ _ _ _ hRead (Machine.runs_firstBit true [])) (fun _ => hRead) (by simp))

private lemma runs_tick_corrects (a : JoinBudget) (c : SearchCounters a.G) (d : Correction a.G)
    (h : Job.decideRegion.runs (Job.mk a (c.point (joinStep a.G.m))).word (false :: d.word)) :
    tick.runs (activeWord ⟨a,c⟩) (false :: (c.advance d).word) := by
  let old := activeWord ⟨a,c⟩
  let input := frameWord (false :: d.word) old
  have hd := Machine.runs_keepFrameContext (false :: d.word) old
  have hc := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (false :: d.word) old)
    (activeCounters.runs ⟨a,c⟩)
  have HM := Machine.runs_pairOutput _ _ input _ _ hc (Machine.runs_compose _ _ _ _ _ hd (Machine.runs_dropBit false d.word))
  exact runs_tick_active a c h (Machine.runs_chooseQuery _ _ _
    (Machine.runs_compose _ _ _ _ _ hd (Machine.runs_firstBit false d.word)) (by simp) (fun _ =>
      Machine.runs_concatOutput _ _ input _ _ (Machine.runs_constantWord input [false])
        (Machine.runs_compose _ _ _ _ _ HM (SearchCounters.Machine.runs_updateSearchCounters c d))))

private def tickState (a : JoinBudget) : Option (SearchCounters a.G) → Word
  | none => [true]
  | some c => false :: c.word

private def tickProgress (a : JoinBudget) (n : ℕ) (c : SearchCounters a.G) : Option (SearchCounters a.G) → Prop
  | none => a.existsJoin
  | some d => ∀ w : Point a.G, (∀ y : Point a.G, (∀ i, |y i-w i| ≤ (joinRadius a.G.m : ℝ)) → a.region y) →
    squaredDistance (realPoint (d.point (joinStep a.G.m))) w + (n : ℝ)*((joinRadius a.G.m : ℝ)^2 / joinCap a.G.m) ≤
      squaredDistance (realPoint (c.point (joinStep a.G.m))) w

private lemma finished_trace (a : JoinBudget) (n : ℕ) :
    InputBoundedWordFold tick [true] (List.replicate n (roundData a)) [true] := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons (runs_tick_finished a) (Nat.le_add_right _ _) ih

private lemma trace (a : JoinBudget) (hT : Even a.terminals.card) (n : ℕ) (c : SearchCounters a.G) :
    ∃ t, tickProgress a n c t ∧
      InputBoundedWordFold tick (false :: c.word) (List.replicate n (roundData a)) (tickState a t) := by
  induction n generalizing c with
  | zero => exact ⟨some c,fun _ _ => by simp,.nil _⟩
  | succ n ih =>
    let step := joinStep a.G.m
    rcases Job.runs_decideRegion ⟨a,c.point step⟩ hT with ⟨hValid,hRun⟩ | ⟨d,hd,hSep,hRun⟩
    · refine ⟨none,a.existsJoin_of_region _ hValid,?_⟩
      rw [List.replicate_succ]
      exact .cons (runs_tick_accepts a c hRun) (by simp only [List.length_cons,List.length_nil]; omega) (finished_trace a n)
    · obtain ⟨t,hProgress,hTrace⟩ := ih (c.advance d)
      refine ⟨t,?_,?_⟩
      · cases t with
        | none => exact hProgress
        | some final =>
          intro w hBox
          have hcap : (0 : ℝ) < joinCap a.G.m := by exact_mod_cast joinCap_pos a.G.m
          have hd' (i : E a.G) : |d.normal i| ≤ (joinCap a.G.m : ℝ) := by
            have h := (hd i).1
            simpa only [Rat.cast_natCast] using h
          have hSome : ∃ i, 1 ≤ |d.normal i| := by
            by_contra! h
            have hz (i : E a.G) : d.normal i = 0 := (hd i).2.resolve_right (not_le_of_gt (h i))
            have hh := hSep w (hBox w (fun i => by simp [(joinRadius_pos a.G.m).le]))
            simp only [hz,zero_mul,sum_const_zero,lt_irrefl] at hh
          have hSep' : separatesBox (realPoint (c.point step)) d.normal w (joinRadius a.G.m) := by
            intro y hy
            exact (hSep y (hBox y hy)).le
          have hDrop := squaredDistance_step _ _ _ (joinRadius_pos a.G.m) hcap hd' hSome hSep'
          have hEq : realPoint ((c.advance d).point step) =
              fun i => realPoint (c.point step) i + ((joinRadius a.G.m : ℝ)/joinCap a.G.m)*d.normal i := by
            funext i
            rw [SearchCounters.point_advance]
            simp only [step,joinStep,Rat.cast_div,Rat.cast_natCast]
          rw [← hEq] at hDrop
          have h := hProgress w hBox
          change squaredDistance (realPoint (final.point step)) w + (n : ℝ)*_ ≤ _ at h
          change squaredDistance (realPoint (final.point step)) w + (↑(n+1) : ℝ)*_ ≤ _
          push_cast
          linarith only [h,hDrop]
      · rw [List.replicate_succ]
        refine .cons (runs_tick_corrects a c d hRun) ?_ hTrace
        have hw := SearchCounters.advance_length c d
        have hPad : 6*a.G.m ≤ (roundData a).length := by
          rw [roundData,frameWord_length,List.length_replicate]
          omega
        simp only [List.length_cons]
        omega

private lemma exhausted (a : JoinBudget) (c : SearchCounters a.G)
    (h : tickProgress a (joinTicks a.G.m) (SearchCounters.zero a.G) (some c)) : ¬ a.existsJoin := by
  intro he
  obtain ⟨w,hw,hBox⟩ := a.region_box_of_existsJoin he
  have hTrace := h w hBox
  have hLen : squaredDistance (fun _ : E a.G => 0) w ≤ 4*(a.G.m : ℝ) := by
    unfold squaredDistance
    calc
      _ ≤ ∑ _ : E a.G, (4 : ℝ) := sum_le_sum fun i _ => by
        have hi := hw i
        nlinarith only [mul_nonneg hi.1 (sub_nonneg.mpr hi.2),hi.2]
      _ = _ := by simp [mul_comm]
  have hEnd : 0 ≤ squaredDistance (realPoint (c.point (joinStep a.G.m))) w := sum_nonneg fun _ _ => sq_nonneg _
  change squaredDistance (realPoint (c.point _)) w + _ ≤ squaredDistance (realPoint ((SearchCounters.zero a.G).point _)) w at hTrace
  rw [SearchCounters.point_zero,joinTicks_progress] at hTrace
  linarith only [hEnd,hTrace,hLen]

private def tickWidth : WordQuery word (fun a => List.replicate (joinTicks a.G.m) true) :=
  let factor : WordQuery word (fun _ => List.replicate 2304 true) := WordQuery.const word (List.replicate 2304 true)
  mulWidth (mulWidth (p := fun _ => 2304) factor (cubeWidth sizePlus)) (cubeWidth capWidth)

private def jobs : WordQuery word (fun a => wordBatch (List.replicate (joinTicks a.G.m) (roundData a))) :=
  (tickWidth.pair dataQuery.frame).mapOutput Machine.repeatWord fun a => by
    simpa only [wordBatch,List.flatMap_def,List.map_replicate] using
      Machine.runs_repeatWord (joinTicks a.G.m) (batchEntryWord (roundData a))

private def initial : WordQuery word (fun a => false :: (SearchCounters.zero a.G).word) :=
  (WordQuery.const word [false]).append (width.mapOutput SearchCounters.Machine.initSearchCounters
    (fun a => SearchCounters.Machine.runs_initSearchCounters a.G))

def solve : Machine := ((initial.pair jobs).machine.compose (Machine.foldWords tick)).compose Machine.firstBit

theorem runs_solve (a : JoinBudget) (hT : Even a.terminals.card) :
    solve.runs a.word [decide a.existsJoin] := by
  classical
  obtain ⟨state,hSpec,hFold⟩ := trace a hT (joinTicks a.G.m) (SearchCounters.zero a.G)
  have hRun := Machine.runs_compose _ _ _ _ _ ((initial.pair jobs).runs a)
    (Machine.runs_foldWords_inputBounded _ _ _ _ hFold)
  cases state with
  | none =>
    have h : a.existsJoin := hSpec
    rw [decide_eq_true h]
    exact Machine.runs_compose _ _ _ _ _ hRun (Machine.runs_firstBit true [])
  | some c =>
    have h := exhausted a c hSpec
    rw [decide_eq_false h]
    exact Machine.runs_compose _ _ _ _ _ hRun (Machine.runs_firstBit false c.word)

end BoundedWeights.JoinBudget
