module

public import Solution.Surplus.JoinBudgetBounds
public import Solution.Rounding.SearchCounters
import all Solution.Rounding.SearchDecision
import Solution.Graph.Connectivity
import Solution.Graph.CutMaskEncoding
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphValues
import Solution.Machines.WordTransforms

/-! Convert lower bounds, the price bound, and odd cuts into inward corrections. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights.JoinBudget

open Graph

@[expose] def separates (a : JoinBudget) (x : Point a.G) (d : Correction a.G) : Prop :=
  ∀ y : Point a.G, a.region y → (∑ i, d.normal i * x i) < ∑ i, d.normal i * y i

lemma all_links (a : JoinBudget) : a.G.links = univ := by
  ext e
  simp only [mem_univ,mem_links_iff,iff_true,a.prices,Nat.cast_ne_zero]
  exact (a.positive e).ne'

private lemma units_value (a : JoinBudget) (A : Edges a.G) (x : Point a.G) :
    (∑ i, (Correction.units A).normal i * x i) = ∑ i ∈ A, x i := by
  simp only [Correction.normal_units,ite_mul,one_mul,zero_mul,← sum_filter]
  rw [show (univ : Edges a.G).filter (· ∈ A) = A by simp]

private lemma budget_value (a : JoinBudget) (x : Point a.G) :
    (∑ i, (Correction.negative a.enabled).normal i * x i) = -a.G.spend x a.enabled := by
  simp only [Correction.normal_negative,neg_mul,sum_neg_distrib,ite_mul,zero_mul,← sum_filter]
  rw [show (univ : Edges a.G).filter (· ∈ a.enabled) = a.enabled by simp]
  rfl

lemma lower_separates (a : JoinBudget) (x : Point a.G) (A : Edges a.G) (hA : A.Nonempty)
    (h : ∀ e ∈ A, x e < 0) : a.separates x (Correction.units A) := by
  intro y hy
  rw [a.units_value,a.units_value]
  exact (sum_neg h hA).trans_le (sum_nonneg fun e _ => hy.1.1 e)

lemma budget_separates (a : JoinBudget) (x : Point a.G) (h : (a.threshold : ℝ) < a.G.spend x a.enabled) :
    a.separates x (Correction.negative a.enabled) := by
  intro y hy
  rw [a.budget_value,a.budget_value,neg_lt_neg_iff]
  exact hy.2.trans_lt h

lemma odd_separates (a : JoinBudget) (x : Point a.G) (S : Shore a.G)
    (hOdd : Odd (a.terminals ∩ S).card) (h : (∑ i ∈ a.G.cut a.enabled S, x i) < 1) :
    a.separates x (Correction.units (a.G.cut a.enabled S)) := by
  intro y hy
  rw [a.units_value,a.units_value]
  exact h.trans_le (hy.1.2 S hOdd)

lemma units_bounded (a : JoinBudget) (A : Edges a.G) : (Correction.units A).bounded (joinCap a.G.m : ℚ) :=
  Correction.units_bounded A _ (by exact_mod_cast Nat.one_le_of_lt (joinCap_pos a.G.m))

lemma budget_normal_bounded (a : JoinBudget) : (Correction.negative a.enabled).bounded (joinCap a.G.m : ℚ) := by
  intro i
  rw [Correction.normal_negative,abs_neg]
  by_cases h : i ∈ a.enabled
  · rw [ite_eq_left h,abs_of_nonneg (by exact_mod_cast a.G.nonneg i),a.prices]
    push_cast
    exact ⟨by exact_mod_cast a.bounded i,Or.inr (by exact_mod_cast Nat.one_le_of_lt (a.positive i))⟩
  · simp only [h,ite_false,abs_zero,neg_zero,true_or,and_true]
    exact Nat.cast_nonneg _

structure Job where
  task : JoinBudget
  guide : Guide task.G

namespace Job

@[expose] def joinGuide (x : Job) : JoinGuide := ⟨x.task.graph,x.task.enabled,x.task.terminals,x.guide⟩
@[expose] def word (x : Job) : Word := frameWord x.joinGuide.word (ratWord x.task.threshold)

private def oracleInput (x : Job) : OracleInput := ⟨x.task.G,x.guide,x.task.threshold⟩

private def extractOracle : WordQuery word (fun x => (oracleInput x).word) :=
  let f := WordQuery.id word
  (f.left.left.append (f.left.right.right.right.append f.right)).castOutput fun x => by
    simp only [oracleInput,JoinGraph.word,OracleInput.word,vectorWord,guideWord,List.flatMap_def,List.map_ofFn,Function.comp_def]
    rfl

private def lowerTest : WordQuery word (fun x => [decide (oracleInput x).negativeCoords.Nonempty]) :=
  extractOracle.pipe (OracleInput.lowerTest.reindex oracleInput)

private def lowerFix : WordQuery word (fun x => false :: (Correction.units (oracleInput x).negativeCoords).word) :=
  extractOracle.pipe (OracleInput.lowerUpdate.reindex oracleInput)

set_option maxHeartbeats 900000 in
private def budgetTest : WordQuery word (fun x => [decide
    (x.task.threshold < ∑ i ∈ x.task.enabled, x.task.G.c i * x.guide i)]) :=
  let f := WordQuery.id word
  let g := f.left.left
  let prices : WordQuery word (fun x => vectorWord x.task.G.c) :=
    g.mapOutput Machine.graphPriceVector fun x => by
      change Machine.graphPriceVector.runs (graphWord x.task.G) (vectorWord x.task.G.c)
      simpa only [JoinGraph.word,List.append_nil] using Machine.runs_graphPriceVector x.task.G []
  let width := g.pipe (JoinGraph.edgeWidth.reindex fun x : Job => x.task.graph)
  let values := f.left.right.right.right
  let mask := f.left.right.left
  let masked := width.maskRatVector mask values
  let total : WordQuery word (fun x => ratWord (∑ i ∈ x.task.enabled, x.task.G.c i * x.guide i)) :=
    (width.vectorDot prices masked).castOutput fun x => by
      simp only [mul_ite,mul_zero,← sum_filter]
      have hFilter : (univ : Edges x.task.G).filter (· ∈ x.task.enabled) = x.task.enabled := by simp
      change ratWord (∑ i ∈ (univ : Edges x.task.G).filter (· ∈ x.task.enabled),x.task.G.c i*x.guide i) = _
      rw [hFilter]
  WordQuery.lessRat (p := fun x : Job => x.task.threshold) f.right total

private def budgetFix : WordQuery word (fun x => false :: (Correction.negative x.task.enabled).word) :=
  let f := WordQuery.id word
  let width := f.left.left.pipe (JoinGraph.edgeWidth.reindex fun x : Job => x.task.graph)
  (width.pair f.left.right.left).pipe (OracleInput.negativeUpdate.reindex
    (fun x : Job => (⟨x.oracleInput,x.task.enabled⟩ : OracleInput.MaskInput)))

private abbrev OddReply := (x : Job) × Shore x.task.G
private def oddReply (r : OddReply) : Word := frameWord (true :: setWord r.2) r.1.word

private def oddFix : WordQuery oddReply (fun r => false :: (Correction.units (r.1.task.G.cut r.1.task.enabled r.2)).word) :=
  let f := WordQuery.id oddReply
  let sh := f.left.mapOutput Machine.dropBit fun r => Machine.runs_dropBit true (setWord r.2)
  let g := f.right.left.left
  let cut := (g.pair sh).mapOutput Machine.graphCutLinks fun r => Machine.runs_graphCutLinks r.1.task.G r.2
  let mask := cut.intersectMask f.right.left.right.left
  let width := g.pipe (JoinGraph.edgeWidth.reindex fun r : OddReply => r.1.task.graph)
  ((width.pair mask).pipe (OracleInput.unitUpdate.reindex
    (fun r : OddReply => (⟨r.1.oracleInput,r.1.task.G.cut r.1.task.G.links r.2 ∩ r.1.task.enabled⟩ : OracleInput.MaskInput)))).castOutput
      fun r => by
        have hMask : r.1.task.G.cut r.1.task.G.links r.2 ∩ r.1.task.enabled = r.1.task.G.cut r.1.task.enabled r.2 := by
          ext e
          simp only [mem_inter,mem_cut_iff,r.1.task.all_links,mem_univ,true_and]
          exact and_comm
        change false :: (Correction.units (r.1.task.G.cut r.1.task.G.links r.2 ∩ r.1.task.enabled)).word = _
        rw [hMask]

private def parityReply : Machine :=
  let reply := Machine.keepFrameContext
  (reply.compose Machine.firstBit).chooseQuery oddFix.machine (Machine.constantWord [true])

def decideRegion : Machine :=
  let parity := (WordQuery.id word).left.machine.compose JoinGuide.parityTest
  let done := (parity.pairOutput Machine.identityWord).compose parityReply
  lowerTest.machine.chooseQuery lowerFix.machine (budgetTest.machine.chooseQuery budgetFix.machine done)

set_option maxHeartbeats 1100000 in
theorem runs_decideRegion (x : Job) (hT : Even x.task.terminals.card) :
    (x.task.region (realPoint x.guide) ∧ decideRegion.runs x.word [true]) ∨
    ∃ d : Correction x.task.G, d.bounded (joinCap x.task.G.m : ℚ) ∧ x.task.separates (realPoint x.guide) d ∧
      decideRegion.runs x.word (false :: d.word) := by
  let a := x.task
  let y := realPoint x.guide
  let neg := x.oracleInput.negativeCoords
  have hl := lowerTest.runs x
  by_cases hn : neg.Nonempty
  · have hneg (e : E a.G) (he : e ∈ neg) : y e < 0 := by
      change e ∈ (univ : Edges a.G).filter (fun i => x.guide i < 0) at he
      change (x.guide e : ℝ) < 0
      exact_mod_cast (mem_filter.mp he).2
    have hr := a.lower_separates y neg hn hneg
    rw [decide_eq_true (show x.oracleInput.negativeCoords.Nonempty from hn)] at hl
    exact Or.inr ⟨Correction.units neg,a.units_bounded neg,hr,Machine.runs_chooseQuery _ _ _ hl
      (fun _ => lowerFix.runs x) (by simp)⟩
  · rw [decide_eq_false (show ¬ x.oracleInput.negativeCoords.Nonempty from hn)] at hl
    have hNonneg (e : E a.G) : 0 ≤ x.guide e :=
      OracleInput.nonneg_of_no_negative x.oracleInput (not_nonempty_iff_eq_empty.mp hn) e
    have h₁ (e : E a.G) : 0 ≤ y e := by
      change (0 : ℝ) ≤ (x.guide e : ℝ)
      exact_mod_cast hNonneg e
    have hb := budgetTest.runs x
    let spend := ∑ e ∈ a.enabled, a.G.c e * x.guide e
    have hCast : (spend : ℝ) = a.G.spend y a.enabled := by
      simp only [spend,Graph.spend,y,realPoint,Rat.cast_sum,Rat.cast_mul]
    by_cases hHigh : a.threshold < spend
    · have hh : (a.threshold : ℝ) < a.G.spend y a.enabled := hCast ▸ (by exact_mod_cast hHigh)
      rw [decide_eq_true (show x.task.threshold < _ from hHigh)] at hb
      exact Or.inr ⟨Correction.negative a.enabled,a.budget_normal_bounded,a.budget_separates y hh,
        Machine.runs_chooseQuery _ _ _ hl (by simp) (fun _ => Machine.runs_chooseQuery _ _ _ hb
          (fun _ => budgetFix.runs x) (by simp))⟩
    · rw [decide_eq_false (show ¬ x.task.threshold < _ from hHigh)] at hb
      have hh : a.G.spend y a.enabled ≤ (a.threshold : ℝ) := hCast ▸ (by exact_mod_cast le_of_not_gt hHigh)
      have hGuide := (WordQuery.id word).left.runs x
      have finish {r w : Word} (hRun : JoinGuide.parityTest.runs x.joinGuide.word r)
          (hf : parityReply.runs (frameWord r x.word) w) : decideRegion.runs x.word w :=
        Machine.runs_chooseQuery _ _ _ hl (by simp) (fun _ => Machine.runs_chooseQuery _ _ _ hb (by simp) (fun _ =>
          Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _
            (Machine.runs_compose _ _ _ _ _ hGuide hRun) (Machine.runs_identityWord _)) hf))
      rcases JoinGuide.runs_parityTest x.joinGuide hNonneg hT with ⟨hOdd,hRun⟩ | ⟨S,hS,hVal,hRun⟩
      · have hAll : a.G.joinRelaxation a.enabled a.terminals y := by
          refine ⟨h₁,fun S hS => ?_⟩
          have h := hOdd S hS
          dsimp only [joinGuide,JoinGuide.G] at h
          change (1 : ℝ) ≤ ∑ e ∈ x.task.G.cut x.task.enabled S, (x.guide e : ℝ)
          exact_mod_cast h
        have hRead := Machine.runs_keepFrameContext [false] x.word
        exact Or.inl ⟨⟨hAll,hh⟩,finish hRun (Machine.runs_chooseQuery _ _ _
          (Machine.runs_compose _ _ _ _ _ hRead (Machine.runs_firstBit false [])) (by simp)
          (fun _ => Machine.runs_constantWord _ [true]))⟩
      · have hRead := Machine.runs_keepFrameContext (true :: setWord S) x.word
        have hValue : (∑ i ∈ a.G.cut a.enabled S, y i) < 1 := by
          dsimp only [joinGuide,JoinGuide.G] at hVal
          change (∑ i ∈ x.task.G.cut x.task.enabled S, (x.guide i : ℝ)) < 1
          exact_mod_cast hVal
        let d := Correction.units (a.G.cut a.enabled S)
        exact Or.inr ⟨d,a.units_bounded _,a.odd_separates y S hS hValue,
          finish hRun (Machine.runs_chooseQuery _ _ _
            (Machine.runs_compose _ _ _ _ _ hRead (Machine.runs_firstBit true (setWord S)))
            (fun _ => oddFix.runs ⟨x,S⟩) (by simp))⟩

end Job
end BoundedWeights.JoinBudget
