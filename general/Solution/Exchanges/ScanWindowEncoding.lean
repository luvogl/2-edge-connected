module

public import Solution.Exchanges.ScanWindowValues
import Solution.Exchanges.ScanOrderEncoding
import Solution.Machines.GraphRows
import Solution.Machines.GraphValues
import Mathlib.Tactic

/-! Evaluate the lengths of the intervals where both endpoint parts are bad. -/

public section
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.ScanWindow

private def field (i : ℕ) (hi : i < 6) :
    WordQuery word (fun a => a.fields[i]'(by simpa only [fields,List.length_cons,List.length_nil] using hi)) where
  machine := Machine.frameField i
  runs a := Machine.runs_frameField a.fields a.rows i _

def graphQuery : WordQuery word (fun a => graphWord a.G) := field 0 (by decide)
def baseQuery : WordQuery word (fun a => a.G.arcsWord a.D) := field 1 (by decide)
def labelQuery : WordQuery word (fun a => List.replicate a.e.val true) := field 2 (by decide)
def loQuery : WordQuery word (fun a => ratWord a.lo) := field 3 (by decide)
def hiQuery : WordQuery word (fun a => ratWord a.hi) := field 4 (by decide)
def cutoffQuery : WordQuery word (fun a => ratWord a.γ) := field 5 (by decide)
def rowsQuery : WordQuery word rows :=
  ⟨Machine.dropFrameFields 6,fun a => Machine.runs_dropFrameFields a.fields a.rows 6 (by simp [fields])⟩

private def intervalWord (a : ScanWindow × ℚ) : Word := frameWord (ratWord a.2) a.1.word

private def intervalQuery : WordQuery intervalWord (fun a => ratWord (a.1.interval a.2)) :=
  let raw := WordQuery.id intervalWord
  let p := raw.left
  let g := raw.right.pipe (graphQuery.reindex Prod.fst)
  let lo := raw.right.pipe (loQuery.reindex Prod.fst)
  let base := raw.right.pipe (baseQuery.reindex Prod.fst)
  let e := raw.right.pipe (labelQuery.reindex Prod.fst)
  let γ := raw.right.pipe (cutoffQuery.reindex Prod.fst)
  let table := raw.right.pipe (rowsQuery.reindex Prod.fst)
  let t : WordQuery intervalWord (fun a => ratWord (a.1.pred a.2)) :=
    (g.pair (lo.pair p)).mapOutput Machine.predecessorPrice fun a => Machine.runs_predecessorPrice a.1.G a.1.lo a.2
  let request : WordQuery intervalWord (fun a =>
      BadEndsInput.word ⟨a.1.G,a.1.D,a.1.w,a.1.e,a.1.pred a.2,a.1.γ⟩) :=
    g.pair (base.pair (e.pair (t.pair (γ.pair table))))
  let test : WordQuery intervalWord (fun a => [decide (a.1.bad (a.1.pred a.2 : ℝ))]) :=
    request.mapOutput Machine.badEndpoints fun a =>
      Machine.runs_badEndpoints ⟨a.1.G,a.1.D,a.1.w,a.1.e,a.1.pred a.2,a.1.γ⟩
  (test.choose (p.subRat t) (WordQuery.const intervalWord (ratWord 0))).castOutput fun a => by
    by_cases h : a.1.bad (a.1.pred a.2 : ℝ) <;> simp [interval,h]

private abbrev WindowSlot := (a : ScanWindow) × E a.G

private def windowSlotWord (a : WindowSlot) : Word := frameWord (List.replicate a.2.val true) a.1.word

private def windowSlot : WordQuery windowSlotWord (fun a => ratWord (a.1.term a.2)) :=
  let raw := WordQuery.id windowSlotWord
  let graph : WordQuery windowSlotWord (fun a => graphWord a.1.G) := raw.right.pipe (graphQuery.reindex Sigma.fst)
  let lo := raw.right.pipe (loQuery.reindex Sigma.fst)
  let hi := raw.right.pipe (hiQuery.reindex Sigma.fst)
  let prices : WordQuery windowSlotWord (fun a => (List.ofFn a.1.G.c).flatMap ratWord) :=
    graph.mapOutput Machine.graphPriceVector (fun a => by
      simpa only [List.append_nil,vectorWord] using Machine.runs_graphPriceVector a.1.G [])
  let p := raw.left.ratAt prices
  let first : WordQuery windowSlotWord (fun a => [decide (a.1.G.firstAtPrice a.2)]) :=
    (raw.left.pair graph).mapOutput Machine.firstAtPrice fun a => Machine.runs_firstAtPrice a.1.G a.2
  let passing := (lo.lessRat p).andBit ((p.lessRat hi).andBit first)
  let measure := (p.pair raw.right).pipe (intervalQuery.reindex fun (a : WindowSlot) => (a.1,a.1.G.c a.2))
  (passing.choose measure (WordQuery.const windowSlotWord (ratWord 0))).castOutput fun a => by
    have he : (decide (a.1.lo < a.1.G.c a.2) &&
        (decide (a.1.G.c a.2 < a.1.hi) && decide (a.1.G.firstAtPrice a.2))) =
        decide (a.2 ∈ a.1.G.windowLabels a.1.lo a.1.hi) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,Graph.windowLabels,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [he]
    simp only [term,decide_eq_true_eq]
    split <;> rfl

private def lastSlot : WordQuery word (fun a => ratWord (if a.lo < a.hi then a.interval a.hi else 0)) :=
  let raw := WordQuery.id word
  let measure := (hiQuery.pair raw).pipe (intervalQuery.reindex fun a => (a,a.hi))
  ((loQuery.lessRat hiQuery).choose measure (WordQuery.const word (ratWord 0))).castOutput fun a => by
    by_cases h : a.lo < a.hi <;> simp [h]

set_option maxHeartbeats 650000 in
private def windowLength : WordQuery word (fun a => ratWord a.length) :=
  let raw := WordQuery.id word
  let count : WordQuery word (fun a => List.replicate a.G.m true) :=
    graphQuery.mapOutput Machine.edgeCount fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.G []
  let intervals := (count.pair raw).indexedFramed (dataWord := word) (entry := fun a k => ratWord (a.term k)) windowSlot
  (intervals.append lastSlot.frame).mapOutput Machine.sumRat fun a => by
    let vals := List.ofFn a.term ++ [if a.lo < a.hi then a.interval a.hi else 0]
    have h := Machine.runs_sumRat vals
    simp only [vals,List.sum_append,List.sum_ofFn,List.sum_cons,List.sum_nil,add_zero,List.map_append,
      List.map_cons,List.map_nil,List.map_ofFn,Function.comp_def,wordBatch,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil] at h
    exact h

end WeightedECSS.ScanWindow

namespace WeightedECSS

def Machine.windowLength : Machine := ScanWindow.windowLength.machine

theorem Machine.runs_windowLength (a : ScanWindow) : Machine.windowLength.runs a.word (ratWord a.length) :=
  ScanWindow.windowLength.runs a

end WeightedECSS
