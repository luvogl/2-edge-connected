module

public import Solution.Exchanges.ScanWindowEncoding
import Solution.Graph.FreeEncoding
import Solution.Machines.GraphRows
import Solution.Machines.GraphValues
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Compute the eligible label mask for a fixed scan ratio. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def rationalStep (h : ℚ) (j : ℕ) : ℚ := (2 : ℚ)^j*h

theorem rationalStep_cast (h : ℚ) (j : ℕ) : (rationalStep h j : ℝ) = Graph.stepRatio h j := by
  simp only [rationalStep,Graph.stepRatio,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]

structure ScanInput where
  G : Graph
  D : Arcs G
  w : Mix (Arcs G)

@[expose] def ScanInput.word (a : ScanInput) : Word :=
  frameWord (graphWord a.G) (frameWord (a.G.arcsWord a.D) (wordBatch (a.w.map (moveItem a.G))))

@[expose] def ScanInput.window (a : ScanInput) (h : ℚ) (j : ℕ) (e : E a.G) : ScanWindow :=
  ⟨a.G,a.D,a.w,e,a.G.c e,(1+rationalStep h j)*a.G.c e,theta h/rationalStep h j⟩

private abbrev EligibleSlot := (a : ScanInput) × E a.G

private def eligibleSlotWord (a : EligibleSlot) : Word := frameWord (List.replicate a.2.val true) a.1.word

private theorem window_test_eq (a : EligibleSlot) {h : ℚ} (j : ℕ) (hj : j ≠ mSteps h) :
    (0 < a.1.G.c a.2 ∧ rationalStep h j*a.1.G.c a.2/2 ≤ (a.1.window h j a.2).length) ↔
      a.2 ∈ a.1.G.scanLabels h a.1.D a.1.w j := by
  simp only [Graph.scanLabels,hj,ite_false,mem_filter,Graph.mem_links_iff]
  have hc : 0 < a.1.G.c a.2 ↔ a.1.G.c a.2 ≠ 0 :=
    ⟨ne_of_gt,fun hn => lt_of_le_of_ne (a.1.G.nonneg a.2) (Ne.symm hn)⟩
  have he := (a.1.window h j a.2).length_cast
  change _ = a.1.G.priceLength (a.1.G.c a.2 : ℝ) (((1+rationalStep h j)*a.1.G.c a.2 : ℚ) : ℝ)
    (a.1.G.badEndpoints a.1.D a.1.w ((theta h/rationalStep h j : ℚ) : ℝ) a.2) at he
  rw [← Rat.cast_le (K := ℝ),he,hc]
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,rationalStep_cast,
    Graph.scanUpper]
  rfl

set_option maxHeartbeats 650000 in
private def eligibleSlot (h : ℚ) (j : ℕ) (hj : j ≠ mSteps h) :
    WordQuery eligibleSlotWord (fun a => [decide (a.2 ∈ a.1.G.scanLabels h a.1.D a.1.w j)]) :=
  let raw := WordQuery.id eligibleSlotWord
  let dataWord := raw.right
  let graph := dataWord.left
  let base := dataWord.right.left
  let rows := dataWord.right.right
  let prices : WordQuery eligibleSlotWord (fun a => (List.ofFn a.1.G.c).flatMap ratWord) :=
    graph.mapOutput Machine.graphPriceVector (fun a => by
      simpa only [List.append_nil,vectorWord] using Machine.runs_graphPriceVector a.1.G [])
  let lo := raw.left.ratAt prices
  let level := rationalStep h j
  let hi := (WordQuery.const eligibleSlotWord (ratWord (1+level))).mulRat lo
  let cutoff := WordQuery.const eligibleSlotWord (ratWord (theta h/level))
  let request : WordQuery eligibleSlotWord (fun a => (a.1.window h j a.2).word) :=
    graph.pair (base.pair (raw.left.pair (lo.pair (hi.pair (cutoff.pair rows)))))
  let len : WordQuery eligibleSlotWord (fun a => ratWord (a.1.window h j a.2).length) :=
    request.mapOutput Machine.windowLength fun a => Machine.runs_windowLength (a.1.window h j a.2)
  let target := ((WordQuery.const eligibleSlotWord (ratWord (level/2))).mulRat lo)
  let live := (WordQuery.const eligibleSlotWord (ratWord 0)).lessRat lo
  (live.andBit (len.lessRat target).notBit).castOutput fun a => by
    simp only [List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,not_lt]
    rw [show level/2*a.1.G.c a.2 = rationalStep h j*a.1.G.c a.2/2 by unfold level; ring]
    exact window_test_eq a j hj

private def allPositive : WordQuery ScanInput.word (fun a => setWord a.G.links) :=
  let raw := WordQuery.id ScanInput.word
  let free : WordQuery ScanInput.word (fun a => setWord a.G.free) :=
    raw.left.mapOutput Machine.graphFreeMask fun a => by
      simpa only [List.append_nil] using Machine.runs_graphFreeMask a.G []
  free.mapOutput (Machine.mapWord (fun b => [!b]) []) fun a => by
    simpa only [List.append_nil,← List.map_eq_flatMap,setWord,List.map_ofFn,Function.comp_def,Graph.mem_links_iff,
      Graph.mem_free_iff,decide_not] using Machine.runs_mapWord (fun b => [!b]) [] (setWord a.G.free)

private def eligible (h : ℚ) (j : ℕ) : WordQuery ScanInput.word (fun a => setWord (a.G.scanLabels h a.D a.w j)) :=
  if hj : j = mSteps h then allPositive.castOutput fun a => by simp [Graph.scanLabels,hj]
  else
    let raw := WordQuery.id ScanInput.word
    let m : WordQuery ScanInput.word (fun a => List.replicate a.G.m true) :=
      raw.left.mapOutput Machine.edgeCount fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.G []
    ((m.pair raw).indexed (dataWord := ScanInput.word)
      (entry := fun a k => [decide (k ∈ a.G.scanLabels h a.D a.w j)]) (eligibleSlot h j hj)).castOutput fun a => by
        rw [flatten_ofFn_singleton]
        rfl

def Machine.scanEligible (h : ℚ) (j : ℕ) : Machine := (eligible h j).machine

theorem Machine.runs_scanEligible (a : ScanInput) (h : ℚ) (j : ℕ) :
    (Machine.scanEligible h j).runs a.word (setWord (a.G.scanLabels h a.D a.w j)) :=
  (eligible h j).runs a

end WeightedECSS
