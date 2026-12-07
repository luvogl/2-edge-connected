module

public import Solution.Rounding.OracleInput
public import Solution.Graph.ExteriorEncoding
public import Solution.Optimization.RationalQueries
import Solution.Graph.ComponentRanks
import Solution.Graph.DegreeAccounting
import Solution.Graph.FreeEncoding
import Solution.Machines.GraphHeader
import Solution.Optimization.MaskedSum

/-! Compare the slack and concentration with the threshold using rationals. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.OracleInput

def freeMask : WordQuery word (fun a => setWord a.G.free) :=
  ⟨Machine.graphFreeMask,fun a => Machine.runs_graphFreeMask a.G _⟩

def linksMask : WordQuery word (fun a => setWord a.G.links) :=
  (edgeSize.castOutput fun a => by simp only [setWord,mem_univ,decide_true,List.ofFn_const]).subtractMask freeMask

def exteriorMask : WordQuery word (fun a => setWord a.G.lo) :=
  (graph.pair freeMask).mapOutput Machine.graphExterior fun a => Machine.runs_graphExterior a.G a.G.free

def prices : WordQuery word (fun a => vectorWord a.G.c) :=
  ⟨Machine.graphPriceVector,fun a => Machine.runs_graphPriceVector a.G _⟩

def guideValues : WordQuery word (fun a => vectorWord a.guide) :=
  guideVector.castOutput fun a => by simp only [guideWord,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

private def componentCount : WordQuery word (fun a => List.replicate a.G.k true) :=
  let partition : WordQuery word (fun a => partitionInput a.G.freePartition) :=
    ⟨Machine.readFreePartition,fun a => Machine.runs_readFreePartition a.G _⟩
  let raw := partition.mapOutput Machine.partitionCount fun a => by
    simpa only [Graph.freePartition_count] using Machine.runs_partitionCount a.G.freePartition
  raw.mapOutput Machine.takeUnaryPrefix fun a => by
    simpa only [List.singleton_append] using Machine.runs_takeUnaryPrefix a.G.k []

@[expose] def slackNumerator (a : OracleInput) : ℚ :=
  (∑ e ∈ a.G.links, a.guide e) - a.G.k

lemma slackNumerator_eq (a : OracleInput) : (a.slackNumerator : ℝ) = a.G.slack (realPoint a.guide) := by
  simp only [slackNumerator,Graph.slack,Rat.cast_sub,Rat.cast_sum,Rat.cast_natCast,realPoint]

private def slackValue : WordQuery word (fun a => ratWord a.slackNumerator) :=
  let mass := (linksMask.pair guideValues).mapOutput Machine.maskedSum fun a =>
    Machine.runs_maskedSum a.G.links a.guide
  mass.subRat componentCount.natValue.ratNaturals

def squaredGuide (a : OracleInput) (e : E a.G) : ℚ :=
  if e ∈ a.G.lo then a.guide e * a.guide e else a.guide e

@[expose] def deltaNumerator (a : OracleInput) : ℚ := ∑ e, a.G.c e * a.squaredGuide e

lemma deltaNumerator_eq (a : OracleInput) :
    (a.deltaNumerator : ℝ) = a.G.internalPrice (realPoint a.guide) +
      ∑ e ∈ a.G.lo, (a.G.c e : ℝ) * (realPoint a.guide e)^2 := by
  have hSub : a.G.lo ⊆ a.G.links := lo_subset_links a.G
  rw [deltaNumerator,Rat.cast_sum]
  let term (e : E a.G) : ℝ := (a.G.c e * a.squaredGuide e : ℚ)
  have hAll : (∑ e, term e) = ∑ e ∈ a.G.links, term e := by
    symm
    apply sum_subset (subset_univ _)
    intro e _ he
    have h : a.G.c e = 0 := by
      by_contra hn
      exact he ((Graph.mem_links_iff a.G e).mpr hn)
    simp only [term,h,zero_mul,Rat.cast_zero]
  change (∑ e, term e) = _
  rw [hAll,← sum_sdiff hSub]
  change (∑ e ∈ a.G.links \ a.G.lo, term e) + (∑ e ∈ a.G.lo, term e) = _
  congr 1
  · apply sum_congr rfl
    intro e he
    simp only [term,squaredGuide,ite_eq_right (mem_sdiff.mp he).2,Rat.cast_mul,realPoint]
  · apply sum_congr rfl
    intro e he
    simp only [term,squaredGuide,ite_eq_left he,Rat.cast_mul,realPoint,pow_two]

private def squaredGuideInput (x : (a : OracleInput) × E a.G) : Word :=
  frameWord (List.replicate x.2.val true) (frameWord (setWord x.1.G.lo) (vectorWord x.1.guide))

private def squaredGuideEntry : WordQuery squaredGuideInput (fun x => ratWord (x.1.squaredGuide x.2)) :=
  let fields := WordQuery.id squaredGuideInput
  let g := fields.left.ratAt fields.right.right
  (fields.left.maskBit fields.right.left).choose (g.mulRat g) g |>.castOutput fun x => by
    by_cases h : x.2 ∈ x.1.G.lo <;> simp [squaredGuide,h]

set_option maxHeartbeats 1000000 in
private def deltaValue : WordQuery word (fun a => ratWord a.deltaNumerator) :=
  let row : WordQuery word (fun a => (List.ofFn fun e : E a.G => ratWord (a.squaredGuide e)).flatten) :=
    WordQuery.indexed (n := fun a : OracleInput => a.G.m)
      (dataWord := fun a => frameWord (setWord a.G.lo) (vectorWord a.guide))
      (entry := fun a e => ratWord (a.squaredGuide e)) (edgeSize.pair (exteriorMask.pair guideValues)) squaredGuideEntry
  let vec : WordQuery word (fun a => vectorWord a.squaredGuide) := row.castOutput fun a => by
    simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]
  (edgeSize.pair (prices.pair vec)).mapOutput Machine.dotRat fun a => by
    have h := Machine.runs_dotRat a.G.c a.squaredGuide
    simpa only [vectorWord,lpDot_ofFn,deltaNumerator] using h

private def regimeThreshold (K : ℚ) : WordQuery word (fun a => ratWord (gamma K * a.spend)) :=
  (WordQuery.const word (ratWord (gamma K))).mulRat spendValue

def slackLarge (K : ℚ) : WordQuery word (fun a => [decide (gamma K * a.spend ≤ a.slackNumerator)]) :=
  ((slackValue.lessRat (regimeThreshold K)).notBit).castOutput fun a => by
    congr 1

def deltaLarge (K : ℚ) : WordQuery word (fun a => [decide (gamma K * a.spend ≤ a.deltaNumerator)]) :=
  ((deltaValue.lessRat (regimeThreshold K)).notBit).castOutput fun a => by
    congr 1

lemma slackLarge_iff (a : OracleInput) (K : ℚ) (hz : 0 < a.G.z (realPoint a.guide)) :
    gamma K * a.spend ≤ a.slackNumerator ↔ (gamma K : ℝ) ≤ a.G.slack (realPoint a.guide) / a.G.z (realPoint a.guide) := by
  rw [le_div_iff₀ hz,← a.spend_eq,← a.slackNumerator_eq,← Rat.cast_mul]
  exact Rat.cast_le.symm

lemma deltaLarge_iff (a : OracleInput) (K : ℚ) (hz : 0 < a.G.z (realPoint a.guide)) :
    gamma K * a.spend ≤ a.deltaNumerator ↔ (gamma K : ℝ) ≤ a.G.delta (realPoint a.guide) := by
  rw [Graph.delta,le_div_iff₀ hz,← a.spend_eq,← a.deltaNumerator_eq,← Rat.cast_mul]
  exact Rat.cast_le.symm

end BoundedWeights.OracleInput
