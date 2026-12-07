module

public import Solution.Rounding.OracleRegime
public import Solution.Rounding.OracleSeparators
import Solution.Rounding.OracleBoxes
import Solution.Machines.BitFolds

/-! Clamp a rational search point and identify coordinates needing correction. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.OracleInput

open Graph

@[expose] def negativeCoords (a : OracleInput) : Edges a.G := univ.filter fun e => a.guide e < 0

def negativeMask : WordQuery word (fun a => setWord (a.negativeCoords)) :=
  WordQuery.writeMask (n := fun a : OracleInput => a.G.m) (dataWord := boxContext)
    (p := fun a e => a.guide e < 0) (edgeSize.pair boxContextQuery) belowZero

@[expose] def unsaturatedCoords (a : OracleInput) : Edges a.G :=
  univ.filter fun e => a.guide e ≤ 1

def unsaturatedMask : WordQuery word (fun a => setWord a.unsaturatedCoords) :=
  let test : WordQuery boxAtInput (fun x => [decide (x.1.guide x.2 ≤ 1)]) := aboveOne.notBit.castOutput fun _ => by congr 1
  WordQuery.writeMask (n := fun a : OracleInput => a.G.m) (dataWord := boxContext)
    (p := fun a e => a.guide e ≤ 1) (edgeSize.pair boxContextQuery) test

@[expose] def clamped (a : OracleInput) : OracleInput := ⟨a.G,fun e => min 1 (a.guide e),a.budget⟩

private def clampAt : WordQuery boxAtInput (fun x => ratWord (x.1.clamped.guide x.2)) :=
  (aboveOne.choose (WordQuery.const boxAtInput (ratWord 1)) guideAt).castOutput fun x => by
    by_cases h : 1 < x.1.guide x.2
    · simp only [decide_eq_true h,ite_true,clamped,min_eq_left h.le]
    · simp only [decide_eq_false h,Bool.false_eq_true,ite_false,clamped,min_eq_right (le_of_not_gt h)]

private def clampedGuide : WordQuery word (fun a => guideWord a.clamped.guide) :=
  (WordQuery.indexed (n := fun a : OracleInput => a.G.m) (dataWord := boxContext)
    (entry := fun a e => ratWord (a.clamped.guide e)) (edgeSize.pair boxContextQuery) clampAt).castOutput fun _ => rfl

def clampedInput : WordQuery word (fun a => a.clamped.word) :=
  graph.append (clampedGuide.append budgetField)

lemma clamped_point (a : OracleInput) : realPoint a.clamped.guide = a.G.upperClamp (realPoint a.guide) := by
  funext e
  change E a.G at e
  change ((min (1:ℚ) (a.guide e) : ℚ) : ℝ) = min 1 (a.guide e : ℝ)
  rw [Rat.cast_min,Rat.cast_one]

lemma intersect_unsaturated (a : OracleInput) (A : Edges a.G) :
    A ∩ a.unsaturatedCoords = Correction.unsaturated (realPoint a.guide) A := by
  ext e
  rw [Correction.unsaturated,mem_filter]
  simp only [unsaturatedCoords,mem_inter,mem_filter,mem_univ,true_and,realPoint]
  exact and_congr_right fun _ => ⟨fun h => by exact_mod_cast h,fun h => by exact_mod_cast h⟩

lemma nonneg_of_no_negative (a : OracleInput) (h : a.negativeCoords = ∅) (e : E a.G) : 0 ≤ a.guide e := by
  apply le_of_not_gt
  intro he
  have hm : e ∈ a.negativeCoords := mem_filter.mpr ⟨mem_univ _,he⟩
  rw [h] at hm
  exact notMem_empty _ hm

lemma clamped_box_rows (a : OracleInput) (h : a.negativeCoords = ∅) (e : E a.G) (he : e ∈ a.G.links) :
    a.G.rowHolds (realPoint a.clamped.guide) (.lower e) ∧ a.G.rowHolds (realPoint a.clamped.guide) (.upper e) := by
  have hp : 0 ≤ realPoint a.clamped.guide e ∧ realPoint a.clamped.guide e ≤ 1 := by
    rw [clamped_point]
    have hn : 0 ≤ (a.guide e : ℝ) := by exact_mod_cast a.nonneg_of_no_negative h e
    exact ⟨le_min zero_le_one hn,min_le_left _ _⟩
  constructor
  · simpa [Graph.rowHolds,Graph.rhs,Graph.coeff,he,ite_mul,clamped] using! hp.1
  · simpa [Graph.rowHolds,Graph.rhs,Graph.coeff,he,ite_mul,clamped] using! (neg_le_neg hp.2)

end BoundedWeights.OracleInput
