module

public import Solution.Ascending.ClimbInput
import all Solution.Ascending.SavingEncoding
public import Solution.Ascending.SavingPlan
import all Solution.Ascending.SavingPlan
import Solution.Ascending.EligibilityEncoding
import Solution.Optimization.RationalQueries
public import Solution.Optimization.VectorArithmetic
import Mathlib.Tactic

/-! Compute the upper-price guide and the size of the large-merger part of
the grid using exact rational queries. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

private abbrev UpperEdge := (x : AscendingInput) × E x.G
private abbrev UpperBand := (e : UpperEdge) × Fin e.1.p.count

private def upperEdgeWord (e : UpperEdge) : Word :=
  frameWord (List.replicate e.2.val true) e.1.context

private def upperBandWord (j : UpperBand) : Word :=
  frameWord (List.replicate j.2.val true) (upperEdgeWord j.1)

private def upperTerm (j : UpperBand) : ℚ :=
  if j.1.2 ∈ j.1.1.climb.now j.2.val then j.1.1.p.top j.2.val else 0

private def upperTermQuery : WordQuery upperBandWord (fun j => ratWord (upperTerm j)) :=
  let raw := WordQuery.id upperBandWord
  let context := raw.right.right
  let rows := context.climbRows (x := fun j : UpperBand => j.1.1)
  let mask := rows.bandNowAt (j := fun j : UpperBand => j.2.val)
    (fun j => Nat.add_lt_add_right j.2.isLt 1) raw.left
  let member := raw.right.left.maskBit (i := fun j : UpperBand => j.1.2) mask
  let price := (context.climbTop (x := fun j : UpperBand => j.1.1)) raw.left
  (member.choose price (WordQuery.const upperBandWord (ratWord 0))).castOutput fun j => by
    by_cases h : j.1.2 ∈ j.1.1.climb.now j.2.val <;> simp [h,upperTerm]

private def upperEdgeQuery : WordQuery upperEdgeWord (fun e => ratWord (e.1.G.upper e.1.d e.1.p e.2)) :=
  let raw := WordQuery.id upperEdgeWord
  (sumRationalEntries (fun e j => upperTerm ⟨e,j⟩)
    ((raw.right.climbCount (x := fun e : UpperEdge => e.1)).pair raw) upperTermQuery).castOutput
    fun e => congrArg ratWord (Fin.sum_univ_eq_sum_range
      (fun j => if e.2 ∈ e.1.G.band e.1.d e.1.p j then e.1.p.top j else 0) e.1.p.count)

def upperGuideQuery : WordQuery AscendingInput.context (fun x => guideWord (x.G.upper x.d x.p)) :=
  let raw := WordQuery.id AscendingInput.context
  ((raw.climbGraph (x := id)).edgeTicks (G := AscendingInput.G) |>.pair raw).indexed
    (dataWord := AscendingInput.context) (entry := fun x (e : E x.G) => ratWord (x.G.upper x.d x.p e))
    upperEdgeQuery |>.castOutput (fun x => rfl)

@[expose] def AscendingInput.largeMass (x : AscendingInput) : ℚ :=
  x.climb.savingWeight false + x.climb.savingWeight true

def largeMassQuery : WordQuery AscendingInput.context (fun x => ratWord x.largeMass) :=
  (scoreQuery false).addRat (scoreQuery true)

theorem AscendingInput.largeMass_spec (x : AscendingInput) :
    (x.largeMass : ℝ) = x.G.largeWeight x.d x.p := by
  rw [AscendingInput.largeMass,Rat.cast_add]
  exact x.climb.saving_weight_partition x.valid

theorem guideWord_eq_vector {G : Graph} (d : Guide G) : guideWord d = vectorWord d := by
  simp [guideWord,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

def WordQuery.guideDot {A : Type} {input : A → Word} {G : A → Graph} {p q : (x : A) → Guide (G x)}
    (width : WordQuery input (fun x => List.replicate (G x).m true))
    (left : WordQuery input (fun x => guideWord (p x))) (right : WordQuery input (fun x => guideWord (q x))) :
    WordQuery input (fun x => ratWord (∑ e, p x e * q x e)) :=
  width.vectorDot (left.castOutput fun x => guideWord_eq_vector (p x))
    (right.castOutput fun x => guideWord_eq_vector (q x))

def dotGuideQuery : WordQuery AscendingInput.context (fun x => ratWord (∑ e, x.d e*x.g e)) :=
  let raw := WordQuery.id AscendingInput.context
  ((raw.climbGraph (x := id)).edgeTicks (G := AscendingInput.G)).guideDot
    (raw.climbPrice (x := id)) (raw.climbGuide (x := id))

theorem Graph.guideDot_cast (G : Graph) (d g : Guide G) :
    ((∑ e, d e*g e : ℚ) : ℝ) = G.dot d (realPoint g) := by
  simp [dot,realPoint,Rat.cast_sum,Rat.cast_mul]

def manyLarge : WordQuery AscendingInput.context
    (fun x => [decide (x.G.dot x.d x.climb.x/10^20 ≤ x.G.largeWeight x.d x.p)]) :=
  let scaled := dotGuideQuery.mulRat (WordQuery.const AscendingInput.context (ratWord (1/10^20)))
  (largeMassQuery.lessRat scaled).notBit.castOutput fun x => by
    simp only [← decide_not,not_lt]
    congr 1
    apply decide_eq_decide.mpr
    rw [← x.largeMass_spec,← x.G.guideDot_cast x.d x.g]
    have he : (((∑ e, x.d e*x.g e : ℚ) : ℝ) / 10^20) =
        ((((∑ e, x.d e*x.g e : ℚ) * (1/10^20)) : ℚ) : ℝ) := by
      push_cast
      simp [div_eq_mul_inv]
    rw [he,Rat.cast_le]

end WeightedECSS
