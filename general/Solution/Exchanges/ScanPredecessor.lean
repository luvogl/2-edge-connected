module

public import Solution.Optimization.RationalMaximum
public import Solution.Optimization.PriceIntegral
import Solution.Machines.GraphRows
import Solution.Machines.GraphValues
import Mathlib.Tactic

/-! Compute the predecessor of a rational interval boundary among the input prices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def Graph.predecessorPrices (G : Graph) (lo w : ℚ) : List ℚ :=
  List.ofFn fun e : E G => if G.c e < w then G.c e else lo

@[expose] def Graph.rationalPredecessor (G : Graph) (lo w : ℚ) : ℚ := (G.predecessorPrices lo w).foldl max lo

theorem Graph.rationalPredecessor_cast (G : Graph) (lo w : ℚ) :
    (G.rationalPredecessor lo w : ℝ) = G.prevPrice (lo : ℝ) (w : ℝ) := by
  let xs := G.predecessorPrices lo w
  let z := G.rationalPredecessor lo w
  let levels := insert (lo : ℝ) (G.priceSteps.filter (· < (w : ℝ)))
  obtain ⟨hm,hmax⟩ : z ∈ lo :: xs ∧ ∀ x ∈ lo :: xs, x ≤ z := foldMax_spec xs lo
  have hLevel : (z : ℝ) ∈ levels := by
    rcases List.mem_cons.mp hm with he | hm
    · exact mem_insert.mpr (Or.inl (by exact_mod_cast he))
    · obtain ⟨e,he⟩ := List.mem_ofFn.mp hm
      by_cases hw : G.c e < w
      · rw [ite_eq_left hw] at he
        rw [← he]
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ e),by exact_mod_cast hw⟩)
      · rw [ite_eq_right hw] at he
        exact mem_insert.mpr (Or.inl (by exact_mod_cast he.symm))
  rw [G.prevPrice_eq_previous,PriceIntegral.previous_eq_max]
  refine le_antisymm (le_max' _ _ hLevel) (max'_le _ _ _ ?_)
  intro p hp
  rcases mem_insert.mp hp with he | hp
  · rw [he]
    exact_mod_cast hmax lo List.mem_cons_self
  · obtain ⟨hPrice,hW⟩ := mem_filter.mp hp
    obtain ⟨e,_,rfl⟩ := mem_image.mp hPrice
    have hc : G.c e < w := by exact_mod_cast hW
    have he : G.c e ∈ xs := List.mem_ofFn.mpr ⟨e,ite_eq_left hc⟩
    exact_mod_cast hmax (G.c e) (List.mem_cons_of_mem _ he)

private abbrev PredecessorInput := Graph × ℚ × ℚ

private def predWord (a : PredecessorInput) : Word :=
  frameWord (graphWord a.1) (frameWord (ratWord a.2.1) (ratWord a.2.2))

private abbrev PredSlot := (a : PredecessorInput) × E a.1

private def predSlotWord (a : PredSlot) : Word := frameWord (List.replicate a.2.val true) (predWord a.1)

private def predSlot : WordQuery predSlotWord (fun a =>
    ratWord (if a.1.1.c a.2 < a.1.2.2 then a.1.1.c a.2 else a.1.2.1)) :=
  let raw := WordQuery.id predSlotWord
  let context := raw.right
  let prices : WordQuery predSlotWord (fun a => (List.ofFn a.1.1.c).flatMap ratWord) :=
    context.left.mapOutput Machine.graphPriceVector (fun a => by
      simpa only [List.append_nil,vectorWord] using Machine.runs_graphPriceVector a.1.1 [])
  let p := raw.left.ratAt prices
  ((p.lessRat context.right.right).choose p context.right.left).castOutput fun a => by
    by_cases h : a.1.1.c a.2 < a.1.2.2 <;> simp [h]

set_option maxHeartbeats 650000 in
private def predecessorQuery : WordQuery predWord (fun a => ratWord (a.1.rationalPredecessor a.2.1 a.2.2)) :=
  let raw := WordQuery.id predWord
  let n : WordQuery predWord (fun a => List.replicate a.1.m true) :=
    raw.left.mapOutput Machine.edgeCount fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.1 []
  let terms := (n.pair raw).indexedFramed (dataWord := predWord)
    (entry := fun a e => ratWord (if a.1.c e < a.2.2 then a.1.c e else a.2.1)) predSlot
  let rows : WordQuery predWord (fun a => wordBatch ((a.1.predecessorPrices a.2.1 a.2.2).map ratWord)) :=
    terms.castOutput fun a => by simp only [Graph.predecessorPrices,List.map_ofFn,Function.comp_def]
  (raw.right.left.pair rows).mapOutput Machine.maximumRat fun a => Machine.runs_maximumRat _ a.2.1

def Machine.predecessorPrice : Machine := predecessorQuery.machine

theorem Machine.runs_predecessorPrice (G : Graph) (lo w : ℚ) :
    Machine.predecessorPrice.runs (frameWord (graphWord G) (frameWord (ratWord lo) (ratWord w)))
      (ratWord (G.rationalPredecessor lo w)) :=
  predecessorQuery.runs ⟨G,lo,w⟩

end WeightedECSS
