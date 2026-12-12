module

public import Solution.Graph.RepriceEncoding
public import Solution.Surplus.Scaling
import Solution.Machines.GraphHeader
import Solution.Machines.PositiveMinimum
import Solution.Machines.UnaryLookups
import Solution.Optimization.RationalQueries
import Solution.Surplus.TreeBackups

/-! Compute the smallest original price and reprice in its units. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

structure PositivePriceInput where
  G : Graph
  nonempty : (univ : Edges G).Nonempty
  positive : ∀ e, 0 < G.c e

namespace PositivePriceInput

open Graph

@[expose] def word (x : PositivePriceInput) : Word := graphWord x.G

lemma minimum_pos (x : PositivePriceInput) : 0 < x.G.minCost := by
  obtain ⟨e,he⟩ := min_cost_attained x.G x.nonempty
  exact he ▸ x.positive e

@[expose] def unitGraph (x : PositivePriceInput) : Graph :=
  scaleCosts x.G x.G.minCost⁻¹ (inv_pos.mpr x.minimum_pos).le

lemma unitGraph_minimum (x : PositivePriceInput) : x.unitGraph.minCost = 1 :=
  (minCost_scaleCosts x.G _ _ x.nonempty).trans (inv_mul_cancel₀ x.minimum_pos.ne')

lemma unitGraph_bounded (x : PositivePriceInput) (K : ℚ) (hb : x.G.surplus.bounded K) :
    x.unitGraph.surplus.bounded K := by
  intro e f he hf
  let a := x.G.minCost⁻¹
  have ha : 0 < a := inv_pos.mpr x.minimum_pos
  change 0 < (scaleCosts x.G a ha.le).surplus.c e at he
  change 0 < (scaleCosts x.G a ha.le).surplus.c f at hf
  change (scaleCosts x.G a ha.le).surplus.c e ≤ K*(scaleCosts x.G a ha.le).surplus.c f
  rw [surplus_scaleCosts x.G a ha.le x.nonempty e] at he ⊢
  rw [surplus_scaleCosts x.G a ha.le x.nonempty f] at hf ⊢
  calc
    _ ≤ a*(K*x.G.surplus.c f) := mul_le_mul_of_nonneg_left
      (hb e f (pos_of_mul_pos_right he ha.le) (pos_of_mul_pos_right hf ha.le)) ha.le
    _ = _ := by ring

private def width : WordQuery word (fun x => List.replicate x.G.m true) :=
  ⟨Machine.edgeCount,fun x => by simpa only [word,List.append_nil] using Machine.runs_edgeCount x.G []⟩

private def costs : WordQuery word (fun x => vectorWord x.G.c) :=
  ⟨Machine.graphPriceVector,fun x => by simpa only [word,List.append_nil] using Machine.runs_graphPriceVector x.G []⟩

private def priceAt : WordQuery (fun y : (x : PositivePriceInput) × E x.G =>
    frameWord (List.replicate y.2.val true) (vectorWord y.1.G.c)) (fun y => ratWord (y.1.G.c y.2)) :=
  let fields := WordQuery.id (fun y : (x : PositivePriceInput) × E x.G =>
    frameWord (List.replicate y.2.val true) (vectorWord y.1.G.c))
  fields.left.ratAt fields.right

private def minimum : WordQuery word (fun x => ratWord x.G.minCost) :=
  let entries := WordQuery.indexedFramed (n := fun x : PositivePriceInput => x.G.m)
    (dataWord := fun x => vectorWord x.G.c) (entry := fun x e => ratWord (x.G.c e)) (width.pair costs) priceAt
  entries.mapOutput Machine.minimumPositiveRat fun x => by
    let xs := List.ofFn x.G.c
    obtain ⟨e,he⟩ := min_cost_attained x.G x.nonempty
    have hMin : xs.min? = some x.G.minCost := List.min?_eq_some_iff.mpr
      ⟨List.mem_ofFn.mpr ⟨e,he⟩,fun q hq => by
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
        exact minCost_le x.G j⟩
    have h := minimumPositiveRat_eq_min (fun q hq => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
      exact x.positive j) hMin
    simpa only [xs,List.map_ofFn,Function.comp_def,h] using Machine.runs_minimumPositiveRat xs

private def scaledData (x : PositivePriceInput) : Word := frameWord (vectorWord x.G.c) (ratWord x.G.minCost)

private def scaleJob (y : (x : PositivePriceInput) × E x.G) : Word :=
  frameWord (List.replicate y.2.val true) (scaledData y.1)

private def scaleEntry : WordQuery scaleJob (fun y => ratWord (y.1.unitGraph.c y.2)) :=
  let f := WordQuery.id scaleJob
  let v := f.left.ratAt f.right.left
  (v.pair f.right.right).mapOutput Machine.divideRat fun y => by
    simpa only [unitGraph,scaleCosts,div_eq_mul_inv,mul_comm] using
      Machine.runs_divideRat (y.1.G.c y.2) y.1.G.minCost y.1.minimum_pos.ne'

private def scaledVector : WordQuery word (fun x => vectorWord x.unitGraph.c) :=
  (WordQuery.indexed (n := fun x : PositivePriceInput => x.G.m) (dataWord := scaledData)
    (entry := fun x e => ratWord (x.unitGraph.c e)) (width.pair (costs.pair minimum)) scaleEntry).castOutput
      fun _ => by
        simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]
        rfl

def unitGraphQuery : WordQuery word (fun x => graphWord x.unitGraph) :=
  ((WordQuery.id word).pair scaledVector).mapOutput Machine.repriceGraph fun x =>
    Machine.runs_repriceGraph x.G x.unitGraph.c x.unitGraph.nonneg

end PositivePriceInput
end BoundedWeights
