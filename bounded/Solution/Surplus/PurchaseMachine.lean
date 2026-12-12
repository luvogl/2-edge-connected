module

public import Solution.Graph.RepriceEncoding
public import Solution.Rounding.Main
public import Solution.Surplus.JoinCutEncoding
import Solution.Graph.Connectivity
import Solution.Graph.ExteriorEncoding
import Solution.Graph.FreeEncoding
import Solution.Graph.DegreeAccounting
import Solution.Machines.Composition
import Solution.Machines.WordTransforms
import Solution.Rounding.Decision
import Solution.Relaxation.IntegralPoints
import Solution.Surplus.TreeBackups

/-! Round at surplus prices and keep the positive-surplus labels. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

structure UnitSurplusInput where
  graph : JoinGraph
  minimum : graph.G.minCost = 1

namespace UnitSurplusInput

abbrev G (a : UnitSurplusInput) := a.graph.G
@[expose] def word (a : UnitSurplusInput) : Word := a.graph.word

private def priceData (a : UnitSurplusInput) : Word := vectorWord a.G.c

private def surplusAt (x : (a : UnitSurplusInput) × E a.G) : Word :=
  frameWord (List.replicate x.2.val true) (priceData x.1)

private def surplusAtQuery : WordQuery surplusAt (fun x => ratWord (x.1.G.surplus.c x.2)) :=
  let f := WordQuery.id surplusAt
  let q := f.left.ratAt f.right
  (q.subRat (WordQuery.const surplusAt (ratWord 1))).castOutput fun x => by
    have h : 1 ≤ x.1.G.c x.2 := x.1.minimum ▸ minCost_le x.1.G x.2
    simp only [Graph.surplus,x.1.minimum,max_eq_right (sub_nonneg.mpr h)]

private def edgeWidth : WordQuery word (fun a => List.replicate a.G.m true) :=
  JoinGraph.edgeWidth.reindex UnitSurplusInput.graph

private def priceVector : WordQuery word priceData :=
  ⟨Machine.graphPriceVector,fun a => by simpa only [priceData,word,JoinGraph.word,List.append_nil] using Machine.runs_graphPriceVector a.G []⟩

def surplusGraph : WordQuery word (fun a => graphWord a.G.surplus) :=
  let costs := (WordQuery.indexed (n := fun a : UnitSurplusInput => a.G.m) (dataWord := priceData)
    (entry := fun a e => ratWord (a.G.surplus.c e)) (edgeWidth.pair priceVector) surplusAtQuery).castOutput
      (right := fun a => vectorWord a.G.surplus.c) fun a => by
        simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]
        rfl
  ((WordQuery.id word).pair costs).mapOutput Machine.repriceGraph fun a => by
    change Machine.repriceGraph.runs (frameWord (graphWord a.G) (vectorWord a.G.surplus.c))
      (graphWord (a.G.reprice a.G.surplus.c a.G.surplus.nonneg))
    exact Machine.runs_repriceGraph a.G a.G.surplus.c a.G.surplus.nonneg

def freeMask : WordQuery word (fun a => setWord a.G.surplus.free) :=
  surplusGraph.mapOutput Machine.graphFreeMask fun a => by
    simpa only [List.append_nil] using Machine.runs_graphFreeMask a.G.surplus []

private def filterWord (x : (a : UnitSurplusInput) × Edges a.G) : Word :=
  frameWord (setWord x.2) x.1.word

private def paid : WordQuery filterWord (fun x => setWord (x.2 \ x.1.G.surplus.free)) :=
  let f := WordQuery.id filterWord
  f.left.subtractMask (f.right.pipe (freeMask.reindex Sigma.fst))

def purchase (K : ℚ) (hK : 1 ≤ K) : Machine :=
  let buy := surplusGraph.machine.compose (Machine.normalizedRounding K hK)
  (buy.pairOutput Machine.identityWord).compose paid.machine

theorem runs_purchase (a : UnitSurplusInput) (K : ℚ) (hK : 1 ≤ K) (hf : a.G.feasible univ) (hb : a.G.surplus.bounded K) :
    ∃ B, (purchase K hK).runs a.word (setWord B) ∧ a.G.surplus.purchase B ∧
      (∃ N : Graph, ∃ R : Reduction a.G.surplus N, R.valid a.G.surplus ∧ N.normal K) ∧
      ∀ (N : Graph) (R : Reduction a.G.surplus N), R.valid a.G.surplus → N.normal K → ∀ x y,
        a.G.surplusPair R K x y → (a.G.surplus.price B : ℝ) ≤ (2-sigma K)*a.G.surplus.spend x univ := by
  obtain ⟨H,hRun,hFeas,hNorm,hCost⟩ := Machine.runs_roundingAgainstNormalizedPoint a.G.surplus K hK hf hb
  let B := H \ a.G.surplus.free
  have hSub : B ⊆ a.G.surplus.links := sdiff_subset_sdiff_left _ (subset_univ _)
  have hFeas' : a.G.surplus.feasible (a.G.surplus.free ∪ B) := by
    apply feasible_mono _ ?_ hFeas
    intro e he
    by_cases h : e ∈ a.G.surplus.free
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
  have hPrice : a.G.surplus.price B ≤ a.G.surplus.price H :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ => a.G.surplus.nonneg e)
  have hBuy := Machine.runs_compose _ _ _ _ _ (surplusGraph.runs a) hRun
  refine ⟨B,Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hBuy (Machine.runs_identityWord a.word))
    (paid.runs ⟨a,H⟩),⟨hSub,hFeas'⟩,hNorm,?_⟩
  intro N R hR hN x y h
  have hs : 0 < (R.scale : ℝ) := by exact_mod_cast hR.2.2.1
  have hBound : N.z y/R.scale ≤ a.G.surplus.spend x univ :=
    (div_le_iff₀ hs).mpr (by simpa only [mul_comm] using h.2.2.2)
  have hFactor : (0 : ℝ) ≤ 2-(sigma K : ℝ) := by linarith [sigma_upper hK]
  have hPrice' : (a.G.surplus.price B : ℝ) ≤ a.G.surplus.price H := by exact_mod_cast hPrice
  exact hPrice'.trans ((hCost N R hR hN y h.2.1 h.2.2.1).trans (mul_le_mul_of_nonneg_left hBound hFactor))

end UnitSurplusInput
end BoundedWeights
