module

public import Solution.Machines.QueryFields
public import Solution.Optimization.RationalQueries
import Solution.Machines.GraphRows
import Solution.Ascending.ResetInput
import Solution.Machines.GraphValues

/-! Multiply matching price and guide entries and sum the exact rational products. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

@[expose] def rationalSpend (G : Graph) (g : Guide G) : ℚ := ∑ e, G.c e * g e

theorem rationalSpend_cast (G : Graph) (g : Guide G) : (rationalSpend G g : ℝ) = G.z (realPoint g) := by
  simp only [rationalSpend,Graph.z,Graph.spend,realPoint,Rat.cast_sum,Rat.cast_mul]

private abbrev Input := (G : Graph) × Guide G

private def inputWord (a : Input) : Word := frameWord (graphWord a.1) (guideWord a.2)

private def spendQuery : WordQuery inputWord (fun a => ratWord (rationalSpend a.1 a.2)) :=
  let whole := WordQuery.id inputWord
  let width : WordQuery inputWord (fun a => List.replicate a.1.m true) :=
    whole.left.mapOutput Machine.edgeCount fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.1 []
  let prices := whole.left.mapOutput Machine.graphPriceVector (fun a => by
    simpa only [List.append_nil] using Machine.runs_graphPriceVector a.1 [])
  let guide : WordQuery inputWord (fun a => vectorWord a.2) :=
    whole.right.castOutput fun a => guideWord_flatMap a.2
  width.vectorDot prices guide

def Machine.graphSpend : Machine := spendQuery.machine

theorem Machine.runs_graphSpend (G : Graph) (g : Guide G) :
    Machine.graphSpend.runs (frameWord (graphWord G) (guideWord g)) (ratWord (rationalSpend G g)) :=
  spendQuery.runs ⟨G,g⟩

end WeightedECSS
