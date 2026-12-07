module

public import Solution.Machines.GraphValues
public import Solution.Machines.QueryFields
import Solution.Machines.GraphPrefix
import Solution.Machines.UnaryLookups
import Solution.Optimization.LPFields
import Solution.Graph.Connectivity
import Solution.Machines.RationalComparison

/-! Parse a rational guide and budget, and check the budget row. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

structure OracleInput where
  G : Graph
  guide : Guide G
  budget : ℚ

namespace OracleInput

@[expose] def word (a : OracleInput) : Word := graphWord a.G ++ (guideWord a.guide ++ ratWord a.budget)

def graph : WordQuery word (fun a => graphWord a.G) :=
  ⟨Machine.graphPrefix,fun a => Machine.runs_graphPrefix a.G _⟩

def edgeSize : WordQuery word (fun a => List.replicate a.G.m true) :=
  ⟨Machine.edgeCount,fun a => Machine.runs_edgeCount a.G _⟩

def afterGraph : WordQuery word (fun a => guideWord a.guide ++ ratWord a.budget) :=
  ⟨Machine.dropGraph,fun a => Machine.runs_dropGraph a.G _⟩

private lemma guide_flat (a : OracleInput) : guideWord a.guide = (List.ofFn a.guide).flatMap ratWord := by
  simp only [guideWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

def guideVector : WordQuery word (fun a => guideWord a.guide) :=
  (edgeSize.pair afterGraph).mapOutput Machine.takeRatWords fun a => by
    have h := Machine.runs_takeRatWords (List.ofFn a.guide) [a.budget]
    simpa only [List.length_ofFn,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,guide_flat] using h

def budgetField : WordQuery word (fun a => ratWord a.budget) :=
  (edgeSize.pair afterGraph).mapOutput Machine.dropRatWords fun a => by
    have h := Machine.runs_dropRatWords (List.ofFn a.guide) (ratWord a.budget) a.G.m (by simp)
    have hDrop : (List.ofFn a.guide).drop a.G.m = [] := List.drop_eq_nil_of_le (by simp)
    simpa only [hDrop,List.flatMap_nil,List.nil_append,guide_flat] using h

@[expose] def spend (a : OracleInput) : ℚ := ∑ e : E a.G, a.G.c e * a.guide e

lemma spend_eq (a : OracleInput) : (a.spend : ℝ) = a.G.z (realPoint a.guide) := by
  simp only [spend,Graph.z,Graph.spend,Rat.cast_sum,Rat.cast_mul,realPoint]
  symm
  refine sum_subset (subset_univ _) fun e _ he => ?_
  have hn : a.G.c e = 0 := by
    by_contra h
    exact he ((Graph.mem_links_iff a.G e).mpr h)
  simp only [hn,Rat.cast_zero,zero_mul]

def spendValue : WordQuery word (fun a => ratWord a.spend) :=
  let prices : WordQuery word (fun a => vectorWord a.G.c) :=
    ⟨Machine.graphPriceVector,fun a => Machine.runs_graphPriceVector a.G _⟩
  (edgeSize.pair (prices.pair guideVector)).mapOutput Machine.dotRat fun a => by
    have h := Machine.runs_dotRat a.G.c a.guide
    simpa only [lpDot_ofFn,vectorWord,← guide_flat,spend] using h

def budgetViolation : WordQuery word (fun a => [decide (a.budget < a.spend)]) :=
  (budgetField.append spendValue).mapOutput Machine.lessRat (fun a => Machine.runs_lessRat a.budget a.spend)

end OracleInput
end BoundedWeights
