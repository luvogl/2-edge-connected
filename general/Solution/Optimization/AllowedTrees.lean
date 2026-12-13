module

public import Solution.Optimization.RootedSpanningMachine
import Solution.Exchanges.RankDefect
import Solution.Graph.Connectivity
import Solution.Graph.SpanningForest
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphValues
import Mathlib.Tactic

/-! Minimize original prices on a supplied edge mask, starting from a specified free forest. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

open Graph

def Machine.minimumAllowedTree : Machine :=
  let graph := Machine.keepFrameContext
  let masks := Machine.takeFramePayload
  let prices := graph.compose Machine.graphPriceVector
  (graph.pairOutput (prices.pairOutput masks)).compose Machine.minimumSpanning

theorem Machine.runs_minimumAllowedTree (G : Graph) (S F : Edges G) (hn : 0 < G.n) (hF : G.forest F)
    (hFS : F ⊆ S) (hZero : ∀ e ∈ F, G.c e = 0) (hS : ∀ u v, G.joined S u v) :
    ∃ T, Machine.minimumAllowedTree.runs (frameWord (graphWord G) (frameWord (setWord S) (setWord F))) (setWord T) ∧
      G.tree T ∧ F ⊆ T ∧ T ⊆ S ∧ ∀ U, G.tree U → U ⊆ S → G.price T ≤ G.price U := by
  let masks := frameWord (setWord S) (setWord F)
  let w := frameWord (graphWord G) masks
  obtain ⟨U,_,hs,hu⟩ := G.exists_tree_extension hF hFS hS
  have hp : Machine.graphPriceVector.runs (graphWord G) (vectorWord G.c) := by
    simpa only [List.append_nil] using Machine.runs_graphPriceVector G []
  have hg := Machine.runs_keepFrameContext (graphWord G) masks
  have hm := Machine.runs_takeFramePayload (graphWord G) masks
  have hs' := Machine.runs_pairOutput _ _ w _ _ hg
    (Machine.runs_pairOutput _ _ w _ _ (Machine.runs_compose _ _ _ _ _ hg hp) hm)
  obtain ⟨T,hT,h⟩ := Machine.runs_minimumSpanning G hn S F G.c G.nonneg hF hFS hZero ⟨U,hu,hs⟩
  exact ⟨T,Machine.runs_compose _ _ _ _ _ hs' hT,h⟩

theorem Graph.optimal_packing_tree_price (G : Graph) (D : Arcs G) (T : Edges G)
    (hT : G.tree T) (hTD : T ⊆ G.proj D)
    (hopt : ∀ U, G.tree U → U ⊆ G.proj D → G.price T ≤ G.price U) :
    G.packingMST D = (G.price T : ℝ) := by
  unfold packingMST
  have hmem : (G.price T : ℝ) ∈ {v | ∃ T ⊆ G.proj D, G.tree T ∧ v = (G.price T : ℝ)} := ⟨T,hTD,hT,rfl⟩
  apply le_antisymm
  · apply csInf_le _ hmem
    refine ⟨0,?_⟩
    rintro a ⟨U,_,_,rfl⟩
    have h : 0 ≤ G.price U := sum_nonneg fun e _ => G.nonneg e
    exact_mod_cast h
  · apply le_csInf ⟨_,hmem⟩
    rintro a ⟨U,hUD,hU,rfl⟩
    exact_mod_cast hopt U hU hUD

end WeightedECSS
