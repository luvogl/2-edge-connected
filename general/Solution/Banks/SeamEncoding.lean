module

public import Solution.Banks.CycleSeams
import all Solution.Banks.CycleSeams
import all Solution.Banks.SeedEncoding
import all Solution.Banks.BlockEncoding
import Solution.Graph.ComponentEncoding
import Solution.Graph.DegreeEncoding
import Solution.Graph.DegreeTwoComponents
import Solution.Machines.MaskMinimum
import Solution.Machines.QueryFields
import Solution.Paths.InducedMask
import Mathlib.Tactic

/-! Scan the minimum selected label in each cycle component. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def cycleComponents : WordQuery SeedData.word (fun a =>
    wordBatch (List.ofFn fun v : V a.graph => setWord (a.graph.component a.labels v))) :=
  let raw := WordQuery.id SeedData.word
  (raw.left.append raw.right).mapOutput Machine.markedComponentMasks
    (fun a => Machine.runs_markedComponentMasks a.graph a.labels)

private def cachedSeamData (a : SeedData) : Word :=
  frameWord a.word (wordBatch (List.ofFn fun v : V a.graph => setWord (a.graph.component a.labels v)))

private def seamIndexWord (a : BlockIndex) : Word := frameWord (List.replicate a.2.val true) (cachedSeamData a.1)

private def seamBlock : WordQuery seamIndexWord (fun a => setWord (cycleBlock a.1.graph a.1.labels a.2)) :=
  let raw := WordQuery.id seamIndexWord
  let base := raw.right.left
  let endpoints := (raw.left.pair base).pipe blockEndpoints
  let comp := endpoints.left.batchLookup (n := fun a : BlockIndex => a.1.graph.n)
    (i := fun a => (a.1.graph.ends a.2).1)
    (record := fun a v => setWord (a.1.graph.component a.1.labels v)) raw.right.right
  (base.left.pair (base.right.pair comp)).mapOutput Machine.induceEdgeMask fun a => by
    let D := a.1.graph.component a.1.labels (a.1.graph.ends a.2).1
    have hD : D ∈ a.1.graph.components a.1.labels := (a.1.graph.mem_components_iff _ _).mpr ⟨_,rfl⟩
    have h := Machine.runs_induceEdgeMask a.1.graph a.1.labels D
    change Machine.induceEdgeMask.runs _ (setWord (a.1.graph.internal a.1.labels D)) at h
    simpa only [a.1.graph.internal_component_eq hD,cycleBlock,D] using h

private def seamBit : WordQuery seamIndexWord (fun a => [decide (a.2 ∈ cycleSeams a.1.graph a.1.labels)]) :=
  let raw := WordQuery.id seamIndexWord
  ((raw.left.pair seamBlock).mapOutput Machine.firstSelectedBit
    (fun a => Machine.runs_firstSelectedBit (cycleBlock a.1.graph a.1.labels a.2) a.2)).castOutput fun a => by
      congr 1
      apply decide_eq_decide.mpr
      have hh : a.2 ∈ cycleBlock a.1.graph a.1.labels a.2 ↔ a.2 ∈ a.1.labels := by
        rw [cycleBlock,a.1.graph.mem_componentEdges]
        exact and_iff_left ((a.1.graph.mem_component_iff _ _ _).mpr (a.1.graph.joined_refl _ _))
      simp only [firstSelected,cycleSeams,mem_filter,hh,not_exists,not_and,not_lt]

private def seamsQuery : WordQuery SeedData.word (fun a => setWord (cycleSeams a.graph a.labels)) :=
  let raw := WordQuery.id SeedData.word
  let cached : WordQuery SeedData.word cachedSeamData := raw.pair cycleComponents
  ((seedLabelTicks.pair cached).writeMask (n := fun a => a.graph.m) (dataWord := cachedSeamData)
    (p := fun a (e : E a.graph) => e ∈ cycleSeams a.graph a.labels) seamBit).castOutput
    (fun a => by congr 1; ext e; simp)

end WeightedECSS.Bank
