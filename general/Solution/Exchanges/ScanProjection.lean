module

public import Solution.Exchanges.PackingLists
public import Solution.Optimization.RationalQueries
import Solution.Flow.DirectedReachEncoding
import Solution.Graph.Connectivity
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.FrameFields
import Solution.Machines.GraphRows
import Solution.Machines.GraphValues
import Solution.Machines.MaskOperations
import Solution.Machines.RationalComparison
import Solution.Optimization.RootedSpanningMachine
import Mathlib.Tactic

/-! Select the physical labels of a packing whose prices are at most a given threshold. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def Graph.belowPrice (G : Graph) (t : ℚ) : Edges G := univ.filter (fun e => G.c e ≤ t)

private abbrev PriceInput := Graph × ℚ

private def priceInputWord (a : PriceInput) : Word := frameWord (graphWord a.1) (ratWord a.2)

private abbrev PriceSlot := (a : PriceInput) × E a.1

private def priceSlotWord (a : PriceSlot) : Word := frameWord (List.replicate a.2.val true) (priceInputWord a.1)

private def priceSlot : WordQuery priceSlotWord (fun a => [decide (a.1.1.c a.2 ≤ a.1.2)]) :=
  let raw := WordQuery.id priceSlotWord
  let context := raw.right
  let table : WordQuery priceSlotWord (fun a => (List.ofFn a.1.1.c).flatMap ratWord) :=
    context.left.mapOutput Machine.graphPriceVector (fun a => by
      simpa only [List.append_nil,vectorWord] using Machine.runs_graphPriceVector a.1.1 [])
  let c := raw.left.ratAt table
  ((context.right.lessRat c).notBit).castOutput fun a => by
    simp only [List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,not_lt]

private def priceMaskQuery : WordQuery priceInputWord (fun a => setWord (a.1.belowPrice a.2)) :=
  let raw := WordQuery.id priceInputWord
  let n : WordQuery priceInputWord (fun a => List.replicate a.1.m true) :=
    raw.left.mapOutput Machine.edgeCount fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.1 []
  (n.pair raw).writeMask priceSlot

def Machine.priceMask : Machine := priceMaskQuery.machine

theorem Machine.runs_priceMask (G : Graph) (t : ℚ) :
    Machine.priceMask.runs (frameWord (graphWord G) (ratWord t)) (setWord (G.belowPrice t)) :=
  priceMaskQuery.runs ⟨G,t⟩

theorem Graph.cheapProj_eq (G : Graph) (D : Arcs G) (t : ℚ) :
    G.proj (G.cheapArcs D (t : ℝ)) = G.proj D ∩ G.belowPrice t := by
  ext e
  constructor
  · intro h
    obtain ⟨a,ha,hae⟩ := mem_image.mp h
    have ht := (mem_filter.mp ha).2
    exact mem_inter.mpr ⟨mem_image.mpr ⟨a,(mem_filter.mp ha).1,hae⟩,mem_filter.mpr
      ⟨mem_univ _,by rw [← hae]; exact_mod_cast ht⟩⟩
  · intro h
    obtain ⟨a,ha,hae⟩ := mem_image.mp (mem_inter.mp h).1
    have ht := (mem_filter.mp (mem_inter.mp h).2).2
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,by rw [hae]; exact_mod_cast ht⟩,hae⟩

@[expose] def cheapProjectionWord (G : Graph) (D : Arcs G) (t : ℚ) : Word :=
  frameFields [graphWord G,ratWord t] (G.arcsWord D)

def Machine.cheapProjection : Machine :=
  let graph := Machine.frameField 0
  let t := Machine.frameField 1
  let D := Machine.dropFrameFields 2
  let e := graph.compose Machine.edgeCount
  let all := (e.pairOutput D).compose Machine.projectArcs
  let cheap := (graph.pairOutput t).compose Machine.priceMask
  (all.pairOutput cheap).compose (Machine.zipMasks Bool.and)

theorem Machine.runs_cheapProjection (G : Graph) (D : Arcs G) (t : ℚ) :
    Machine.cheapProjection.runs (cheapProjectionWord G D t) (setWord (G.proj (G.cheapArcs D (t : ℝ)))) := by
  let fields := [graphWord G,ratWord t]
  let w := cheapProjectionWord G D t
  have hg := Machine.runs_frameField fields (G.arcsWord D) 0 (by simp [fields])
  have ht := Machine.runs_frameField fields (G.arcsWord D) 1 (by simp [fields])
  have hD := Machine.runs_dropFrameFields fields (G.arcsWord D) 2 (by simp [fields])
  change (Machine.frameField 0).runs w (graphWord G) at hg
  change (Machine.frameField 1).runs w (ratWord t) at ht
  change (Machine.dropFrameFields 2).runs w (G.arcsWord D) at hD
  have hE := Machine.runs_edgeCount G []
  rw [List.append_nil] at hE
  have hProj := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ (Machine.runs_compose _ _ _ _ _ hg hE) hD)
    (Machine.runs_projectArcs G D)
  have hc := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hg ht) (Machine.runs_priceMask G t)
  have hInt := Machine.runs_zipMasks Bool.and (setWord (G.proj D)) (setWord (G.belowPrice t)) (by simp [setWord])
  rw [zipMasks_setWord Bool.and (G.proj D) (G.belowPrice t) (G.proj (G.cheapArcs D (t : ℝ))) (by
    simp [G.cheapProj_eq,Bool.decide_and])] at hInt
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hProj hc) hInt

end WeightedECSS
