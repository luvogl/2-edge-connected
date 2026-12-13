module

public import Solution.Exchanges.LiftedPrices
public import Solution.Optimization.RationalMaximum
import Solution.Graph.DegreeEncoding
import Solution.Graph.PathEncoding
import Solution.Machines.GraphRows
import Solution.Machines.GraphValues
import Mathlib.Tactic

/-! Raise the price of each label to the maximum price on its tree path. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private structure LiftInput where
  G : Graph
  T : Edges G

private def LiftInput.word (a : LiftInput) : Word := frameWord (graphWord a.G) (setWord a.T)

private abbrev LiftSlot := (a : LiftInput) × E a.G

private def liftSlotWord (a : LiftSlot) : Word := frameWord (List.replicate a.2.val true) a.1.word

private def pathQuery : WordQuery liftSlotWord (fun a => setWord (a.1.G.route a.1.T a.2)) :=
  let raw := WordQuery.id liftSlotWord
  let endpoints : WordQuery liftSlotWord (fun a => frameWord (List.replicate (a.1.G.ends a.2).1.val true)
      (List.replicate (a.1.G.ends a.2).2.val true)) :=
    (raw.left.pair raw.right.left).mapOutput Machine.edgeEndpointsAt fun a =>
      Machine.runs_edgeEndpointsAt a.1.G a.2
  (endpoints.left.pair (endpoints.right.pair raw.right)).mapOutput Machine.pathMaskAt fun a =>
    Machine.runs_pathMaskAt a.1.G a.1.T (a.1.G.ends a.2).1 (a.1.G.ends a.2).2

private def pathPrices (a : LiftSlot) : List ℚ :=
  List.ofFn fun e : E a.1.G => if e ∈ a.1.G.route a.1.T a.2 then a.1.G.c e else 0

private theorem path_max (a : LiftSlot) :
    (pathPrices a).foldl max (a.1.G.c a.2) = a.1.G.liftedPrices a.1.T a.2 := by
  let G := a.1.G
  let T := a.1.T
  let e := a.2
  let b := G.bottleneck T e
  let p := (pathPrices a).foldl max (G.c e)
  obtain ⟨hp,hmax⟩ : p ∈ G.c e :: pathPrices a ∧ ∀ x ∈ G.c e :: pathPrices a, x ≤ p :=
    foldMax_spec (pathPrices a) (G.c e)
  have h0 : (0 : ℚ) ≤ p := (G.nonneg e).trans (hmax _ List.mem_cons_self)
  change p = max (G.c e) b
  apply le_antisymm
  · rcases List.mem_cons.mp hp with he | hp
    · rw [he]; exact le_max_left _ _
    · obtain ⟨f,he⟩ := List.mem_ofFn.mp hp
      by_cases hf : f ∈ G.route T e
      · rw [ite_eq_left hf] at he
        rw [← he]
        exact (le_max' _ _ (mem_insert_of_mem (mem_image_of_mem G.c hf))).trans (le_max_right (G.c e) b)
      · rw [ite_eq_right hf] at he
        rw [← he]
        exact (G.nonneg e).trans (le_max_left _ _)
  · apply max_le (hmax _ List.mem_cons_self)
    apply max'_le
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact h0
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp hq
      exact hmax _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨f,ite_eq_left hf⟩))

private def pathPriceContext (a : LiftSlot) : Word :=
  frameWord (graphWord a.1.G) (setWord (a.1.G.route a.1.T a.2))

private abbrev PathPriceSlot := (a : LiftSlot) × E a.1.G

private def pathPriceWord (a : PathPriceSlot) : Word := frameWord (List.replicate a.2.val true) (pathPriceContext a.1)

private def pathPrice : WordQuery pathPriceWord (fun a =>
    ratWord (if a.2 ∈ a.1.1.G.route a.1.1.T a.1.2 then a.1.1.G.c a.2 else 0)) :=
  let raw := WordQuery.id pathPriceWord
  let prices : WordQuery pathPriceWord (fun a => (List.ofFn a.1.1.G.c).flatMap ratWord) :=
    raw.right.left.mapOutput Machine.graphPriceVector (fun a => by
      simpa only [List.append_nil,vectorWord] using Machine.runs_graphPriceVector a.1.1.G [])
  let c := raw.left.ratAt prices
  let selected := raw.left.maskBit raw.right.right
  (selected.choose c (WordQuery.const pathPriceWord (ratWord 0))).castOutput fun a => by
    by_cases h : a.2 ∈ a.1.1.G.route a.1.1.T a.1.2 <;> simp [h]

set_option maxHeartbeats 650000 in
private def liftedSlot : WordQuery liftSlotWord (fun a => ratWord (a.1.G.liftedPrices a.1.T a.2)) :=
  let raw := WordQuery.id liftSlotWord
  let graph := raw.right.left
  let count : WordQuery liftSlotWord (fun a => List.replicate a.1.G.m true) :=
    graph.mapOutput Machine.edgeCount (fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.1.G [])
  let dataWord : WordQuery liftSlotWord pathPriceContext := graph.pair pathQuery
  let intervals := (count.pair dataWord).indexedFramed (dataWord := pathPriceContext)
    (entry := fun a k => ratWord (if k ∈ a.1.G.route a.1.T a.2 then a.1.G.c k else 0)) pathPrice
  let rows : WordQuery liftSlotWord (fun a => wordBatch ((pathPrices a).map ratWord)) :=
    intervals.castOutput fun a => by simp only [pathPrices,List.map_ofFn,Function.comp_def]
  let prices : WordQuery liftSlotWord (fun a => (List.ofFn a.1.G.c).flatMap ratWord) :=
    graph.mapOutput Machine.graphPriceVector (fun a => by
      simpa only [List.append_nil,vectorWord] using Machine.runs_graphPriceVector a.1.G [])
  let initial := raw.left.ratAt prices
  (initial.pair rows).mapOutput Machine.maximumRat fun a => by
    have h := Machine.runs_maximumRat (pathPrices a) (a.1.G.c a.2)
    rwa [path_max a] at h

private def liftedPriceQuery : WordQuery LiftInput.word (fun a => guideWord (a.G.liftedPrices a.T)) :=
  let raw := WordQuery.id LiftInput.word
  let count : WordQuery LiftInput.word (fun a => List.replicate a.G.m true) :=
    raw.left.mapOutput Machine.edgeCount (fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.G [])
  (count.pair raw).indexed (dataWord := LiftInput.word) (entry := fun a e => ratWord (a.G.liftedPrices a.T e)) liftedSlot

def Machine.liftedPrices : Machine := liftedPriceQuery.machine

theorem Machine.runs_liftedPrices (G : Graph) (T : Edges G) :
    Machine.liftedPrices.runs (frameWord (graphWord G) (setWord T)) (guideWord (G.liftedPrices T)) :=
  liftedPriceQuery.runs ⟨G,T⟩

end WeightedECSS
