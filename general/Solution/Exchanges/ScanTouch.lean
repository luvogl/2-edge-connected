module

public import Solution.Exchanges.ScanCuts
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.RecordProducts
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic

/-! Sum the rational probability of support packings that touch a price component. -/

public section
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def scanTouchContext (G : Graph) (t : ℚ) (S : Shore G) : Word :=
  frameFields [graphWord G,ratWord t,setWord S] []

@[expose] def Graph.touchWeight (G : Graph) (w : Mix (Arcs G)) (t : ℚ) (S : Shore G) : ℚ :=
  (w.map fun a => if (G.cut (G.proj (G.cheapArcs a.1 (t : ℝ))) S).Nonempty then a.2 else 0).sum

theorem Graph.touchWeight_cast (G : Graph) (D : Arcs G) (w : Mix (Arcs G)) (t : ℚ) (S : Shore G)
    (hS : S ∈ G.priceParts D (t : ℝ)) :
    (G.touchWeight w t S : ℝ) = mean w (fun Y => if S ∈ G.touched D Y (t : ℝ) then 1 else 0) := by
  simp only [Graph.touchWeight,mean,Rat.cast_list_sum,List.map_map,Function.comp_def,Graph.touched,
    Finset.mem_filter,hS,true_and]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  split <;> simp_all

private def touchTerm : Machine :=
  let item := Machine.keepFrameContext
  let mask := item.compose Machine.keepFrameContext
  let weight := item.compose Machine.takeFramePayload
  let dataWord := Machine.takeFramePayload
  let graph := dataWord.compose (Machine.frameField 0)
  let t := dataWord.compose (Machine.frameField 1)
  let shore := dataWord.compose (Machine.frameField 2)
  let allowed := (graph.pairOutput (t.pairOutput mask)).compose Machine.cheapProjection
  let crosses := (graph.pairOutput (shore.pairOutput allowed)).compose Machine.scanCut
  (crosses.chooseQuery weight (Machine.constantWord (ratWord 0))).compose Machine.frameEntry

private theorem runs_touchTerm (G : Graph) (t : ℚ) (S : Shore G) (a : Arcs G × ℚ) :
    touchTerm.runs (frameWord (moveItem G a) (scanTouchContext G t S))
      (batchEntryWord (ratWord (if (G.cut (G.proj (G.cheapArcs a.1 (t : ℝ))) S).Nonempty then a.2 else 0))) := by
  let fields := [graphWord G,ratWord t,setWord S]
  let dataWord := scanTouchContext G t S
  let input := frameWord (moveItem G a) dataWord
  let A := G.proj (G.cheapArcs a.1 (t : ℝ))
  have hi := Machine.runs_keepFrameContext (moveItem G a) dataWord
  have hc := Machine.runs_takeFramePayload (moveItem G a) dataWord
  have hMask := Machine.runs_compose _ _ _ _ _ hi (Machine.runs_keepFrameContext (G.arcsWord a.1) (ratWord a.2))
  have hWeight := Machine.runs_compose _ _ _ _ _ hi (Machine.runs_takeFramePayload (G.arcsWord a.1) (ratWord a.2))
  have hG := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_frameField fields [] 0 (by simp [fields]))
  have hT := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_frameField fields [] 1 (by simp [fields]))
  have hS := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_frameField fields [] 2 (by simp [fields]))
  change (Machine.takeFramePayload.compose (Machine.frameField 0)).runs input (graphWord G) at hG
  change (Machine.takeFramePayload.compose (Machine.frameField 1)).runs input (ratWord t) at hT
  change (Machine.takeFramePayload.compose (Machine.frameField 2)).runs input (setWord S) at hS
  have hA := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ hG (Machine.runs_pairOutput _ _ input _ _ hT hMask))
    (Machine.runs_cheapProjection G a.1 t)
  have hCut := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ hG (Machine.runs_pairOutput _ _ input _ _ hS hA))
    (Machine.runs_scanCut G S A)
  let q := if (G.cut A S).Nonempty then a.2 else 0
  have hr := Machine.runs_chooseQuery _ _ _ (out := ratWord q) hCut
    (fun h => by simpa only [q,ite_eq_left (of_decide_eq_true h)] using hWeight)
    (fun h => by simpa only [q,ite_eq_right (of_decide_eq_false h)] using Machine.runs_constantWord input (ratWord 0))
  have he : Machine.frameEntry.runs (ratWord q) (batchEntryWord (ratWord q)) := by
    simpa only [frameWord,batchEntryWord,List.append_nil] using Machine.runs_frameEntry (ratWord q)
  exact Machine.runs_compose _ _ _ _ _ hr he

def Machine.touchWeight : Machine := (Machine.mapSharedRecords touchTerm).compose Machine.sumRat

theorem Machine.runs_touchWeight (G : Graph) (w : Mix (Arcs G)) (t : ℚ) (S : Shore G) :
    Machine.touchWeight.runs (frameWord (scanTouchContext G t S) (wordBatch (w.map (moveItem G))))
      (ratWord (G.touchWeight w t S)) := by
  let values := w.map fun a => if (G.cut (G.proj (G.cheapArcs a.1 (t : ℝ))) S).Nonempty then a.2 else 0
  have hr := Machine.runs_mapSharedRecords touchTerm (scanTouchContext G t S) w (moveItem G)
    (fun a => batchEntryWord (ratWord (if (G.cut (G.proj (G.cheapArcs a.1 (t : ℝ))) S).Nonempty then a.2 else 0)))
    (fun a _ => runs_touchTerm G t S a)
  have h : w.flatMap (fun a => batchEntryWord (ratWord (if (G.cut (G.proj (G.cheapArcs a.1 (t : ℝ))) S).Nonempty then a.2 else 0))) =
      wordBatch (values.map ratWord) := by
    simp only [wordBatch,values,List.map_map,List.flatMap_map,Function.comp_def]
  rw [h] at hr
  exact Machine.runs_compose _ _ _ _ _ hr (Machine.runs_sumRat values)

end WeightedECSS
