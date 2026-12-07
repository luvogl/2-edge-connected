module

public import Solution.Graph.ComponentEncoding
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryLookups

/-! Query connectivity between two unary vertex labels in an encoded edge mask. -/

public section
set_option autoImplicit false

namespace BoundedWeights

noncomputable def Machine.graphJoin : Machine :=
  let u := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let v := args.compose Machine.keepFrameContext
  let dataWord := args.compose Machine.takeFramePayload
  let graph := dataWord.compose Machine.keepFrameContext
  let mask := dataWord.compose Machine.takeFramePayload
  let components := (graph.concatOutput mask).compose Machine.markedComponentMasks
  let row := (u.pairOutput components).compose Machine.batchAt
  (v.pairOutput row).compose Machine.bitAt

theorem Machine.runs_graphJoin (G : Graph) (A : Edges G) (u v : V G) :
    Machine.graphJoin.runs (frameWord (List.replicate u.val true)
      (frameWord (List.replicate v.val true) (frameWord (graphWord G) (setWord A))))
      [decide (v ∈ G.component A u)] := by
  let dataWord := frameWord (graphWord G) (setWord A)
  let uLabel := List.replicate u.val true
  let vLabel := List.replicate v.val true
  let args := frameWord vLabel dataWord
  let input := frameWord uLabel args
  have hu := Machine.runs_keepFrameContext uLabel args
  have ha := Machine.runs_takeFramePayload uLabel args
  have hv := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext vLabel dataWord)
  have hd := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload vLabel dataWord)
  have hg := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext (graphWord G) (setWord A))
  have hm := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload (graphWord G) (setWord A))
  have hc := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hg hm) (Machine.runs_markedComponentMasks G A)
  have hr := Machine.runs_batchAt (List.ofFn fun a : V G => setWord (G.component A a)) u.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hr
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hu hc) hr
  have hBit := Machine.runs_bitAt (setWord (G.component A u)) v.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hBit
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hv hRow) hBit

end BoundedWeights
