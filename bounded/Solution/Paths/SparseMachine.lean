module

public import Model
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.MaskOperations
import Solution.Machines.MaskSelection
import Solution.Machines.UnaryIndices
import Solution.Machines.WordFolds
import Solution.Paths.RetentionCheck
import Solution.Paths.SparseGreedy

/-! Run a polynomial-time deletion pass and emit the retained exterior mask. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

private def sparseState (G : Graph) (P X Y : Edges G) : Word :=
  frameWord (blockTableInput G P X) (setWord Y)

private noncomputable def pruneStep : Machine :=
  let state := Machine.keepFrameContext
  let context := state.compose Machine.keepFrameContext
  let Y := state.compose Machine.takeFramePayload
  let e := Machine.takeFramePayload.compose Machine.takeUnaryPrefix
  let smaller := (e.pairOutput Y).compose Machine.eraseMaskBit
  let graph := context.compose Machine.keepFrameContext
  let masks := context.compose Machine.takeFramePayload
  let P := masks.compose Machine.keepFrameContext
  let X := masks.compose Machine.takeFramePayload
  let args := graph.pairOutput (P.pairOutput (X.pairOutput smaller))
  let good := args.compose Machine.checkRetention
  context.pairOutput (Machine.selectMaskQuery good smaller Y)

private lemma runs_pruneStep (G : Graph) (P X Y : Edges G) (hp : G.forest P)
    (hx : X ⊆ G.exterior P) (hy : Y ⊆ X) (e : E G) :
    pruneStep.runs (frameWord (sparseState G P X Y) (unaryIndexWord e.val))
      (sparseState G P X (G.pruneLink P X Y e)) := by
  let context := blockTableInput G P X
  let state := sparseState G P X Y
  let label := unaryIndexWord e.val
  let w := frameWord state label
  let masks := frameWord (setWord P) (setWord X)
  have hState := Machine.runs_keepFrameContext state label
  have hContext := Machine.runs_compose _ _ _ _ _ hState (Machine.runs_keepFrameContext context (setWord Y))
  have hY := Machine.runs_compose _ _ _ _ _ hState (Machine.runs_takeFramePayload context (setWord Y))
  have hLabel := Machine.runs_takeFramePayload state label
  have hIndex := Machine.runs_takeUnaryPrefix e.val []
  have hIndex' : Machine.takeUnaryPrefix.runs label (List.replicate e.val true) := by
    simpa only [label,unaryIndexWord] using hIndex
  have he := Machine.runs_compose _ _ _ _ _ hLabel hIndex'
  have hSmall := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hY) (Machine.runs_eraseMaskBit Y e)
  have hg := Machine.runs_compose _ _ _ _ _ hContext (Machine.runs_keepFrameContext (graphWord G) masks)
  have hm := Machine.runs_compose _ _ _ _ _ hContext (Machine.runs_takeFramePayload (graphWord G) masks)
  have hP := Machine.runs_compose _ _ _ _ _ hm (Machine.runs_keepFrameContext (setWord P) (setWord X))
  have hX := Machine.runs_compose _ _ _ _ _ hm (Machine.runs_takeFramePayload (setWord P) (setWord X))
  have hArgs := Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hP
    (Machine.runs_pairOutput _ _ w _ _ hX hSmall))
  have hGood := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_checkRetention G P X (Y.erase e) hp hx
    ((erase_subset _ _).trans hy))
  have hChoice := Machine.runs_selectMaskQuery _ _ _ hGood hSmall hY (by simp [setWord])
  have hEq : (if decide (G.retained P X (Y.erase e)) then setWord (Y.erase e) else setWord Y) =
      setWord (G.pruneLink P X Y e) := by
    by_cases h : G.retained P X (Y.erase e)
    · simp only [pruneLink,decide_eq_true h,ite_true,ite_eq_left h]
    · simp only [pruneLink,decide_eq_false h,Bool.false_eq_true,ite_false,ite_eq_right h]
  rw [hEq] at hChoice
  exact Machine.runs_pairOutput _ _ w _ _ hContext hChoice

private lemma pruneTrace (G : Graph) (P X : Edges G) (hp : G.forest P) (hx : X ⊆ G.exterior P)
    (l : List (E G)) (Y : Edges G) (hy : Y ⊆ X) :
    WidthPreservingWordFold pruneStep (sparseState G P X Y) (l.map fun e => unaryIndexWord e.val)
      (sparseState G P X (l.foldl (G.pruneLink P X) Y)) := by
  induction l generalizing Y with
  | nil => exact .nil _
  | cons e l ih =>
    have hKeep : G.pruneLink P X Y e ⊆ Y := by
      unfold pruneLink
      split
      · exact erase_subset _ _
      · exact Subset.rfl
    refine .cons (runs_pruneStep G P X Y hp hx hy e) ?_ (ih _ (hKeep.trans hy))
    simp [sparseState,frameWord_length,setWord]

private noncomputable def prepareSparse : Machine :=
  let width := Machine.edgeCount
  let args := Machine.dropGraph
  let masks := (width.pairOutput args).compose Machine.frameCountedPrefix
  let graph := Machine.graphPrefix
  let X := masks.compose Machine.takeFramePayload
  let state := (graph.pairOutput masks).pairOutput X
  let jobs := width.compose Machine.listUnaryIndices
  state.pairOutput jobs

private lemma runs_prepareSparse (G : Graph) (P X : Edges G) :
    prepareSparse.runs (graphWord G ++ setWord P ++ setWord X)
      (frameWord (sparseState G P X X) (wordBatch ((List.finRange G.m).map fun e => unaryIndexWord e.val))) := by
  let suffix := setWord P ++ setWord X
  let input := graphWord G ++ suffix
  have hn := Machine.runs_edgeCount G suffix
  have hGraph := Machine.runs_graphPrefix G suffix
  have hArgs := Machine.runs_dropGraph G suffix
  have h := Machine.runs_frameCountedPrefix (setWord P) (setWord X)
  simp only [setWord,List.length_ofFn] at h
  have hm : Machine.frameCountedPrefix.runs (frameWord (List.replicate G.m true) suffix)
      (frameWord (setWord P) (setWord X)) := h
  have hMasks := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hn hArgs) hm
  have hX := Machine.runs_compose _ _ _ _ _ hMasks (Machine.runs_takeFramePayload (setWord P) (setWord X))
  have hState := Machine.runs_pairOutput _ _ input _ _ (Machine.runs_pairOutput _ _ input _ _ hGraph hMasks) hX
  have hL := Machine.runs_listUnaryIndices G.m
  have hMap : (List.range G.m).map unaryIndexWord = (List.finRange G.m).map (fun e => unaryIndexWord e.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [hMap] at hL
  simpa only [prepareSparse,input,suffix,sparseState,blockTableInput,List.append_assoc] using
    Machine.runs_pairOutput _ _ input _ _ hState (Machine.runs_compose _ _ _ _ _ hn hL)

noncomputable def Machine.sparseLinks : Machine :=
  prepareSparse.compose ((Machine.foldWords pruneStep).compose Machine.takeFramePayload)

theorem Machine.runs_sparseLinks (G : Graph) (P X : Edges G) (hp : G.paths P) (hx : X ⊆ G.exterior P) :
    ∃ Y, Machine.sparseLinks.runs (graphWord G ++ setWord P ++ setWord X) (setWord Y) ∧
      G.retained P X Y ∧ G.sparse P X Y := by
  let l := List.finRange G.m
  let Y := l.foldl (G.pruneLink P X) X
  refine ⟨Y,?_,prune_links_spec G P X hp hx⟩
  have h := Machine.runs_foldWords _ _ _ _ (pruneTrace G P X hp.1 hx l X Subset.rfl)
  exact Machine.runs_compose _ _ _ _ _ (runs_prepareSparse G P X)
    (Machine.runs_compose _ _ _ _ _ h (Machine.runs_takeFramePayload (blockTableInput G P X) (setWord Y)))

/-- Compute the sparse exterior retained subgraph. -/
theorem sparse_links : ∃ M : Machine, ∀ (G : Graph) (P X : Edges G),
    G.paths P → X ⊆ G.exterior P → ∃ Y, M.runs (graphWord G ++ setWord P ++ setWord X) (setWord Y) ∧
      G.retained P X Y ∧ G.sparse P X Y := ⟨Machine.sparseLinks,Machine.runs_sparseLinks⟩

end BoundedWeights
