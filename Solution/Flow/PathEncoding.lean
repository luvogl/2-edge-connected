module

public import Solution.Flow.PathTrace
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Read the residual walk from the network's descending search layers. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.Flow

private def pathInput (N : Network) (f : Label N → ℚ) (t : Vertex N) : Word :=
  frameWord (List.replicate N.n true) (frameWord (N.residualData f) (N.layerTable f t))

private noncomputable def readPathJob : Machine :=
  let i := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let n := args.compose Machine.keepFrameContext
  let tableArgs := args.compose Machine.takeFramePayload
  let dataWord := tableArgs.compose Machine.keepFrameContext
  let layers := tableArgs.compose Machine.takeFramePayload
  let layer := (i.pairOutput layers).compose Machine.batchAt
  let arcCount := dataWord.compose Machine.keepFrameContext
  let pad := (n.concatOutput arcCount).compose (Machine.mapWord (fun _ => [true,true]) [true])
  (layer.pairOutput (dataWord.pairOutput pad)).compose (Machine.frameEntry.compose (Machine.reverseAppend []))

private lemma pathPadding_flatMap (k : ℕ) :
    (List.replicate k true).flatMap (fun _ => [true,true]) = List.replicate (2*k) true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.flatMap_cons,ih,Nat.mul_succ,Nat.add_comm (2*k),List.replicate_add]
    rfl

private lemma runs_readPathJob (N : Network) (f : Label N → ℚ) (t : Vertex N) (i : Fin N.n) :
    readPathJob.runs (frameWord (List.replicate i.val true) (pathInput N f t))
      (batchEntryWord (N.pathJob f t i.val)).reverse := by
  let k := List.replicate i.val true
  let n := List.replicate N.n true
  let args := pathInput N f t
  let w := frameWord k args
  have hi := Machine.runs_keepFrameContext k args
  have ha := Machine.runs_takeFramePayload k args
  have hn := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext n (frameWord (N.residualData f) (N.layerTable f t)))
  have ht := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload n (frameWord (N.residualData f) (N.layerTable f t)))
  have hd := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_keepFrameContext (N.residualData f) (N.layerTable f t))
  have hl := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_takeFramePayload (N.residualData f) (N.layerTable f t))
  have hrow := Machine.runs_batchAt (List.ofFn (fun j : Fin (N.n+1) => N.layerWord f t j.val)) i.val (by simp)
  simp only [List.getElem_ofFn] at hrow
  have hLayer := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hl) hrow
  have hArc := Machine.runs_compose _ _ _ _ _ hd
    (Machine.runs_keepFrameContext (List.replicate N.arcLabels.length true) (N.residualTable f))
  have hPad := Machine.runs_mapWord (fun _ => [true,true]) [true] (n ++ List.replicate N.arcLabels.length true)
  simp only [n,List.replicate_append_replicate,pathPadding_flatMap,← List.replicate_succ',Nat.mul_add] at hPad
  have hPad' : (Machine.mapWord (fun _ => [true,true]) [true]).runs
      (n ++ List.replicate N.arcLabels.length true) N.pathPadding := by
    simpa only [n,List.replicate_append_replicate,Network.pathPadding] using hPad
  have hPadOut := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hn hArc) hPad'
  have hJob := Machine.runs_pairOutput _ _ w _ _ hLayer (Machine.runs_pairOutput _ _ w _ _ hd hPadOut)
  have hEntry : Machine.frameEntry.runs (N.pathJob f t i.val) (batchEntryWord (N.pathJob f t i.val)) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (N.pathJob f t i.val)
  have hRev := Machine.runs_reverseAppend [] (batchEntryWord (N.pathJob f t i.val))
  rw [List.append_nil] at hRev
  exact Machine.runs_compose _ _ _ _ _ hJob (Machine.runs_compose _ _ _ _ _ hEntry hRev)

private noncomputable def pathJobs : Machine :=
  (Machine.keepFrameContext.pairOutput Machine.identityWord).compose ((Machine.indexedBatch readPathJob).compose (Machine.reverseAppend []))

private lemma runs_pathJobs (N : Network) (f : Label N → ℚ) (t : Vertex N) :
    pathJobs.runs (pathInput N f t) (wordBatch (((List.range N.n).reverse).map (N.pathJob f t))) := by
  let args := pathInput N f t
  let entry (k : ℕ) := batchEntryWord (N.pathJob f t k)
  let jobs := wordBatch (((List.range N.n).reverse).map (N.pathJob f t))
  have hp := Machine.runs_pairOutput _ _ args _ _
    (Machine.runs_keepFrameContext (List.replicate N.n true) (frameWord (N.residualData f) (N.layerTable f t))) (Machine.runs_identityWord args)
  have hBatch := Machine.runs_indexedBatch readPathJob N.n args (fun i => (entry i.val).reverse) (runs_readPathJob N f t)
  have hRange : List.ofFn (fun i : Fin N.n => i.val) = List.range N.n := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  have hout : (List.ofFn fun i : Fin N.n => (entry i.val).reverse).flatten = jobs.reverse := by
    change (List.ofFn ((List.reverse ∘ entry) ∘ (Fin.val : Fin N.n → ℕ))).flatten = _
    rw [← List.map_ofFn,hRange,List.flatten_eq_flatMap,List.flatMap_map]
    simp only [id_eq,Function.comp_def,jobs,wordBatch,List.flatMap_map,List.flatMap_reverse,entry,List.reverse_reverse]
  rw [hout] at hBatch
  have hRev := Machine.runs_reverseAppend [] jobs.reverse
  rw [List.reverse_reverse,List.append_nil] at hRev
  exact Machine.runs_compose _ _ _ _ _ hp (Machine.runs_compose _ _ _ _ _ hBatch hRev)

@[expose] def Network.residualPath (N : Network) (f : Label N → ℚ) (s t : Vertex N) : List (Label N × Bool) :=
  if s ∈ residualLayer N.tail N.head N.capacity f t N.n then
    (findResidualWalk N.tail N.head N.capacity f N.arcLabels t N.n s).getD []
  else []

private noncomputable def sourceReachesSink : Machine :=
  let s := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let n := args.compose Machine.keepFrameContext
  let layers := (args.compose Machine.takeFramePayload).compose Machine.takeFramePayload
  let lastLayer := (n.pairOutput layers).compose Machine.batchAt
  (s.pairOutput lastLayer).compose Machine.bitAt

private lemma runs_sourceReachesSink (N : Network) (f : Label N → ℚ) (s t : Vertex N) :
    sourceReachesSink.runs (frameWord (List.replicate s.val true) (pathInput N f t))
      [decide (s ∈ residualLayer N.tail N.head N.capacity f t N.n)] := by
  let S := List.replicate s.val true
  let n := List.replicate N.n true
  let args := pathInput N f t
  let tables := frameWord (N.residualData f) (N.layerTable f t)
  let w := frameWord S args
  have hs := Machine.runs_keepFrameContext S args
  have ha := Machine.runs_takeFramePayload S args
  have hn := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext n tables)
  have ht := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload n tables)
  have hl := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_takeFramePayload (N.residualData f) (N.layerTable f t))
  have hAt := Machine.runs_batchAt (List.ofFn (fun j : Fin (N.n+1) => N.layerWord f t j.val)) N.n (by simp)
  simp only [List.getElem_ofFn] at hAt
  have hLayer := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hn hl) hAt
  let U := residualLayer N.tail N.head N.capacity f t N.n
  have hBit := Machine.runs_bitAt (setWord U) s.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hBit
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hs hLayer) hBit

noncomputable def _root_.BoundedWeights.Machine.residualPath : Machine :=
  let state := Machine.keepFrameContext.compose Machine.frameEntry
  let jobs := Machine.takeFramePayload.compose pathJobs
  sourceReachesSink.runWhen ((state.pairOutput jobs).compose Machine.traceResidualPath)

theorem _root_.BoundedWeights.Machine.runs_residualPath (N : Network) (f : Label N → ℚ) (s t : Vertex N) :
    Machine.residualPath.runs (frameWord (List.replicate s.val true) (frameWord (List.replicate N.n true)
      (frameWord (N.residualData f) (N.layerTable f t)))) (N.pathWord (N.residualPath f s t)) := by
  let S := List.replicate s.val true
  let args := pathInput N f t
  let w := frameWord S args
  have hReach := runs_sourceReachesSink N f s t
  have hs := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext S args) (Machine.runs_frameEntry S)
  have hj := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload S args) (runs_pathJobs N f t)
  have hPrep := Machine.runs_pairOutput _ _ w _ _ hs hj
  have hBranch (h : s ∈ residualLayer N.tail N.head N.capacity f t N.n) :
      (((Machine.keepFrameContext.compose Machine.frameEntry).pairOutput (Machine.takeFramePayload.compose pathJobs)).compose
        Machine.traceResidualPath).runs w (N.pathWord (N.residualPath f s t)) := by
    obtain ⟨P,hP,-⟩ := find_residual_walk_spec N.tail N.head N.capacity f N.arcLabels N.mem_arcLabels t N.n s h
    rw [Network.residualPath,ite_eq_left h,hP,Option.getD_some]
    exact Machine.runs_compose _ _ _ _ _ hPrep (Machine.runs_traceResidualPath N f s t h P hP)
  have hOut := Machine.runs_runWhen _ _ hReach (fun h => hBranch (of_decide_eq_true h))
  by_cases h : s ∈ residualLayer N.tail N.head N.capacity f t N.n
  · simpa only [Machine.residualPath,pathInput,h,decide_true,ite_true] using hOut
  · simpa only [Machine.residualPath,pathInput,h,decide_false,Bool.false_eq_true,ite_false,Network.residualPath,
      Network.pathWord,List.map_nil,wordBatch,List.flatMap_nil] using hOut

end BoundedWeights.Flow
