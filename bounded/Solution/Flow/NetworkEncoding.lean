module

public import Solution.Flow.AugmentingFlow
public import Solution.Machines.Framing
public import Solution.Machines.Batch
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.RationalSums
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! A finite directed network encoded with endpoint labels and rational capacities. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Flow

structure Network where
  n : ℕ
  m : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n
  capacity : Fin m → ℚ
  nonneg : ∀ e, 0 ≤ capacity e

abbrev Vertex (N : Network) := Fin N.n
abbrev Label (N : Network) := Fin N.m

@[expose] def Network.forwardRow (N : Network) (e : Label N) : Word :=
  frameWord (List.replicate (N.tail e).val true)
    (frameWord (List.replicate (N.head e).val true) (ratWord (N.capacity e)))

@[expose] def Network.table (N : Network) : Word := wordBatch (List.ofFn N.forwardRow)

@[expose] def Network.flowWord (N : Network) (f : Label N → ℚ) : Word := wordBatch (List.ofFn (ratWord ∘ f))

@[expose] def Network.input (N : Network) (s t : Vertex N) : Word :=
  frameWord (List.replicate N.n true) (frameWord (List.replicate N.m true)
    (frameWord (List.replicate s.val true) (frameWord (List.replicate t.val true) N.table)))

@[expose] def Network.arcLabels (N : Network) : List (Label N × Bool) :=
  (List.ofFn fun e : Label N => (e,false)) ++ (List.ofFn fun e : Label N => (e,true))

lemma Network.mem_arcLabels (N : Network) (a : Label N × Bool) : a ∈ N.arcLabels := by
  obtain ⟨e,b⟩ := a
  cases b <;> simp [arcLabels,List.mem_ofFn]

@[expose] def Network.residualRow (N : Network) (f : Label N → ℚ) (a : Label N × Bool) : Word :=
  frameWord (List.replicate (residualTail N.tail N.head a).val true)
    (frameWord (List.replicate (residualHead N.tail N.head a).val true) (ratWord (residualCapacity N.capacity f a)))

@[expose] def Network.residualTable (N : Network) (f : Label N → ℚ) : Word :=
  wordBatch (N.arcLabels.map (N.residualRow f))

private noncomputable def residualRowMachine (reverse : Bool) : Machine :=
  let i := Machine.keepFrameContext
  let payload := Machine.takeFramePayload
  let rows := payload.compose Machine.keepFrameContext
  let flow := payload.compose Machine.takeFramePayload
  let row := (i.pairOutput rows).compose Machine.batchAt
  let a := row.compose Machine.keepFrameContext
  let remaining := row.compose Machine.takeFramePayload
  let b := remaining.compose Machine.keepFrameContext
  let c := remaining.compose Machine.takeFramePayload
  let f := (i.pairOutput flow).compose Machine.batchAt
  let record := if reverse then b.pairOutput (a.pairOutput f)
    else a.pairOutput (b.pairOutput ((c.pairOutput f).compose Machine.subtractNonnegativeRat))
  record.compose Machine.frameEntry

private lemma runs_residualRowMachine (N : Network) (f : Label N → ℚ)
    (hf : ∀ e, 0 ≤ f e ∧ f e ≤ N.capacity e) (e : Label N) (reverse : Bool) :
    (residualRowMachine reverse).runs (frameWord (List.replicate e.val true) (frameWord N.table (N.flowWord f)))
      (batchEntryWord (N.residualRow f (e,reverse))) := by
  let i := List.replicate e.val true
  let flow := N.flowWord f
  let args := frameWord N.table flow
  let w := frameWord i args
  let a := List.replicate (N.tail e).val true
  let b := List.replicate (N.head e).val true
  let c := ratWord (N.capacity e)
  let v := ratWord (f e)
  have hi := Machine.runs_keepFrameContext i args
  have hp := Machine.runs_takeFramePayload i args
  have hs := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_keepFrameContext N.table flow)
  have hF := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_takeFramePayload N.table flow)
  have hAt := Machine.runs_batchAt (List.ofFn N.forwardRow) e.val (by simp)
  have hFlow := Machine.runs_batchAt (List.ofFn (ratWord ∘ f)) e.val (by simp)
  simp only [List.getElem_ofFn,Function.comp_def,Fin.eta] at hAt hFlow
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hs) hAt
  have hv := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hF) hFlow
  have ha := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_keepFrameContext a (frameWord b c))
  have hr := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_takeFramePayload a (frameWord b c))
  have hb := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext b c)
  have hc := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_takeFramePayload b c)
  have ho (p : Word) : Machine.frameEntry.runs p (batchEntryWord p) := by
    simpa only [frameWord,batchEntryWord,List.append_nil] using Machine.runs_frameEntry p
  cases reverse
  · have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hc hv)
      (Machine.runs_subtractNonnegativeRat (N.capacity e) (f e) (hf e).1 (hf e).2)
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ ha (Machine.runs_pairOutput _ _ w _ _ hb h)) (ho _)
  · exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hb (Machine.runs_pairOutput _ _ w _ _ ha hv)) (ho _)

noncomputable def _root_.BoundedWeights.Machine.flowResidualTable : Machine :=
  (Machine.indexedBatch (residualRowMachine false)).concatOutput (Machine.indexedBatch (residualRowMachine true))

theorem _root_.BoundedWeights.Machine.runs_flowResidualTable (N : Network) (f : Label N → ℚ)
    (hf : ∀ e, 0 ≤ f e ∧ f e ≤ N.capacity e) :
    Machine.flowResidualTable.runs (frameWord (List.replicate N.m true) (frameWord N.table (N.flowWord f)))
      (N.residualTable f) := by
  let args := frameWord N.table (N.flowWord f)
  have h (b : Bool) := Machine.runs_indexedBatch (residualRowMachine b) N.m args _ (runs_residualRowMachine N f hf · b)
  have hRun := Machine.runs_concatOutput _ _ _ _ _ (h false) (h true)
  simpa only [Machine.flowResidualTable,Network.residualTable,Network.arcLabels,wordBatch,List.map_append,
    List.flatMap_append,List.flatMap_def,List.map_ofFn,Function.comp_def,List.flatten_append,args] using hRun

end BoundedWeights.Flow
