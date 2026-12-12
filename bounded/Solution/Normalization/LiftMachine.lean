module

public import Model
public import Solution.Normalization.LiftInput
import Solution.Graph.FreeEncoding
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.BoundedIndices
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskOperations
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Solution.Normalization.Cuts

/-! Lift a purchase by its labelled edge map and add the original free edges. -/

public section
set_option autoImplicit false
open Finset

namespace BoundedWeights

open Graph

private noncomputable def mappedSelection : Machine :=
  let target := Machine.keepFrameContext
  let dataWord := Machine.takeFramePayload
  let origin := dataWord.compose Machine.keepFrameContext
  let args := dataWord.compose Machine.takeFramePayload
  let payload := args.compose Machine.takeFramePayload
  let available := payload.compose Machine.keepFrameContext
  let bank := payload.compose Machine.takeFramePayload
  let mask := bank.compose Machine.keepFrameContext
  let records := bank.compose Machine.takeFramePayload
  let selected := (target.pairOutput mask).compose Machine.bitAt
  let label := (target.pairOutput records).compose Machine.natWordAt
  let unary := (label.concatOutput available).compose
    (boundedBinaryIndexMachine.compose (Machine.takeUnaryPrefix.compose (Machine.reverseAppend [false])))
  let originIndex := origin.compose (Machine.reverseAppend [false])
  selected.andQuery (unary.equalUnaryQuery originIndex)

private lemma runs_mappedSelection (G N : Graph) (R : Reduction G N) (A : Edges N) (e : E G) (i : E N) :
    mappedSelection.runs (frameWord (List.replicate i.val true)
      (frameWord (List.replicate e.val true) (liftArgs G N R A))) [decide (i ∈ A ∧ R.edge i = e)] := by
  let labels := (liftEdgeLabels R).flatMap natWord
  let bank := frameWord (setWord A) labels
  let available := List.replicate G.m true
  let payload := frameWord available bank
  let args := liftArgs G N R A
  let origin := List.replicate e.val true
  let target := List.replicate i.val true
  let dataWord := frameWord origin args
  let input := frameWord target dataWord
  have hTarget := Machine.runs_keepFrameContext target dataWord
  have hData := Machine.runs_takeFramePayload target dataWord
  have hOrigin := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_keepFrameContext origin args)
  have hArgs := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_takeFramePayload origin args)
  have hPayload := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_takeFramePayload (List.replicate N.m true) payload)
  have hAvailable := Machine.runs_compose _ _ _ _ _ hPayload (Machine.runs_keepFrameContext available bank)
  have hBank := Machine.runs_compose _ _ _ _ _ hPayload (Machine.runs_takeFramePayload available bank)
  have hMask := Machine.runs_compose _ _ _ _ _ hBank (Machine.runs_keepFrameContext (setWord A) labels)
  have hRecords := Machine.runs_compose _ _ _ _ _ hBank (Machine.runs_takeFramePayload (setWord A) labels)
  have hBit := Machine.runs_bitAt (setWord A) i.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hBit
  have hSelected := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hTarget hMask) hBit
  have hNat := Machine.runs_natWordAt (liftEdgeLabels R) [] i.val (by simp [liftEdgeLabels])
  simp only [liftEdgeLabels,List.getElem_ofFn,Fin.eta,List.append_nil] at hNat
  have hLabel := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hTarget hRecords) hNat
  have hBound : (R.edge i).val ≤ available.length := by simp [available]
  have hIndex : unaryIndexWord (R.edge i).val ++ available =
      List.replicate (R.edge i).val true ++ false :: available := by simp [unaryIndexWord,List.append_assoc]
  have hTail := Machine.runs_boundedBinaryIndex (R.edge i).val available hBound
  rw [hIndex] at hTail
  have hEncode := Machine.runs_reverseAppend [false] (List.replicate (R.edge i).val true)
  rw [List.reverse_replicate,← unaryIndexWord] at hEncode
  have hUnary := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hLabel hAvailable)
    (Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_compose _ _ _ _ _
      (Machine.runs_takeUnaryPrefix (R.edge i).val available) hEncode))
  have hReverse := Machine.runs_reverseAppend [false] origin
  rw [show origin.reverse ++ [false] = unaryIndexWord e.val by simp [origin,unaryIndexWord]] at hReverse
  have hOriginIndex := Machine.runs_compose _ _ _ _ _ hOrigin hReverse
  have hEqual := Machine.runs_equalUnaryQuery _ _ hUnary hOriginIndex
  simpa only [mappedSelection,Bool.decide_and,Fin.val_inj] using Machine.runs_andQuery _ _ hSelected hEqual

private noncomputable def liftSelectedBit : Machine :=
  let count := Machine.takeFramePayload.compose Machine.keepFrameContext
  (count.pairOutput Machine.identityWord).compose ((Machine.indexedBatch mappedSelection).compose Machine.anyBit)

private lemma runs_liftSelectedBit (G N : Graph) (R : Reduction G N) (A : Edges N) (e : E G) :
    liftSelectedBit.runs (frameWord (List.replicate e.val true) (liftArgs G N R A))
      [decide (e ∈ A.image R.edge)] := by
  let input := frameWord (List.replicate e.val true) (liftArgs G N R A)
  let count := List.replicate N.m true
  let rest := frameWord (List.replicate G.m true) (frameWord (setWord A) ((liftEdgeLabels R).flatMap natWord))
  have hn := Machine.runs_compose _ _ _ _ _
    (Machine.runs_takeFramePayload (List.replicate e.val true) (liftArgs G N R A))
    (Machine.runs_keepFrameContext count rest)
  have hp := Machine.runs_pairOutput _ _ input _ _ hn (Machine.runs_identityWord input)
  have hb := Machine.runs_indexedBatch mappedSelection N.m input
    (fun i => [decide (i ∈ A ∧ R.edge i = e)]) (runs_mappedSelection G N R A e)
  rw [flatten_ofFn_singleton] at hb
  let bits := List.ofFn fun i : E N => decide (i ∈ A ∧ R.edge i = e)
  have ha := Machine.runs_anyBit bits
  have he : bits.any id = decide (e ∈ A.image R.edge) := by
    apply Bool.eq_iff_iff.mpr
    simp [bits,Finset.mem_image]
  rw [he] at ha
  exact Machine.runs_compose _ _ _ _ _ hp (Machine.runs_compose _ _ _ _ _ hb ha)

private noncomputable def liftPaidMask : Machine :=
  (Machine.edgeCount.pairOutput Machine.readLiftArgs).compose (Machine.indexedBatch liftSelectedBit)

private lemma runs_liftPaidMask (G N : Graph) (R : Reduction G N) (A : Edges N) :
    liftPaidMask.runs (liftInput G N R A) (setWord (A.image R.edge)) := by
  have hn : Machine.edgeCount.runs (liftInput G N R A) (List.replicate G.m true) := by
    simpa only [liftInput,List.append_assoc] using Machine.runs_edgeCount G (R.word G ++ setWord A)
  have hp := Machine.runs_pairOutput _ _ _ _ _ hn (Machine.runs_readLiftArgs G N R A)
  have h := Machine.runs_indexedBatch liftSelectedBit G.m (liftArgs G N R A)
    (fun e => [decide (e ∈ A.image R.edge)]) (runs_liftSelectedBit G N R A)
  rw [flatten_ofFn_singleton] at h
  exact Machine.runs_compose _ _ _ _ _ hp h

/-- Expand the encoded reduction and retain all free edges. -/
noncomputable def Machine.liftReduction : Machine :=
  (Machine.graphFreeMask.pairOutput liftPaidMask).compose (Machine.zipMasks (· || ·))

theorem Machine.runs_liftReduction (G N : Graph) (R : Reduction G N) (A : Edges N) :
    Machine.liftReduction.runs (liftInput G N R A) (setWord (R.liftEdges G A)) := by
  have hf : Machine.graphFreeMask.runs (liftInput G N R A) (setWord G.free) := by
    simpa only [liftInput,List.append_assoc] using Machine.runs_graphFreeMask G (R.word G ++ setWord A)
  have hp := Machine.runs_pairOutput _ _ _ _ _ hf (runs_liftPaidMask G N R A)
  have hz := Machine.runs_zipMasks (· || ·) (setWord G.free) (setWord (A.image R.edge)) (by simp [setWord])
  rw [zipMasks_setWord _ _ _ (R.liftEdges G A) (fun i => by simp [Reduction.liftEdges,mem_union,Bool.decide_or])] at hz
  exact Machine.runs_compose _ _ _ _ _ hp hz

end BoundedWeights
