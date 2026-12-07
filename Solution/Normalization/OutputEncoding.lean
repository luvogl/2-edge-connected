module

public import Solution.Normalization.ScaleEncoding
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FilterWords
import Solution.Machines.FlagCounts
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskRanks
import Solution.Machines.NonnegativeRationals
import Solution.Machines.RationalComparison
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Solution.Normalization.VertexEncoding

/-! Write the quotient graph, scale, and both label maps. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

private noncomputable def scaleOfMinimum : Machine :=
  let one := Machine.mapWord (fun _ => []) (ratWord 1)
  let zero := Machine.mapWord (fun _ => []) (ratWord 0)
  let positive := (zero.concatOutput Machine.identityWord).compose Machine.lessRat
  positive.chooseQuery Machine.positiveReciprocal one

private lemma runs_scaleOfMinimum (p : ℚ) :
    scaleOfMinimum.runs (ratWord p) (ratWord (if 0 < p then p⁻¹ else 1)) := by
  have hZero := Machine.runs_mapWord (fun _ => []) (ratWord 0) (ratWord p)
  have hOne := Machine.runs_mapWord (fun _ => []) (ratWord 1) (ratWord p)
  have hnil : (ratWord p).flatMap (fun _ => ([] : Word)) = [] := List.flatMap_eq_nil_iff.mpr (by simp)
  rw [hnil,List.nil_append] at hZero hOne
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ _ _ _ hZero (Machine.runs_identityWord _))
    (Machine.runs_lessRat 0 p)
  exact Machine.runs_chooseQuery _ _ _ h
    (fun ht => by simpa only [ite_eq_left (of_decide_eq_true ht)] using Machine.runs_positiveReciprocal p (of_decide_eq_true ht))
    (fun hf => by simpa only [ite_eq_right (of_decide_eq_false hf)] using hOne)

private noncomputable def normalizeScale : Machine := Machine.leastRetainedPrice.compose scaleOfMinimum

private lemma runs_normalizeScale (G : Graph) :
    normalizeScale.runs (graphWord G) (ratWord G.canonicalScale) := by
  have h := runs_scaleOfMinimum (minimumKeptPrice G)
  have he : (if 0 < minimumKeptPrice G then (minimumKeptPrice G)⁻¹ else 1) = G.canonicalScale := by
    unfold minimumKeptPrice canonicalScale
    split
    · rename_i hn
      obtain ⟨i,hi,hCost⟩ := mem_image.mp (min'_mem G.positiveKeptCosts hn)
      have hp : 0 < G.positiveKeptCosts.min' hn := hCost ▸ (mem_filter.mp hi).2
      simp only [ite_eq_left hp,one_div]
    · simp
  rw [he] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_leastRetainedPrice G) h

private lemma sorted_retained (G : Graph) :
    (List.finRange G.canonicalGraph.m).map G.canonicalReduction.edge =
      (List.finRange G.m).filter fun e => e ∈ G.keptLabels := by
  have h := Finset.listMap_orderEmbOfFin_finRange G.keptLabels rfl
  change (List.finRange G.keptLabels.card).map (G.keptLabels.orderEmbOfFin rfl) = _
  rw [h]
  let l := (List.finRange G.m).filter fun e => e ∈ G.keptLabels
  have hs : l.Pairwise (· ≤ ·) :=
    ((List.pairwise_lt_finRange G.m).imp le_of_lt).sublist (List.filter_sublist ..)
  have hn : l.Nodup := (List.nodup_finRange _).filter _
  refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) hs ?_
  apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hn).mpr
  intro e
  simp [l]

private lemma selected_flatMap (G : Graph) (enc : E G → Word) :
    (List.ofFn fun e : E G => if e ∈ G.keptLabels then enc e else []).flatten =
      (List.ofFn fun i : E G.canonicalGraph => enc (G.canonicalReduction.edge i)).flatten := by
  simp only [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq]
  rw [← List.flatMap_map,sorted_retained]
  induction List.finRange G.m with
  | nil => rfl
  | cons e l ih =>
    by_cases h : e ∈ G.keptLabels <;> simp [h,ih]

private def rowArgs (G : Graph) : Word :=
  frameWord (setWord G.keptLabels) (frameWord (ratWord G.canonicalScale) (wordBatch (quotientRows G)))

private def scaledRow (G : Graph) (e : E G) : Word :=
  natWord (G.quotientEnds e).1.val ++ natWord (G.quotientEnds e).2.val ++ ratWord (G.canonicalScale * G.c e)

private noncomputable def writeScaledRow : Machine :=
  let i := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let mask := args.compose Machine.keepFrameContext
  let tail := args.compose Machine.takeFramePayload
  let rows := tail.compose Machine.takeFramePayload
  let scale := tail.compose Machine.keepFrameContext
  let selected := (i.pairOutput mask).compose Machine.bitAt
  let row := (i.pairOutput rows).compose Machine.batchAt
  let last := row.compose Machine.takeFramePayload
  let a := row.compose Machine.keepFrameContext
  let b := last.compose Machine.keepFrameContext
  let cost := last.compose Machine.takeFramePayload
  let product := (scale.pairOutput cost).compose Machine.multiplyNonnegativeRat
  (selected.concatOutput (a.concatOutput (b.concatOutput product))).compose Machine.keepWhenBit

set_option maxHeartbeats 600000 in
private lemma runs_writeScaledRow (G : Graph) (e : E G) :
    writeScaledRow.runs (frameWord (List.replicate e.val true) (rowArgs G))
      (if e ∈ G.keptLabels then scaledRow G e else []) := by
  let args := rowArgs G
  let rows := wordBatch (quotientRows G)
  let mask := setWord G.keptLabels
  let scale := ratWord G.canonicalScale
  let tail := frameWord scale rows
  let i := List.replicate e.val true
  let input := frameWord i args
  have hi := Machine.runs_keepFrameContext i args
  have hd := Machine.runs_takeFramePayload i args
  have hm := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext mask tail)
  have ht := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload mask tail)
  have hRows := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_takeFramePayload scale rows)
  have hScale := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_keepFrameContext scale rows)
  have hf := Machine.runs_bitAt mask e.val (by simp [mask,setWord])
  simp only [mask,setWord,List.getElem_ofFn,Fin.eta] at hf
  have hFlag := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hm) hf
  have hGet := Machine.runs_batchAt (quotientRows G) e.val (by simp [quotientRows])
  simp only [quotientRows,List.getElem_ofFn,Fin.eta] at hGet
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hRows) hGet
  let a := natWord (G.quotientEnds e).1.val
  let b := natWord (G.quotientEnds e).2.val
  let p := ratWord (G.c e)
  have hA := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_keepFrameContext a (frameWord b p))
  have hLast := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_takeFramePayload a (frameWord b p))
  have hB := Machine.runs_compose _ _ _ _ _ hLast (Machine.runs_keepFrameContext b p)
  have hCost := Machine.runs_compose _ _ _ _ _ hLast (Machine.runs_takeFramePayload b p)
  have hProduct := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hScale hCost)
    (Machine.runs_multiplyNonnegativeRat G.canonicalScale (G.c e) G.canonicalScale_pos.le (G.nonneg e))
  have hRow := Machine.runs_concatOutput _ _ input _ _ hA (Machine.runs_concatOutput _ _ input _ _ hB hProduct)
  have he : a ++ (b ++ ratWord (G.canonicalScale * G.c e)) = scaledRow G e := (List.append_assoc _ _ _).symm
  rw [he] at hRow
  have hSelected := Machine.runs_concatOutput _ _ input _ _ hFlag hRow
  simp only [List.singleton_append] at hSelected
  have h := Machine.runs_compose _ _ _ _ _ hSelected
    (Machine.runs_keepWhenBit (decide (e ∈ G.keptLabels)) (scaledRow G e))
  simpa only [writeScaledRow,input,i,args,decide_eq_true_eq] using h

private noncomputable def normalizeRows : Machine :=
  let args := Machine.keptEdgeMask.pairOutput (normalizeScale.pairOutput Machine.readQuotientRows)
  (Machine.edgeCount.pairOutput args).compose (Machine.indexedBatch writeScaledRow)

private lemma runs_normalizeRows (G : Graph) :
    normalizeRows.runs (graphWord G) (List.ofFn fun e : E G.canonicalGraph => edgeRowWord G.canonicalGraph e).flatten := by
  have hn := Machine.runs_edgeCount G []
  rw [List.append_nil] at hn
  have hArgs := Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_keptEdgeMask G)
    (Machine.runs_pairOutput _ _ _ _ _ (runs_normalizeScale G) (Machine.runs_readQuotientRows G))
  have hb := Machine.runs_indexedBatch writeScaledRow G.m (rowArgs G) _ (runs_writeScaledRow G)
  rw [selected_flatMap] at hb
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hn hArgs) hb

private noncomputable def writeRetainedLabel : Machine :=
  let i := Machine.keepFrameContext
  let mask := Machine.takeFramePayload
  let flag := (i.pairOutput mask).compose Machine.bitAt
  (flag.concatOutput (i.compose Machine.countFlags)).compose Machine.keepWhenBit

private lemma runs_writeRetainedLabel (G : Graph) (e : E G) :
    writeRetainedLabel.runs (frameWord (List.replicate e.val true) (setWord G.keptLabels))
      (if e ∈ G.keptLabels then natWord e.val else []) := by
  let i := List.replicate e.val true
  let mask := setWord G.keptLabels
  let w := frameWord i mask
  have hi := Machine.runs_keepFrameContext i mask
  have hm := Machine.runs_takeFramePayload i mask
  have h := Machine.runs_bitAt mask e.val (by simp [mask,setWord])
  simp only [mask,setWord,List.getElem_ofFn,Fin.eta] at h
  have hf := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hm) h
  have hn := Machine.runs_countFlags i
  simp only [i,List.countP_replicate,id_eq,ite_true] at hn
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hf (Machine.runs_compose _ _ _ _ _ hi hn))
    (Machine.runs_keepWhenBit (decide (e ∈ G.keptLabels)) (natWord e.val))
  simpa only [writeRetainedLabel,w,i,mask,decide_eq_true_eq] using h

private noncomputable def normalizeEdgeMap : Machine :=
  (Machine.edgeCount.pairOutput Machine.keptEdgeMask).compose (Machine.indexedBatch writeRetainedLabel)

private lemma runs_normalizeEdgeMap (G : Graph) :
    normalizeEdgeMap.runs (graphWord G) (List.ofFn fun e : E G.canonicalGraph => natWord (G.canonicalReduction.edge e).val).flatten := by
  have hn := Machine.runs_edgeCount G []
  rw [List.append_nil] at hn
  have h := Machine.runs_indexedBatch writeRetainedLabel G.m _ _ (runs_writeRetainedLabel G)
  rw [selected_flatMap] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hn (Machine.runs_keptEdgeMask G)) h

private noncomputable def quotientGraphWord : Machine :=
  Machine.quotientVertexCount.concatOutput ((Machine.keptEdgeMask.compose Machine.countFlags).concatOutput normalizeRows)

private lemma runs_quotientGraphWord (G : Graph) : quotientGraphWord.runs (graphWord G) (graphWord G.canonicalGraph) := by
  have hn := Machine.runs_quotientVertexCount G []
  rw [List.append_nil] at hn
  have hm := Machine.runs_countFlags (setWord G.keptLabels)
  rw [setWord_countP] at hm
  have h := Machine.runs_concatOutput _ _ _ _ _ hn (Machine.runs_concatOutput _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_keptEdgeMask G) hm) (runs_normalizeRows G))
  simpa only [quotientGraphWord,graphWord,canonicalGraph,edgeRowWord,List.append_assoc] using h

/-- Compute the canonical robust quotient and write the complete reduction certificate. -/
noncomputable def Machine.normalizeGraph : Machine :=
  quotientGraphWord.concatOutput (normalizeScale.concatOutput (Machine.quotientVertexMap.concatOutput normalizeEdgeMap))

theorem Machine.runs_normalizeGraph (G : Graph) :
    Machine.normalizeGraph.runs (graphWord G) (G.canonicalReduction.word G) := by
  have hv := Machine.runs_quotientVertexMap G []
  rw [List.append_nil] at hv
  simpa only [Machine.normalizeGraph,Reduction.word,List.append_assoc,canonicalReduction] using
    Machine.runs_concatOutput _ _ _ _ _ (runs_quotientGraphWord G)
      (Machine.runs_concatOutput _ _ _ _ _ (runs_normalizeScale G)
        (Machine.runs_concatOutput _ _ _ _ _ hv (runs_normalizeEdgeMap G)))

end BoundedWeights
