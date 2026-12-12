module

public import Solution.Flow.LayerEncoding
public import Solution.Machines.BoundedIndices
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.EdgeEndpoints
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedChoice
import Solution.Machines.RationalComparison
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Select the first positive residual arc into a search layer. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.Flow

lemma Network.nodup_arcLabels (N : Network) : N.arcLabels.Nodup := by
  refine List.Nodup.append (List.nodup_ofFn_ofInjective ?_) (List.nodup_ofFn_ofInjective ?_) ?_
  · intro a b h
    exact congrArg Prod.fst h
  · intro a b h
    exact congrArg Prod.fst h
  · intro a ha hb
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hb
    exact Bool.false_ne_true (congrArg Prod.snd (hi.trans hj.symm))

@[expose] def Network.arcIndex (N : Network) (a : Label N × Bool) : ℕ := N.arcLabels.idxOf a

lemma Network.arcIndex_lt (N : Network) (a : Label N × Bool) : N.arcIndex a < N.arcLabels.length :=
  List.idxOf_lt_length_iff.mpr (N.mem_arcLabels a)

lemma Network.arcIndex_get (N : Network) (i : Fin N.arcLabels.length) :
    N.arcIndex (N.arcLabels.get i) = i.val := by
  let a := N.arcLabels.get i
  have h := List.idxOf_get (N.arcIndex_lt a)
  exact congrArg Fin.val (List.nodup_iff_injective_get.mp N.nodup_arcLabels h)

@[expose] def Network.pathWord (N : Network) (P : List (Label N × Bool)) : Word :=
  wordBatch (P.map (fun a => unaryIndexWord (N.arcIndex a)))

private def arcQueryWord (N : Network) (f : Label N → ℚ) (v : Vertex N) (U : Finset (Vertex N)) : Word :=
  frameWord (List.replicate v.val true) (frameWord (setWord U) (N.residualData f))

private def enteringLayer (N : Network) (f : Label N → ℚ) (v : Vertex N) (U : Finset (Vertex N))
    (a : Label N × Bool) : Bool :=
  decide (residualTail N.tail N.head a = v ∧ 0 < residualCapacity N.capacity f a ∧ residualHead N.tail N.head a ∈ U)

private noncomputable def getArcRow : Machine :=
  let args := Machine.takeFramePayload.compose Machine.takeFramePayload
  let rows := (args.compose Machine.takeFramePayload).compose Machine.takeFramePayload
  (Machine.keepFrameContext.pairOutput rows).compose Machine.batchAt

private lemma runs_getArcRow (N : Network) (f : Label N → ℚ) (v : Vertex N) (U : Finset (Vertex N))
    (i : Fin N.arcLabels.length) :
    getArcRow.runs (frameWord (List.replicate i.val true) (arcQueryWord N f v U))
      (N.residualRow f (N.arcLabels.get i)) := by
  let k := List.replicate i.val true
  let V := List.replicate v.val true
  let S := setWord U
  let dataWord := N.residualData f
  let query := arcQueryWord N f v U
  let w := frameWord k query
  have hK := Machine.runs_keepFrameContext k query
  have hD := Machine.runs_takeFramePayload k query
  have h := Machine.runs_compose _ _ _ _ _ hD (Machine.runs_takeFramePayload V (frameWord S dataWord))
  have hArgs := Machine.runs_compose _ _ _ _ _ h (Machine.runs_takeFramePayload S dataWord)
  have hRows := Machine.runs_compose _ _ _ _ _ hArgs
    (Machine.runs_takeFramePayload (List.replicate N.arcLabels.length true) (N.residualTable f))
  have hRow := Machine.runs_batchAt (N.arcLabels.map (N.residualRow f)) i.val (by simp)
  simp only [List.getElem_map,← List.get_eq_getElem] at hRow
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hK hRows) hRow

private noncomputable def entersLayerQuery : Machine :=
  let args := Machine.takeFramePayload
  let v := args.compose Machine.contextUnaryField
  let mask := (args.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let lo := getArcRow.compose Machine.contextUnaryField
  let rest := getArcRow.compose Machine.takeFramePayload
  let hi := rest.compose Machine.keepFrameContext
  let cap := rest.compose Machine.takeFramePayload
  let zero := Machine.mapWord (fun _ => []) (ratWord 0)
  let positive := (zero.concatOutput cap).compose Machine.lessRat
  let inLayer := (hi.pairOutput mask).compose Machine.bitAt
  (lo.equalUnaryQuery v).andQuery (positive.andQuery inLayer)

private lemma runs_entersLayerQuery (N : Network) (f : Label N → ℚ) (v : Vertex N) (U : Finset (Vertex N))
    (i : Fin N.arcLabels.length) :
    entersLayerQuery.runs (frameWord (List.replicate i.val true) (arcQueryWord N f v U))
      [enteringLayer N f v U (N.arcLabels.get i)] := by
  let a := N.arcLabels.get i
  let query := arcQueryWord N f v U
  let w := frameWord (List.replicate i.val true) query
  let lo := residualTail N.tail N.head a
  let hi := residualHead N.tail N.head a
  let hWord := List.replicate hi.val true
  let cap := ratWord (residualCapacity N.capacity f a)
  let rest := frameWord hWord cap
  have hData := Machine.runs_takeFramePayload (List.replicate i.val true) query
  have hv := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_contextUnaryField v.val (frameWord (setWord U) (N.residualData f)))
  have hMasks := Machine.runs_compose _ _ _ _ _ hData
    (Machine.runs_takeFramePayload (List.replicate v.val true) (frameWord (setWord U) (N.residualData f)))
  have hMask := Machine.runs_compose _ _ _ _ _ hMasks (Machine.runs_keepFrameContext (setWord U) (N.residualData f))
  have hRow := runs_getArcRow N f v U i
  have hlo := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_contextUnaryField lo.val rest)
  have hRest := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_takeFramePayload (List.replicate lo.val true) rest)
  have hhi := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_keepFrameContext hWord cap)
  have hcap := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_takeFramePayload hWord cap)
  have hBit := Machine.runs_bitAt (setWord U) hi.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hBit
  have hMem := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hhi hMask) hBit
  have hz := Machine.runs_mapWord (fun _ => []) (ratWord 0) w
  rw [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at hz
  have hPositive := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hz hcap)
    (Machine.runs_lessRat 0 (residualCapacity N.capacity f a))
  have h := Machine.runs_andQuery _ _ (Machine.runs_equalUnaryQuery _ _ hlo hv) (Machine.runs_andQuery _ _ hPositive hMem)
  simpa only [entersLayerQuery,enteringLayer,Bool.decide_and,Fin.val_inj,a,lo,hi] using h

private noncomputable def arcChoiceRecord : Machine :=
  let head := (getArcRow.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let index := Machine.keepFrameContext.compose ((Machine.reverseAppend [false]).compose Machine.frameEntry)
  head.pairOutput index

private lemma runs_arcChoiceRecord (N : Network) (f : Label N → ℚ) (v : Vertex N) (U : Finset (Vertex N))
    (i : Fin N.arcLabels.length) :
    arcChoiceRecord.runs (frameWord (List.replicate i.val true) (arcQueryWord N f v U))
      (frameWord (List.replicate (residualHead N.tail N.head (N.arcLabels.get i)).val true)
        (N.pathWord [N.arcLabels.get i])) := by
  let a := N.arcLabels.get i
  let k := List.replicate i.val true
  let w := frameWord k (arcQueryWord N f v U)
  let hi := List.replicate (residualHead N.tail N.head a).val true
  let c := ratWord (residualCapacity N.capacity f a)
  have hRow := runs_getArcRow N f v U i
  have hRest := Machine.runs_compose _ _ _ _ _ hRow
    (Machine.runs_takeFramePayload (List.replicate (residualTail N.tail N.head a).val true) (frameWord hi c))
  have hHead := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_keepFrameContext hi c)
  have hUnary : (Machine.reverseAppend [false]).runs k (unaryIndexWord i.val) := by
    simpa only [k,unaryIndexWord,List.reverse_replicate] using Machine.runs_reverseAppend [false] k
  have hIndex := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext k (arcQueryWord N f v U))
    (Machine.runs_compose _ _ _ _ _ hUnary (Machine.runs_frameEntry (unaryIndexWord i.val)))
  have h := Machine.runs_pairOutput _ _ w _ _ hHead hIndex
  simpa only [arcChoiceRecord,Network.pathWord,Network.arcIndex_get,wordBatch,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,batchEntryWord,frameWord,a,k,hi,w] using h

noncomputable def _root_.BoundedWeights.Machine.chooseResidualArc : Machine :=
  let d := (Machine.takeFramePayload.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  (d.pairOutput Machine.identityWord).compose (Machine.indexedFirst entersLayerQuery arcChoiceRecord)

theorem _root_.BoundedWeights.Machine.runs_chooseResidualArc (N : Network) (f : Label N → ℚ)
    (v : Vertex N) (U : Finset (Vertex N)) (a : Label N × Bool)
    (ha : N.arcLabels.find? (fun b => decide (residualTail N.tail N.head b = v ∧
      0 < residualCapacity N.capacity f b ∧ residualHead N.tail N.head b ∈ U)) = some a) :
    Machine.chooseResidualArc.runs (frameWord (List.replicate v.val true) (frameWord (setWord U) (N.residualData f)))
      (frameWord (List.replicate (residualHead N.tail N.head a).val true) (N.pathWord [a])) := by
  let w := arcQueryWord N f v U
  let p := enteringLayer N f v U
  have hmap : (List.finRange N.arcLabels.length).map N.arcLabels.get = N.arcLabels := by
    rw [← List.ofFn_id,List.map_ofFn]
    exact List.ofFn_get _
  change N.arcLabels.find? p = some a at ha
  rw [← hmap,List.find?_map] at ha
  cases hi : (List.finRange N.arcLabels.length).find? (p ∘ N.arcLabels.get) with
  | none => simp only [hi,Option.map_none,reduceCtorEq] at ha
  | some i =>
    have he : N.arcLabels.get i = a := by simpa only [hi,Option.map_some,Option.some.injEq] using ha
    have hu := Machine.runs_takeFramePayload (List.replicate v.val true) (frameWord (setWord U) (N.residualData f))
    have hd := Machine.runs_compose _ _ _ _ _ hu (Machine.runs_takeFramePayload (setWord U) (N.residualData f))
    have hk := Machine.runs_compose _ _ _ _ _ hd
      (Machine.runs_keepFrameContext (List.replicate N.arcLabels.length true) (N.residualTable f))
    have hChoice := Machine.runs_indexedFirst entersLayerQuery arcChoiceRecord N.arcLabels.length w
      (p ∘ N.arcLabels.get) (fun j => frameWord (List.replicate (residualHead N.tail N.head (N.arcLabels.get j)).val true)
        (N.pathWord [N.arcLabels.get j])) i (runs_entersLayerQuery N f v U)
      (fun j _ => runs_arcChoiceRecord N f v U j) hi
    rw [he] at hChoice
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hk (Machine.runs_identityWord w)) hChoice

end BoundedWeights.Flow
