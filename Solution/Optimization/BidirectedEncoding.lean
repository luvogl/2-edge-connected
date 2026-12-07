module

public import Solution.Optimization.RootedPurchase
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-! Encode a labelled bidirected graph for the rooted purchase optimizer. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

@[expose] def Graph.bidirectedArc (G : Graph) : Fin (G.m+G.m) ≃ Arc G :=
  finSumFinEquiv.symm.trans
    { toFun := Sum.elim (fun e => (e,false)) (fun e => (e,true))
      invFun := fun a => if a.2 then .inr a.1 else .inl a.1
      left_inv := by intro a; cases a <;> rfl
      right_inv := by rintro ⟨e,b⟩; cases b <;> rfl }

@[simp] lemma Graph.bidirectedArc_castAdd (G : Graph) (e : E G) :
    G.bidirectedArc (e.castAdd G.m) = (e,false) := by simp [Graph.bidirectedArc]

@[simp] lemma Graph.bidirectedArc_natAdd (G : Graph) (e : E G) :
    G.bidirectedArc (e.natAdd G.m) = (e,true) := by
  simp only [Graph.bidirectedArc,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,Equiv.coe_fn_mk,Sum.elim_inr]

lemma Graph.ofFn_bidirectedArc {α : Type} (G : Graph) (f : Arc G → α) :
    List.ofFn (f ∘ G.bidirectedArc) = (List.ofFn fun e => f (e,false)) ++ (List.ofFn fun e => f (e,true)) := by
  rw [← List.ofFn_fin_append]
  congr 1
  funext a
  refine Fin.addCases ?_ ?_ a
  · intro e
    simp only [Function.comp_apply,Graph.bidirectedArc_castAdd,Fin.append_left]
  · intro e
    simp only [Function.comp_apply,Graph.bidirectedArc_natAdd,Fin.append_right]

@[expose] def Graph.bidirectedPurchase (G : Graph) (r : V G) (allowed paid : Edges G) : RootedPurchaseNetwork where
  n := G.n
  m := G.m + G.m
  tail := fun a => (G.arcEnds (G.bidirectedArc a)).1
  head := fun a => (G.arcEnds (G.bidirectedArc a)).2
  root := r
  demand := 2
  enabled := fun a => decide ((G.bidirectedArc a).1 ∈ allowed)
  price := fun a => if (G.bidirectedArc a).1 ∈ paid then G.c (G.bidirectedArc a).1 else 0

private def purchaseRow (G : Graph) (allowed paid : Edges G) (a : Arc G) : Word :=
  frameWord (natWord (G.arcEnds a).1.val) (frameWord (natWord (G.arcEnds a).2.val)
    (frameWord [decide (a.1 ∈ allowed)] (ratWord (if a.1 ∈ paid then G.c a.1 else 0))))

private def purchaseArgs (G : Graph) (allowed paid : Edges G) : Word :=
  frameWord ((List.finRange G.m).flatMap (edgeRowWord G)) (frameWord (setWord allowed) (setWord paid))

private noncomputable def bidirectedRow (b : Bool) : Machine :=
  let slot := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let raw := args.compose Machine.keepFrameContext
  let masks := args.compose Machine.takeFramePayload
  let allowed := masks.compose Machine.keepFrameContext
  let paid := masks.compose Machine.takeFramePayload
  let rawRow := (slot.pairOutput raw).compose Machine.edgeRowAt
  let p := rawRow.compose Machine.readNatWord
  let after := rawRow.compose Machine.dropNatWord
  let q := after.compose Machine.readNatWord
  let actual := after.compose Machine.dropNatWord
  let flag := (slot.pairOutput allowed).compose Machine.bitAt
  let charged := (slot.pairOutput paid).compose Machine.bitAt
  let price := charged.chooseQuery actual (Machine.mapWord (fun _ => []) (ratWord 0))
  let fields := flag.pairOutput price
  (if b then q.pairOutput (p.pairOutput fields) else p.pairOutput (q.pairOutput fields)).compose Machine.frameEntry

private lemma runs_bidirectedRow (G : Graph) (allowed paid : Edges G) (e : E G) (b : Bool) :
    (bidirectedRow b).runs (frameWord (List.replicate e.val true) (purchaseArgs G allowed paid))
      (batchEntryWord (purchaseRow G allowed paid (e,b))) := by
  let raw := (List.finRange G.m).flatMap (edgeRowWord G)
  let masks := frameWord (setWord allowed) (setWord paid)
  let args := purchaseArgs G allowed paid
  let i := List.replicate e.val true
  let w := frameWord i args
  let u := (G.ends e).1
  let v := (G.ends e).2
  let p := natWord u.val
  let q := natWord v.val
  let c := ratWord (G.c e)
  have hi := Machine.runs_keepFrameContext i args
  have ha := Machine.runs_takeFramePayload i args
  have hr := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext raw masks)
  have hMasks := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload raw masks)
  have hAllowed := Machine.runs_compose _ _ _ _ _ hMasks (Machine.runs_keepFrameContext (setWord allowed) (setWord paid))
  have hPaid := Machine.runs_compose _ _ _ _ _ hMasks (Machine.runs_takeFramePayload (setWord allowed) (setWord paid))
  have hAt := Machine.runs_edgeRowAt G (List.finRange G.m) [] e.val (by simp)
  have hKey : (List.finRange G.m)[e.val]'(by simp) = e := Fin.ext (by simp)
  simp only [List.append_nil,hKey,edgeRowWord,List.append_assoc] at hAt
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hr) hAt
  have hFirst := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_readNatWord u.val (q ++ c))
  have hAfter := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_dropNatWord u.val (q ++ c))
  have hSecond := Machine.runs_compose _ _ _ _ _ hAfter (Machine.runs_readNatWord v.val c)
  have hActual := Machine.runs_compose _ _ _ _ _ hAfter (Machine.runs_dropNatWord v.val c)
  have hA := Machine.runs_bitAt (setWord allowed) e.val (by simp [setWord])
  have hP := Machine.runs_bitAt (setWord paid) e.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hA hP
  have hFlag := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hAllowed) hA
  have hCharged := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hPaid) hP
  have hZero := Machine.runs_mapWord (fun _ => []) (ratWord 0) w
  rw [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at hZero
  have hPrice := Machine.runs_chooseQuery _ _ _ (out := ratWord (if e ∈ paid then G.c e else 0)) hCharged
    (fun h => by simpa only [ite_eq_left (of_decide_eq_true h)] using hActual)
    (fun h => by simpa only [ite_eq_right (of_decide_eq_false h)] using hZero)
  have hFields := Machine.runs_pairOutput _ _ w _ _ hFlag hPrice
  have hEntry (a : Word) : Machine.frameEntry.runs a (batchEntryWord a) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry a
  cases b
  · exact Machine.runs_compose _ _ _ _ _
      (Machine.runs_pairOutput _ _ w _ _ hFirst (Machine.runs_pairOutput _ _ w _ _ hSecond hFields)) (hEntry _)
  · exact Machine.runs_compose _ _ _ _ _
      (Machine.runs_pairOutput _ _ w _ _ hSecond (Machine.runs_pairOutput _ _ w _ _ hFirst hFields)) (hEntry _)

noncomputable def Machine.encodeBidirectedPurchase : Machine :=
  let graph := Machine.keepFrameContext
  let masks := Machine.takeFramePayload
  let n := graph.compose Machine.takeUnaryPrefix
  let m := graph.compose Machine.edgeCount
  let arcs := m.concatOutput m
  let dimensions := n.pairOutput arcs
  let root := Machine.mapWord (fun _ => []) (natWord 0)
  let demand := Machine.mapWord (fun _ => []) (ratWord 2)
  let labels := root.pairOutput demand
  let dataWord := m.pairOutput ((graph.compose Machine.dropGraphHeader).pairOutput masks)
  let rows := dataWord.compose ((Machine.indexedBatch (bidirectedRow false)).concatOutput (Machine.indexedBatch (bidirectedRow true)))
  dimensions.pairOutput (labels.pairOutput rows)

theorem Machine.runs_encodeBidirectedPurchase (G : Graph) (hn : 0 < G.n) (allowed paid : Edges G) :
    Machine.encodeBidirectedPurchase.runs (frameWord (graphWord G) (frameWord (setWord allowed) (setWord paid)))
      (G.bidirectedPurchase ⟨0,hn⟩ allowed paid).word := by
  let masks := frameWord (setWord allowed) (setWord paid)
  let w := frameWord (graphWord G) masks
  let n := List.replicate G.n true
  let m := List.replicate G.m true
  let args := purchaseArgs G allowed paid
  have hg := Machine.runs_keepFrameContext (graphWord G) masks
  have hMasks := Machine.runs_takeFramePayload (graphWord G) masks
  have hn' : Machine.takeUnaryPrefix.runs (graphWord G) n := by
    simp only [graphWord,List.append_assoc,List.singleton_append,n]
    exact Machine.runs_takeUnaryPrefix G.n _
  have hm' : Machine.edgeCount.runs (graphWord G) m := by
    simpa only [m,List.append_nil] using Machine.runs_edgeCount G []
  have hRaw := Machine.runs_dropGraphHeader G []
  have hRows : (List.ofFn fun e : E G => natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ ratWord (G.c e)).flatten =
      (List.finRange G.m).flatMap (edgeRowWord G) := by
    simp only [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq]
    rfl
  rw [List.append_nil,hRows,List.append_nil] at hRaw
  have hN := Machine.runs_compose _ _ _ _ _ hg hn'
  have hM := Machine.runs_compose _ _ _ _ _ hg hm'
  have hCount := Machine.runs_concatOutput _ _ w _ _ hM hM
  rw [show m ++ m = List.replicate (G.m+G.m) true by simp [m,List.replicate_append_replicate]] at hCount
  have hDim := Machine.runs_pairOutput _ _ w _ _ hN hCount
  have hParams (a : Word) : (Machine.mapWord (fun _ => []) a).runs w a := by
    have h := Machine.runs_mapWord (fun _ => []) a w
    rwa [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at h
  have hLabels := Machine.runs_pairOutput _ _ w _ _ (hParams (natWord 0)) (hParams (ratWord 2))
  have hArgs := Machine.runs_pairOutput _ _ w _ _ hM
    (Machine.runs_pairOutput _ _ w _ _ (Machine.runs_compose _ _ _ _ _ hg hRaw) hMasks)
  have hBatch (b : Bool) := Machine.runs_indexedBatch (bidirectedRow b) G.m args _
    (fun e => runs_bidirectedRow G allowed paid e b)
  have hTable := Machine.runs_concatOutput _ _ (frameWord m args) _ _ (hBatch false) (hBatch true)
  let N := G.bidirectedPurchase ⟨0,hn⟩ allowed paid
  have hTableEq : List.ofFn N.row = (List.ofFn fun e => purchaseRow G allowed paid (e,false)) ++
      (List.ofFn fun e => purchaseRow G allowed paid (e,true)) :=
    G.ofFn_bidirectedArc (purchaseRow G allowed paid)
  have hData : ((Machine.indexedBatch (bidirectedRow false)).concatOutput (Machine.indexedBatch (bidirectedRow true))).runs
      (frameWord m args) (wordBatch (List.ofFn N.row)) := by
    simpa only [hTableEq,wordBatch,List.flatMap_def,List.map_append,List.flatten_append,List.map_ofFn,Function.comp_def] using hTable
  have h := Machine.runs_pairOutput _ _ w _ _ hDim
    (Machine.runs_pairOutput _ _ w _ _ hLabels (Machine.runs_compose _ _ _ _ _ hArgs hData))
  exact h

end BoundedWeights
