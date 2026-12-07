module

public import Solution.Paths.RetentionCoreEncoding
public import Solution.Graph.ArcEncoding
import Solution.Graph.ComponentEncoding
import Solution.Graph.Connectivity
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.MaskOperations
import Solution.Machines.MaskRanks
import Solution.Machines.MaskTests
import Solution.Machines.SmallCounts
import Solution.Machines.UnaryLookups
import Solution.Paths.InducedMask

/-! Check the multiplicity requirement for blocks having exactly two components. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def retentionBankInput (G : Graph) (P X Y : Edges G) (e : E G) (S : Shore G) : Word :=
  frameWord (endpointFrame G (e,false)) (retentionCoreInput G P X Y S)

private noncomputable def bankMultiplicity : Machine :=
  let ends := Machine.keepFrameContext
  let input := Machine.takeFramePayload
  let graph := input.compose Machine.keepFrameContext
  let args := input.compose Machine.takeFramePayload
  let P := args.compose Machine.keepFrameContext
  let links := args.compose Machine.takeFramePayload
  let X := links.compose Machine.keepFrameContext
  let more := links.compose Machine.takeFramePayload
  let Y := more.compose Machine.keepFrameContext
  let S := more.compose Machine.takeFramePayload
  let parts := (graph.concatOutput P).compose Machine.markedComponentMasks
  let c := ((ends.compose Machine.keepFrameContext).pairOutput parts).compose Machine.batchAt
  let d := ((ends.compose Machine.takeFramePayload).pairOutput parts).compose Machine.batchAt
  let both := (c.pairOutput d).compose (Machine.zipMasks (· || ·))
  let pair := (S.pairOutput both).compose Machine.subsetMask
  let xSmall := ((graph.pairOutput (X.pairOutput S)).compose Machine.induceEdgeMask).compose Machine.fewerThanTwo
  let ySmall := ((graph.pairOutput (Y.pairOutput S)).compose Machine.induceEdgeMask).compose Machine.fewerThanTwo
  pair.negateBit.orQuery (xSmall.orQuery ySmall.negateBit)

private lemma runs_bankMultiplicity (G : Graph) (P X Y : Edges G) (e : E G) (S : Shore G) :
    bankMultiplicity.runs (retentionBankInput G P X Y e S)
      [decide (G.twoComponentShore P e S → 2 ≤ (G.induceEdges X S).card → 2 ≤ (G.induceEdges Y S).card)] := by
  let u := (G.ends e).1
  let v := (G.ends e).2
  let ends := endpointFrame G (e,false)
  let more := frameWord (setWord Y) (setWord S)
  let links := frameWord (setWord X) more
  let args := frameWord (setWord P) links
  let input := retentionCoreInput G P X Y S
  let w := retentionBankInput G P X Y e S
  have he := Machine.runs_keepFrameContext ends input
  have hi := Machine.runs_takeFramePayload ends input
  have hg := Machine.runs_compose _ _ _ _ _ hi (Machine.runs_keepFrameContext (graphWord G) args)
  have ha := Machine.runs_compose _ _ _ _ _ hi (Machine.runs_takeFramePayload (graphWord G) args)
  have hp := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext (setWord P) links)
  have hL := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload (setWord P) links)
  have hx := Machine.runs_compose _ _ _ _ _ hL (Machine.runs_keepFrameContext (setWord X) more)
  have hm := Machine.runs_compose _ _ _ _ _ hL (Machine.runs_takeFramePayload (setWord X) more)
  have hy := Machine.runs_compose _ _ _ _ _ hm (Machine.runs_keepFrameContext (setWord Y) (setWord S))
  have hs := Machine.runs_compose _ _ _ _ _ hm (Machine.runs_takeFramePayload (setWord Y) (setWord S))
  have hu := Machine.runs_compose _ _ _ _ _ he
    (Machine.runs_keepFrameContext (List.replicate u.val true) (List.replicate v.val true))
  have hv := Machine.runs_compose _ _ _ _ _ he
    (Machine.runs_takeFramePayload (List.replicate u.val true) (List.replicate v.val true))
  have hTable := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hg hp)
    (Machine.runs_markedComponentMasks G P)
  let rows := List.ofFn fun z : V G => setWord (G.component P z)
  have hc := Machine.runs_batchAt rows u.val (by simp [rows])
  have hd := Machine.runs_batchAt rows v.val (by simp [rows])
  simp only [rows,List.getElem_ofFn,Fin.eta] at hc hd
  have hC := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hu hTable) hc
  have hD := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hv hTable) hd
  let E := G.component P u ∪ G.component P v
  have hZip := Machine.runs_zipMasks (· || ·) (setWord (G.component P u)) (setWord (G.component P v)) (by simp [setWord])
  rw [zipMasks_setWord _ _ _ E (fun z => by simp [E,mem_union,Bool.decide_or])] at hZip
  have hUnion := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hC hD) hZip
  have hPair := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hs hUnion) (Machine.runs_subsetMask S E)
  have hxProps := Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hx hs)
  have hyProps := Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hy hs)
  have hX := Machine.runs_fewerThanTwo (setWord (G.induceEdges X S))
  have hY := Machine.runs_fewerThanTwo (setWord (G.induceEdges Y S))
  rw [setWord_countP] at hX hY
  have hCX := Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hxProps (Machine.runs_induceEdgeMask G X S)) hX
  have hCY := Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hyProps (Machine.runs_induceEdgeMask G Y S)) hY
  have h := Machine.runs_orQuery _ _ (Machine.runs_negateBit _ hPair)
    (Machine.runs_orQuery _ _ hCX (Machine.runs_negateBit _ hCY))
  have he : (!decide (S ⊆ E) || (decide ((G.induceEdges X S).card < 2) || !decide ((G.induceEdges Y S).card < 2))) =
      decide (G.twoComponentShore P e S → 2 ≤ (G.induceEdges X S).card → 2 ≤ (G.induceEdges Y S).card) := by
    rw [← decide_not,← decide_not,← Bool.decide_or,← Bool.decide_or]
    apply decide_eq_decide.mpr
    rw [not_lt]
    have hPair : S ⊆ E ↔ G.twoComponentShore P e S := by
      simp only [Finset.subset_iff,mem_union,twoComponentShore,E,u,v]
    rw [hPair,← not_le]
    tauto
  rw [he] at h
  exact h

/-- Check all retention requirements for a block supplied by its original-vertex shore. -/
noncomputable def Machine.retentionBlock : Machine :=
  (Machine.takeFramePayload.compose Machine.retentionCore).andQuery bankMultiplicity

theorem Machine.runs_retentionBlock (G : Graph) (P X Y : Edges G) (hP : G.forest P) (e : E G) :
    Machine.retentionBlock.runs (retentionBankInput G P X Y e (G.blockShore P X e))
      [decide (G.retainedShore P X Y e)] := by
  let S := G.blockShore P X e
  have hc := Machine.runs_compose _ _ _ _ _
    (Machine.runs_takeFramePayload (endpointFrame G (e,false)) (retentionCoreInput G P X Y S))
    (Machine.runs_retentionCore G P X Y hP S)
  have h := Machine.runs_andQuery _ _ hc (runs_bankMultiplicity G P X Y e S)
  rw [← Bool.decide_and] at h
  have he : (G.shoreConnected (P ∪ Y) S ∧ (∀ d, G.coreAt P X Y S d)) ∧
      (G.twoComponentShore P e S → 2 ≤ (G.induceEdges X S).card → 2 ≤ (G.induceEdges Y S).card) ↔
        G.retainedShore P X Y e := by
    simp only [retainedShore,S,coreAt,and_assoc]
  rw [decide_eq_decide.mpr he] at h
  exact h

end BoundedWeights
