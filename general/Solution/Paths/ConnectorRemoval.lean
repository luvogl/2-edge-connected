module

public import Solution.Paths.ShortMask
public import Solution.Paths.IntervalRetention
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedQueries
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Solution.Optimization.ResidueTest

/-! Mark the connector at index two past each selected short-interval start. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

private noncomputable def testConnectorIndex : Machine :=
  let k := Machine.frameField 0
  let desired := Machine.frameField 1
  let mask := Machine.dropFrameFields 2
  let marked := (k.pairOutput mask).compose Machine.bitAt
  let number := (k.compose (Machine.unaryLengthAffine 1 2)).compose Machine.unaryRat
  marked.andQuery ((desired.pairOutput number).compose Machine.equalRatFrame)

private theorem runs_testConnectorIndex (w j : ℕ) (Q : Finset ℕ) (k : Fin w) :
    testConnectorIndex.runs (frameFields [List.replicate k.val true,ratWord j] (setWord (natMask w Q)))
      [decide (k.val ∈ Q ∧ j = k.val+2)] := by
  let fields := [List.replicate k.val true,ratWord j]
  let x := frameFields fields (setWord (natMask w Q))
  have hk := Machine.runs_frameField fields (setWord (natMask w Q)) 0 (by simp [fields])
  have hj := Machine.runs_frameField fields (setWord (natMask w Q)) 1 (by simp [fields])
  have hm := Machine.runs_dropFrameFields fields (setWord (natMask w Q)) 2 (by simp [fields])
  change (Machine.frameField 0).runs x (List.replicate k.val true) at hk
  change (Machine.frameField 1).runs x (ratWord j) at hj
  change (Machine.dropFrameFields 2).runs x (setWord (natMask w Q)) at hm
  have hb := Machine.runs_bitAt (setWord (natMask w Q)) k.val (by simp [setWord])
  have hval (h : k.val < (setWord (natMask w Q)).length) : (setWord (natMask w Q))[k.val] = decide (k.val ∈ Q) := by
    simp only [setWord,List.getElem_ofFn,natMask,mem_filter,mem_univ,true_and]
  rw [hval] at hb
  have hM := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hk hm) hb
  have hn := Machine.runs_unaryLengthAffine 1 2 (List.replicate k.val true)
  simp only [List.length_replicate,Nat.mul_one] at hn
  have hK := Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hk hn) (Machine.runs_unaryRat (k.val+2))
  have hE := Machine.runs_equalRatFrame (j : ℚ) ((k.val+2 : ℕ) : ℚ)
  have he : decide ((j : ℚ) = ((k.val+2 : ℕ) : ℚ)) = decide (j = k.val+2) := decide_eq_decide.mpr (by norm_cast)
  rw [he] at hE
  have hR := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hj hK) hE
  simpa only [testConnectorIndex,← Bool.decide_and] using Machine.runs_andQuery _ _ hM hR

private noncomputable def connectorRemovalBit : Machine :=
  let f := Machine.frameField 0
  let ctx := Machine.frameField 1
  let qs := Machine.dropFrameFields 2
  let J := ctx.compose (Machine.frameField 3)
  let paid := (f.pairOutput J).compose Machine.bitAt
  let m := ctx.compose Machine.longContextCount
  let idx := (f.pairOutput ctx).compose (Machine.chainEndpointsAt.compose Machine.connectorNumber)
  let test := (m.pairOutput (idx.pairOutput qs)).compose (Machine.indexedExists testConnectorIndex)
  paid.andQuery test

private theorem runs_connectorRemovalBit (G : Graph) {F J Y : Edges G} {r : V G} (hT : G.tree (F ∪ J))
    (hO : G.ChainOrder (F ∪ J) r) (hy : ∀ e ∈ Y, 2 ≤ (G.route (F ∪ J) e ∩ J).card) (f : E G) :
    connectorRemovalBit.runs (frameFields [List.replicate f.val true,chainContextWord G F J r]
      (setWord (natMask G.m (G.pairedStarts F J Y r)))) [decide (f ∈ G.removedConnectors F J Y r)] := by
  let c := chainContextWord G F J r
  let Q := G.pairedStarts F J Y r
  let mq := setWord (natMask G.m Q)
  let j := G.connectorIndex (F ∪ J) r J f
  let fields := [List.replicate f.val true,c]
  let x := frameFields fields mq
  have hf := Machine.runs_frameField fields mq 0 (by simp [fields])
  have hc := Machine.runs_frameField fields mq 1 (by simp [fields])
  have hq := Machine.runs_dropFrameFields fields mq 2 (by simp [fields])
  change (Machine.frameField 0).runs x (List.replicate f.val true) at hf
  change (Machine.frameField 1).runs x c at hc
  change (Machine.dropFrameFields 2).runs x mq at hq
  have hJ := Machine.runs_frameField [List.replicate r.val true,graphWord G,setWord F,setWord J,setWord (F ∪ J)] [] 3 (by simp)
  change (Machine.frameField 3).runs c (setWord J) at hJ
  have hj := Machine.runs_compose _ _ _ _ _ hc hJ
  have hb := Machine.runs_bitAt (setWord J) f.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
  have hpaid := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hf hj) hb
  have hm := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_longContextCount G F J r)
  have hi := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hf hc)
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_chainEndpointsAt G F J r f) (Machine.runs_connectorNumber G hO f))
  have hi' := Machine.runs_pairOutput _ _ x _ _ hm (Machine.runs_pairOutput _ _ x _ _ hi hq)
  have he := Machine.runs_indexedExists testConnectorIndex G.m (frameWord (ratWord j) mq)
    (fun k : Fin G.m => k.val ∈ Q ∧ j = k.val+2) (runs_testConnectorIndex G.m j Q)
  have hQ : Q ⊆ range G.m := by
    have hb : J.card ≤ G.m := by simpa using card_le_univ J
    exact (G.pairedStarts_valid hT hO hy).1.trans
      ((G.shortStarts_subset_range hT hO hy).trans (range_mono (by omega)))
  have heq : (∃ k : Fin G.m, k.val ∈ Q ∧ j = k.val+2) ↔ ∃ k ∈ Q, j = k+2 := by
    constructor
    · rintro ⟨k,hk,h⟩
      exact ⟨k.val,hk,h⟩
    · rintro ⟨k,hk,h⟩
      exact ⟨⟨k,mem_range.mp (hQ hk)⟩,hk,h⟩
  have htest := Machine.runs_compose _ _ _ _ _ hi' he
  simpa only [connectorRemovalBit,removedConnectors,mem_filter,← Bool.decide_and,heq] using
    Machine.runs_andQuery _ _ hpaid htest

noncomputable def Machine.removedConnectorsMask : Machine :=
  let count := Machine.keepFrameContext.compose Machine.longContextCount
  (count.pairOutput Machine.identityWord).compose (Machine.indexedBatch connectorRemovalBit)

theorem Machine.runs_removedConnectorsMask (G : Graph) {F J Y : Edges G} {r : V G} (hT : G.tree (F ∪ J))
    (hO : G.ChainOrder (F ∪ J) r) (hy : ∀ e ∈ Y, 2 ≤ (G.route (F ∪ J) e ∩ J).card) :
    Machine.removedConnectorsMask.runs (frameWord (chainContextWord G F J r)
      (setWord (natMask G.m (G.pairedStarts F J Y r)))) (setWord (G.removedConnectors F J Y r)) := by
  let c := chainContextWord G F J r
  let q := setWord (natMask G.m (G.pairedStarts F J Y r))
  let w := frameWord c q
  have hm := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext c q) (Machine.runs_longContextCount G F J r)
  have h := Machine.runs_indexedBatch connectorRemovalBit G.m w _ (runs_connectorRemovalBit G hT hO hy)
  rw [flatten_ofFn_singleton] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hm (Machine.runs_identityWord w)) h

end WeightedECSS
