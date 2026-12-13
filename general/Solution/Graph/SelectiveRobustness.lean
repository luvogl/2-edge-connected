module

public import Solution.Graph.DeletionEncoding
import Solution.Graph.Connectivity
import Solution.Machines.BitQueries
import Solution.Machines.Composition
public import Solution.Machines.FrameFields
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms
import Solution.Machines.IndexedQueries
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryLookups

/-! Check a specified pair under deletions drawn from a marked subset. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def joinQueryWord (G : Graph) (A : Edges G) (u v : V G) : Word :=
  frameFields [List.replicate v.val true, graphWord G, List.replicate u.val true] (setWord A)

noncomputable def Machine.connectedOnMask : Machine :=
  let components := ((Machine.frameField 1).concatOutput (Machine.dropFrameFields 3)).compose
    Machine.markedComponentMasks
  let row := ((Machine.frameField 2).pairOutput components).compose Machine.batchAt
  ((Machine.frameField 0).pairOutput row).compose Machine.bitAt

theorem Machine.runs_connectedOnMask (G : Graph) (A : Edges G) (u v : V G) :
    Machine.connectedOnMask.runs (joinQueryWord G A u v) [decide (G.joined A u v)] := by
  let fields := [List.replicate v.val true, graphWord G, List.replicate u.val true]
  let input := joinQueryWord G A u v
  have hv := Machine.runs_frameField fields (setWord A) 0 (by simp [fields])
  have hg := Machine.runs_frameField fields (setWord A) 1 (by simp [fields])
  have hu := Machine.runs_frameField fields (setWord A) 2 (by simp [fields])
  have ha := Machine.runs_dropFrameFields fields (setWord A) 3 (by simp [fields])
  change (Machine.frameField 0).runs input (List.replicate v.val true) at hv
  change (Machine.frameField 1).runs input (graphWord G) at hg
  change (Machine.frameField 2).runs input (List.replicate u.val true) at hu
  change (Machine.dropFrameFields 3).runs input (setWord A) at ha
  have hc := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hg ha)
    (Machine.runs_markedComponentMasks G A)
  have hr := Machine.runs_batchAt (List.ofFn fun w : V G => setWord (G.component A w)) u.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hr
  have hrow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hu hc) hr
  have hbit := Machine.runs_bitAt (setWord (G.component A u)) v.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hbit
  change Machine.bitAt.runs (frameWord _ (setWord (G.component A u))) [decide (v ∈ G.component A u)] at hbit
  rw [show decide (v ∈ G.component A u) = decide (G.joined A u v) from decide_eq_decide.mpr
    (G.mem_component_iff A u v)] at hbit
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hv hrow) hbit

private noncomputable def selectiveDeletionQuery : Machine :=
  let label := Machine.frameField 0
  let allowed := Machine.frameField 1
  let outside := ((label.pairOutput allowed).compose Machine.bitAt).negateBit
  let after := (label.pairOutput (Machine.dropFrameFields 2)).compose Machine.connectedAfterErase
  outside.orQuery after

private theorem runs_selectiveDeletionQuery (G : Graph) (A W : Edges G) (u v : V G) (f : E G) :
    selectiveDeletionQuery.runs (frameFields [List.replicate f.val true,setWord W] (joinQueryWord G A u v))
      [decide (f ∉ W ∨ G.joined (A.erase f) u v)] := by
  let fields := [List.replicate f.val true,setWord W]
  let q := joinQueryWord G A u v
  let input := frameFields fields q
  have hf := Machine.runs_frameField fields q 0 (by simp [fields])
  have hw := Machine.runs_frameField fields q 1 (by simp [fields])
  have ht := Machine.runs_dropFrameFields fields q 2 (by simp [fields])
  change (Machine.frameField 0).runs input (List.replicate f.val true) at hf
  change (Machine.frameField 1).runs input (setWord W) at hw
  change (Machine.dropFrameFields 2).runs input q at ht
  have hb := Machine.runs_bitAt (setWord W) f.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
  have hnot := Machine.runs_negateBit _ (Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ hf hw) hb)
  have hg := Machine.runs_connectedAfterErase G A u v f
  simp only [Graph.mem_component_iff] at hg
  have h := Machine.runs_orQuery _ _ hnot (Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ hf ht) hg)
  simpa only [selectiveDeletionQuery, ← decide_not, ← Bool.decide_or] using h

noncomputable def Machine.selectiveRobustness : Machine :=
  let count := (Machine.frameField 0).compose (Machine.unaryLengthAffine 1 0)
  let deletes := (count.pairOutput Machine.identityWord).compose (Machine.indexedAll selectiveDeletionQuery)
  (Machine.takeFramePayload.compose Machine.connectedOnMask).andQuery deletes

theorem Machine.runs_selectiveRobustness (G : Graph) (A W : Edges G) (u v : V G) :
    Machine.selectiveRobustness.runs (frameWord (setWord W) (joinQueryWord G A u v))
      [decide (G.joined A u v ∧ ∀ f ∈ W, G.joined (A.erase f) u v)] := by
  let q := joinQueryWord G A u v
  let input := frameWord (setWord W) q
  have hc := Machine.runs_frameField [setWord W] q 0 (by simp)
  change (Machine.frameField 0).runs input (setWord W) at hc
  have hlen := Machine.runs_unaryLengthAffine 1 0 (setWord W)
  simp only [Nat.mul_one,Nat.add_zero,setWord,List.length_ofFn] at hlen
  have hn := Machine.runs_compose _ _ _ _ _ hc hlen
  have hd := Machine.runs_indexedAll selectiveDeletionQuery G.m input
    (fun f => f ∉ W ∨ G.joined (A.erase f) u v) (runs_selectiveDeletionQuery G A W u v)
  have hds := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ hn (Machine.runs_identityWord input)) hd
  have hj := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (setWord W) q)
    (Machine.runs_connectedOnMask G A u v)
  have he : (∀ f, f ∉ W ∨ G.joined (A.erase f) u v) ↔ (∀ f ∈ W, G.joined (A.erase f) u v) :=
    ⟨fun h f hf => (h f).resolve_left (fun hn => hn hf), fun h f => em (f ∈ W) |>.elim
      (fun hf => Or.inr (h f hf)) Or.inl⟩
  simpa only [Machine.selectiveRobustness,← Bool.decide_and,he] using Machine.runs_andQuery _ _ hj hds

end WeightedECSS
