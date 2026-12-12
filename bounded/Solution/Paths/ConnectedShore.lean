module

public import Solution.Paths.DeletionTables
public import Solution.Paths.RetentionQueries
import Solution.Graph.Connectivity
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedQueries
import Solution.Machines.MaskTests
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Check that each vertex of a shore reaches all vertices of that shore. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

private noncomputable def connectsShore : Machine :=
  let index := Machine.keepFrameContext
  let payload := Machine.takeFramePayload
  let shore := payload.compose Machine.keepFrameContext
  let table := payload.compose Machine.takeFramePayload
  let member := (index.pairOutput shore).compose Machine.bitAt
  let row := (index.pairOutput table).compose Machine.batchAt
  let spans := (shore.pairOutput row).compose Machine.subsetMask
  member.negateBit.orQuery spans

private lemma runs_connectsShore (G : Graph) (A : Edges G) (S : Shore G) (u : V G) :
    connectsShore.runs (frameWord (List.replicate u.val true) (shoreConnectivityTable G A S))
      [decide (u ∈ S → ∀ v ∈ S, G.shoreJoined A S u v)] := by
  let H := G.induceEdges A S
  let i := List.replicate u.val true
  let rows := List.ofFn fun v : V G => setWord (G.component H v)
  let t := shoreConnectivityTable G A S
  let w := frameWord i t
  have hi := Machine.runs_keepFrameContext i t
  have hd := Machine.runs_takeFramePayload i t
  have hs := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext (setWord S) (wordBatch rows))
  have ht := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload (setWord S) (wordBatch rows))
  have hb := Machine.runs_bitAt (setWord S) u.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
  have hMember := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hs) hb
  have hAt := Machine.runs_batchAt rows u.val (by simp [rows])
  simp only [rows,List.getElem_ofFn,Fin.eta] at hAt
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi ht) hAt
  have hTest := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hs hRow)
    (Machine.runs_subsetMask S (G.component H u))
  have h := Machine.runs_orQuery _ _ (Machine.runs_negateBit _ hMember) hTest
  have he : (!decide (u ∈ S) || decide (S ⊆ G.component H u)) =
      decide (u ∈ S → ∀ v ∈ S, G.shoreJoined A S u v) := by
    rw [← decide_not,← Bool.decide_or]
    apply decide_eq_decide.mpr
    constructor
    · rintro (hn | hsub) hu v hv
      · exact (hn hu).elim
      · exact ⟨hu,hv,(mem_component_iff G _ _ _).mp (hsub hv)⟩
    · intro hj
      by_cases hu : u ∈ S
      · exact Or.inr (fun v hv => (mem_component_iff G _ _ _).mpr (hj hu v hv).2.2)
      · exact Or.inl hu
  rw [he] at h
  exact h

noncomputable def Machine.shoreConnectedQuery : Machine := Machine.indexedAll connectsShore

theorem Machine.runs_shoreConnectedQuery (G : Graph) (A : Edges G) (S : Shore G) :
    Machine.shoreConnectedQuery.runs (frameWord (List.replicate G.n true) (shoreConnectivityTable G A S))
      [decide (G.shoreConnected A S)] := by
  have h := Machine.runs_indexedAll connectsShore G.n _ (fun u => u ∈ S → ∀ v ∈ S, G.shoreJoined A S u v)
    (runs_connectsShore G A S)
  have he : (∀ u ∈ S, ∀ v ∈ S, G.shoreJoined A S u v) ↔ G.shoreConnected A S := Iff.rfl
  rw [decide_eq_decide.mpr he] at h
  exact h

end BoundedWeights
