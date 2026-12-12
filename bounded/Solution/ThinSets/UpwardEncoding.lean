module

public import Model
public import Solution.Machines.Framing
public import Solution.Machines.Batch
public import Solution.ThinSets.GreedyCover
import Solution.Graph.RootedSegments
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskTests
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Recognize an upward segment from the table of root paths. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
attribute [local instance] Classical.propDecidable

private noncomputable def segmentQuery : Machine :=
  let next := Machine.takeFramePayload
  let state := next.compose (next.compose next)
  let paths := state.compose Machine.keepFrameContext
  let segment := state.compose next
  let u := next.compose Machine.keepFrameContext
  let v := Machine.keepFrameContext
  let low := (u.pairOutput paths).compose Machine.batchAt
  let high := (v.pairOutput paths).compose Machine.batchAt
  let difference := (high.pairOutput low).compose (Machine.zipMasks (fun x y => x && !y))
  ((low.pairOutput high).compose Machine.subsetMask).andQuery
    ((difference.pairOutput segment).compose Machine.equalMasks)

private def rootPathsWord (G : Graph) (T : Edges G) (r : V G) : Word :=
  wordBatch (List.ofFn fun v : V G => setWord (G.path T r v))

private def upwardBody (G : Graph) (T : Edges G) (r : V G) (A : Edges G) : Word :=
  frameWord (List.replicate G.n true) (frameWord (rootPathsWord G T r) (setWord A))

private def segmentCandidate (G : Graph) (T : Edges G) (r : V G) (A : Edges G) (u v : V G) : Prop :=
  G.path T r u ⊆ G.path T r v ∧ G.path T r v \ G.path T r u = A

private lemma runs_segmentQuery (G : Graph) (T : Edges G) (r : V G) (A : Edges G) (u v : V G) :
    segmentQuery.runs (frameWord (List.replicate v.val true) (frameWord (List.replicate u.val true) (upwardBody G T r A)))
      [decide (segmentCandidate G T r A u v)] := by
  classical
  let paths := rootPathsWord G T r
  let mask := setWord A
  let words := frameWord paths mask
  let body := upwardBody G T r A
  let earlier := frameWord (List.replicate u.val true) body
  let input := frameWord (List.replicate v.val true) earlier
  have hUrec := Machine.runs_takeFramePayload (List.replicate v.val true) earlier
  have hCounts := Machine.runs_compose _ _ _ _ _
    (Machine.runs_takeFramePayload (List.replicate u.val true) body)
    (Machine.runs_takeFramePayload (List.replicate G.n true) words)
  have hState := Machine.runs_compose _ _ _ _ _ hUrec hCounts
  have hPaths := Machine.runs_compose _ _ _ _ _ hState (Machine.runs_keepFrameContext paths mask)
  have hMask := Machine.runs_compose _ _ _ _ _ hState (Machine.runs_takeFramePayload paths mask)
  have hu := Machine.runs_compose _ _ _ _ _ hUrec (Machine.runs_keepFrameContext (List.replicate u.val true) body)
  have hv := Machine.runs_keepFrameContext (List.replicate v.val true) earlier
  let L := G.path T r u
  let R := G.path T r v
  have hl := Machine.runs_batchAt (List.ofFn fun w : V G => setWord (G.path T r w)) u.val (by simp)
  have hh := Machine.runs_batchAt (List.ofFn fun w : V G => setWord (G.path T r w)) v.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hl hh
  have hLow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hu hPaths) hl
  have hHigh := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hv hPaths) hh
  have hSub := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hLow hHigh)
    (Machine.runs_subsetMask L R)
  have hZip := Machine.runs_zipMasks (fun x y => x && !y) (setWord R) (setWord L) (by simp [setWord])
  rw [zipMasks_setWord _ R L (R \ L) (fun e => by simp [mem_sdiff,Bool.decide_and])] at hZip
  have hDiff := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hHigh hLow) hZip
  have hEq := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hDiff hMask)
    (Machine.runs_equalMasks (R \ L) A)
  have hflag : (decide (L ⊆ R) && decide (R \ L = A)) = decide (segmentCandidate G T r A u v) := by
    by_cases hl : L ⊆ R <;> by_cases he : R \ L = A <;> simp [segmentCandidate,← show L = G.path T r u from rfl,
      ← show R = G.path T r v from rfl,hl,he]
  have h := Machine.runs_andQuery _ _ hSub hEq
  rw [hflag] at h
  exact h

private noncomputable def checkTail : Machine :=
  let size := Machine.takeFramePayload.compose Machine.keepFrameContext
  (size.pairOutput Machine.identityWord).compose ((Machine.indexedBatch segmentQuery).compose Machine.anyBit)

private lemma runs_checkTail (G : Graph) (T : Edges G) (r : V G) (A : Edges G) (u : V G) :
    checkTail.runs (frameWord (List.replicate u.val true) (upwardBody G T r A))
      [decide (∃ v, segmentCandidate G T r A u v)] := by
  classical
  let body := upwardBody G T r A
  let word := frameWord (List.replicate u.val true) body
  let bits := List.ofFn fun v : V G => decide (segmentCandidate G T r A u v)
  have hn := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (List.replicate u.val true) body)
    (Machine.runs_keepFrameContext (List.replicate G.n true) (frameWord (rootPathsWord G T r) (setWord A)))
  have hp := Machine.runs_pairOutput _ _ word _ _ hn (Machine.runs_identityWord word)
  have hs := Machine.runs_indexedBatch segmentQuery G.n word (fun v => [decide (segmentCandidate G T r A u v)])
    (fun v => runs_segmentQuery G T r A u v)
  rw [flatten_ofFn_singleton] at hs
  have hAny : bits.any id = decide (∃ v, segmentCandidate G T r A u v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bits,List.any_eq_true,List.mem_ofFn,id_eq,decide_eq_true_eq]
    exact ⟨fun ⟨_,⟨v,rfl⟩,hv⟩ => ⟨v,of_decide_eq_true hv⟩,fun ⟨v,hv⟩ => ⟨_,⟨v,rfl⟩,decide_eq_true hv⟩⟩
  have hb := Machine.runs_anyBit bits
  rw [hAny] at hb
  exact Machine.runs_compose _ _ _ _ _ hp (Machine.runs_compose _ _ _ _ _ hs hb)

private lemma upward_iff (G : Graph) (T : Edges G) (hT : G.tree T) (r : V G) (A : Edges G) :
    (∃ u v, segmentCandidate G T r A u v) ↔ G.upward T r A := by
  constructor
  · rintro ⟨u,v,hsub,hA⟩
    rw [← hA]
    exact ⟨u,v,(path_eq_sdiff_of_root_subset G hT r u v hsub).symm,sdiff_subset⟩
  · rintro ⟨u,v,rfl,h⟩
    obtain ⟨hsub,he⟩ := upward_path_split G hT r u v h
    exact ⟨u,v,hsub,he.symm⟩

/-- Test the segment mask using a vertex count and the table of root paths. -/
noncomputable def Machine.upwardMask : Machine :=
  (Machine.keepFrameContext.pairOutput Machine.identityWord).compose
    ((Machine.indexedBatch checkTail).compose Machine.anyBit)

theorem Machine.runs_upwardMask (G : Graph) (T : Edges G) (hT : G.tree T) (r : V G) (A : Edges G)
    [Decidable (G.upward T r A)] :
    Machine.upwardMask.runs (frameWord (List.replicate G.n true)
      (frameWord (wordBatch (List.ofFn fun v : V G => setWord (G.path T r v))) (setWord A)))
      [decide (G.upward T r A)] := by
  classical
  let input := upwardBody G T r A
  let bits := List.ofFn fun u : V G => decide (∃ v, segmentCandidate G T r A u v)
  have hp := Machine.runs_pairOutput _ _ input _ _
    (Machine.runs_keepFrameContext (List.replicate G.n true) (frameWord (rootPathsWord G T r) (setWord A)))
    (Machine.runs_identityWord input)
  have hs := Machine.runs_indexedBatch checkTail G.n input (fun u => [decide (∃ v, segmentCandidate G T r A u v)])
    (fun u => runs_checkTail G T r A u)
  rw [flatten_ofFn_singleton] at hs
  have hAny : bits.any id = decide (G.upward T r A) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bits,List.any_eq_true,List.mem_ofFn,id_eq,decide_eq_true_eq,← upward_iff G T hT r A]
    exact ⟨fun ⟨_,⟨u,rfl⟩,hu⟩ => ⟨u,of_decide_eq_true hu⟩,fun ⟨u,hu⟩ => ⟨_,⟨u,rfl⟩,decide_eq_true hu⟩⟩
  have hb := Machine.runs_anyBit bits
  rw [hAny] at hb
  exact Machine.runs_compose _ _ _ _ _ hp (Machine.runs_compose _ _ _ _ _ hs hb)

end BoundedWeights
