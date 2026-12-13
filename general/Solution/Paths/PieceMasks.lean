module

public import Solution.Paths.PieceTables
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.DegreeEncoding
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskOperations
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Read the closed-cycle labels, open path labels, and labels between pieces. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

private theorem mem_closedPathEdges_iff (G : Graph) (P J : Edges G) (f : E G) :
    f ∈ G.closedPathEdges P J ↔ f ∈ P ∪ J ∧ G.component (P ∪ J) (G.ends f).1 ∈ G.closedPieces P J := by
  constructor
  · intro h
    obtain ⟨C,hC,hf⟩ := mem_biUnion.mp h
    obtain ⟨hf,hu,_⟩ := mem_filter.mp hf
    exact ⟨hf,G.component_eq_of_mem (mem_sdiff.mp hC).1 hu ▸ hC⟩
  · rintro ⟨hf,hC⟩
    let C := G.component (P ∪ J) (G.ends f).1
    have hl : (G.ends f).1 ∈ C := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
    have hr : (G.ends f).2 ∈ C := (G.mem_component_iff _ _ _).mpr (G.joined_of_mem hf)
    exact mem_biUnion.mpr ⟨C,hC,mem_filter.mpr ⟨hf,hl,hr⟩⟩

theorem Graph.openPathEdges_eq_sdiff (G : Graph) (P J : Edges G) :
    G.openPathEdges P J = (P ∪ J) \ G.closedPathEdges P J := by
  have hd : Disjoint (G.closedPathEdges P J) (G.openPathEdges P J) := by
    apply disjoint_left.mpr
    intro f hC hA
    obtain ⟨D,hD,hfD⟩ := mem_biUnion.mp hA
    have hd := (G.component_eq_of_mem (mem_filter.mp hD).1 (mem_filter.mp hfD).2.1)
    exact (mem_sdiff.mp ((mem_closedPathEdges_iff G P J f).mp hC).2).2 (hd.symm ▸ hD)
  rw [← G.closed_open_cover P J]
  ext f
  simp only [mem_sdiff,mem_union]
  exact ⟨fun h => ⟨Or.inr h,fun hh => disjoint_left.mp hd hh h⟩,
    fun h => h.1.resolve_left h.2⟩

private noncomputable def pieceEndRow : Machine :=
  let label := Machine.frameField 0
  let graph := Machine.frameField 1
  let table := Machine.frameField 2
  let endpoints := (label.pairOutput graph).compose Machine.edgeEndpointsAt
  let u := endpoints.compose Machine.keepFrameContext
  (u.pairOutput table).compose Machine.batchAt

private theorem runs_pieceEndRow (G : Graph) (P J A : Edges G) (f : E G) :
    pieceEndRow.runs (frameFields [List.replicate f.val true,graphWord G,pieceRowsWord G P J] (setWord A))
      (pieceRowWord G P J (G.ends f).1) := by
  let fields := [List.replicate f.val true,graphWord G,pieceRowsWord G P J]
  let w := frameFields fields (setWord A)
  have he := Machine.runs_frameField fields (setWord A) 0 (by simp [fields])
  have hg := Machine.runs_frameField fields (setWord A) 1 (by simp [fields])
  have ht := Machine.runs_frameField fields (setWord A) 2 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate f.val true) at he
  change (Machine.frameField 1).runs w (graphWord G) at hg
  change (Machine.frameField 2).runs w (pieceRowsWord G P J) at ht
  have hend := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hg) (Machine.runs_edgeEndpointsAt G f)
  have hu := Machine.runs_compose _ _ _ _ _ hend (Machine.runs_keepFrameContext
    (List.replicate (G.ends f).1.val true) (List.replicate (G.ends f).2.val true))
  have ha := Machine.runs_batchAt (List.ofFn (pieceRowWord G P J)) (G.ends f).1.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at ha
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hu ht) ha

private noncomputable def selectedPieceEdge : Machine :=
  ((Machine.frameField 0).pairOutput (Machine.dropFrameFields 3)).compose Machine.bitAt

private theorem runs_selectedPieceEdge (G : Graph) (P J A : Edges G) (f : E G) :
    selectedPieceEdge.runs (frameFields [List.replicate f.val true,graphWord G,pieceRowsWord G P J] (setWord A))
      [decide (f ∈ A)] := by
  let fields := [List.replicate f.val true,graphWord G,pieceRowsWord G P J]
  let w := frameFields fields (setWord A)
  have he := Machine.runs_frameField fields (setWord A) 0 (by simp [fields])
  have ha := Machine.runs_dropFrameFields fields (setWord A) 3 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate f.val true) at he
  change (Machine.dropFrameFields 3).runs w (setWord A) at ha
  have hb := Machine.runs_bitAt (setWord A) f.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he ha) hb

private noncomputable def closedPieceBit : Machine :=
  selectedPieceEdge.andQuery (pieceEndRow.compose Machine.takeFramePayload)

private theorem runs_closedPieceBit (G : Graph) (P J : Edges G) (f : E G) :
    closedPieceBit.runs (frameFields [List.replicate f.val true,graphWord G,pieceRowsWord G P J] (setWord (P ∪ J)))
      [decide (f ∈ G.closedPathEdges P J)] := by
  let C := G.component (P ∪ J) (G.ends f).1
  have hr := Machine.runs_compose _ _ _ _ _ (runs_pieceEndRow G P J (P ∪ J) f)
    (Machine.runs_takeFramePayload (setWord C) [decide (C ∈ G.closedPieces P J)])
  simpa only [closedPieceBit,← Bool.decide_and,mem_closedPathEdges_iff] using
    Machine.runs_andQuery _ _ (runs_selectedPieceEdge G P J (P ∪ J) f) hr

private noncomputable def betweenPieceBit : Machine :=
  let row := pieceEndRow.compose Machine.keepFrameContext
  let label := Machine.frameField 0
  let graph := Machine.frameField 1
  let endpoints := (label.pairOutput graph).compose Machine.edgeEndpointsAt
  let v := endpoints.compose Machine.takeFramePayload
  let inPiece := (v.pairOutput row).compose Machine.bitAt
  selectedPieceEdge.andQuery inPiece.negateBit

private theorem runs_betweenPieceBit (G : Graph) (P J X : Edges G) (f : E G) :
    betweenPieceBit.runs (frameFields [List.replicate f.val true,graphWord G,pieceRowsWord G P J] (setWord X))
      [decide (f ∈ G.betweenPieces P J X)] := by
  let fields := [List.replicate f.val true,graphWord G,pieceRowsWord G P J]
  let w := frameFields fields (setWord X)
  let C := G.component (P ∪ J) (G.ends f).1
  let v := (G.ends f).2
  have hr := Machine.runs_compose _ _ _ _ _ (runs_pieceEndRow G P J X f)
    (Machine.runs_keepFrameContext (setWord C) [decide (C ∈ G.closedPieces P J)])
  have he := Machine.runs_frameField fields (setWord X) 0 (by simp [fields])
  have hg := Machine.runs_frameField fields (setWord X) 1 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate f.val true) at he
  change (Machine.frameField 1).runs w (graphWord G) at hg
  have hend := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hg) (Machine.runs_edgeEndpointsAt G f)
  have hv := Machine.runs_compose _ _ _ _ _ hend (Machine.runs_takeFramePayload
    (List.replicate (G.ends f).1.val true) (List.replicate v.val true))
  have hb := Machine.runs_bitAt (setWord C) v.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
  change Machine.bitAt.runs (frameWord (List.replicate v.val true) (setWord C)) [decide (v ∈ C)] at hb
  have heq : decide (v ∈ C) = decide (G.joined (P ∪ J) (G.ends f).1 v) := decide_eq_decide.mpr (G.mem_component_iff _ _ _)
  rw [heq] at hb
  have hnot := Machine.runs_negateBit _ (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hv hr) hb)
  simpa only [betweenPieceBit,← decide_not,← Bool.decide_and,betweenPieces,mem_filter,v] using
    Machine.runs_andQuery _ _ (runs_selectedPieceEdge G P J X f) hnot

noncomputable def Machine.pieceEdgeMask (between : Bool) : Machine :=
  let m := (Machine.frameField 0).compose Machine.edgeCount
  (m.pairOutput Machine.identityWord).compose (Machine.indexedBatch (if between then betweenPieceBit else closedPieceBit))

theorem Machine.runs_closedPieceMask (G : Graph) (P J : Edges G) :
    (Machine.pieceEdgeMask false).runs (frameFields [graphWord G,pieceRowsWord G P J] (setWord (P ∪ J)))
      (setWord (G.closedPathEdges P J)) := by
  let fields := [graphWord G,pieceRowsWord G P J]
  let w := frameFields fields (setWord (P ∪ J))
  have hg := Machine.runs_frameField fields (setWord (P ∪ J)) 0 (by simp [fields])
  change (Machine.frameField 0).runs w (graphWord G) at hg
  have hn := Machine.runs_edgeCount G []
  rw [List.append_nil] at hn
  have hM := Machine.runs_compose _ _ _ _ _ hg hn
  have h := Machine.runs_indexedBatch closedPieceBit G.m w _ (runs_closedPieceBit G P J)
  rw [flatten_ofFn_singleton] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hM (Machine.runs_identityWord w)) h

theorem Machine.runs_betweenPieceMask (G : Graph) (P J X : Edges G) :
    (Machine.pieceEdgeMask true).runs (frameFields [graphWord G,pieceRowsWord G P J] (setWord X))
      (setWord (G.betweenPieces P J X)) := by
  let fields := [graphWord G,pieceRowsWord G P J]
  let w := frameFields fields (setWord X)
  have hg := Machine.runs_frameField fields (setWord X) 0 (by simp [fields])
  change (Machine.frameField 0).runs w (graphWord G) at hg
  have hn := Machine.runs_edgeCount G []
  rw [List.append_nil] at hn
  have hM := Machine.runs_compose _ _ _ _ _ hg hn
  have h := Machine.runs_indexedBatch betweenPieceBit G.m w _ (runs_betweenPieceBit G P J X)
  rw [flatten_ofFn_singleton] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hM (Machine.runs_identityWord w)) h

end WeightedECSS
