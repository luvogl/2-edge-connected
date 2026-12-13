module

public import Solution.Paths.PieceSets
public import Solution.Machines.FrameFields
public import Solution.Machines.Batch
import Solution.Graph.ComponentEncoding
import Solution.Graph.Connectivity
import Solution.Graph.DegreeTwoComponents
import Solution.Machines.Composition
import Solution.Machines.FlagCounts
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskRanks
import Solution.Machines.NaturalComparison
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Solution.Paths.InducedMask

/-! Read each working component and mark the components that are cycles. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

private theorem closed_iff_size {G : Graph} {P J : Edges G} (hD : ∀ v, G.degree (P ∪ J) v ≤ 2)
    (hloop : ∀ e ∈ P ∪ J, (G.ends e).1 ≠ (G.ends e).2) {C : Shore G} (hC : C ∈ G.components (P ∪ J)) :
    (G.internal (P ∪ J) C).card = C.card ↔ C ∈ G.closedPieces P J := by
  rcases G.degreeTwo_component hC hD hloop with h | h
  · have hs := G.open_piece_forest_card hC h.1
    have hl : (G.internal (P ∪ J) C).card ≠ C.card := by omega
    have hn : C ∉ G.closedPieces P J := fun h' => (mem_sdiff.mp h').2 (mem_filter.mpr ⟨hC,h.1⟩)
    exact ⟨fun h => (hl h).elim,fun h => (hn h).elim⟩
  · refine ⟨fun _ => mem_sdiff.mpr ⟨hC,?_⟩,fun _ => h.1⟩
    intro h'
    have hc := G.open_piece_forest_card hC (mem_filter.mp h').2
    have hb := h.1
    omega

@[expose] def pieceRowWord (G : Graph) (P J : Edges G) (v : V G) : Word :=
  let C := G.component (P ∪ J) v
  frameWord (setWord C) [decide (C ∈ G.closedPieces P J)]

@[expose] def pieceRowsWord (G : Graph) (P J : Edges G) : Word := wordBatch (List.ofFn (pieceRowWord G P J))

private noncomputable def pieceTableRow : Machine :=
  let v := Machine.frameField 0
  let masks := Machine.frameField 1
  let graph := Machine.frameField 2
  let T := Machine.dropFrameFields 3
  let C := (v.pairOutput masks).compose Machine.batchAt
  let induced := (graph.pairOutput (T.pairOutput C)).compose Machine.induceEdgeMask
  let edges := induced.compose Machine.countFlags
  let vertices := C.compose Machine.countFlags
  (C.pairOutput ((edges.pairOutput vertices).compose Machine.equalNat)).compose Machine.frameEntry

private theorem runs_pieceTableRow (G : Graph) (P J : Edges G) (hD : ∀ v, G.degree (P ∪ J) v ≤ 2)
    (hloop : ∀ e ∈ P ∪ J, (G.ends e).1 ≠ (G.ends e).2) (v : V G) :
    pieceTableRow.runs (frameFields [List.replicate v.val true,
      wordBatch (List.ofFn fun w : V G => setWord (G.component (P ∪ J) w)),graphWord G] (setWord (P ∪ J)))
      (batchEntryWord (pieceRowWord G P J v)) := by
  let T := P ∪ J
  let masks := wordBatch (List.ofFn fun w : V G => setWord (G.component T w))
  let fields := [List.replicate v.val true,masks,graphWord G]
  let x := frameFields fields (setWord T)
  let C := G.component T v
  have hv := Machine.runs_frameField fields (setWord T) 0 (by simp [fields])
  have hm := Machine.runs_frameField fields (setWord T) 1 (by simp [fields])
  have hg := Machine.runs_frameField fields (setWord T) 2 (by simp [fields])
  have ht := Machine.runs_dropFrameFields fields (setWord T) 3 (by simp [fields])
  change (Machine.frameField 0).runs x (List.replicate v.val true) at hv
  change (Machine.frameField 1).runs x masks at hm
  change (Machine.frameField 2).runs x (graphWord G) at hg
  change (Machine.dropFrameFields 3).runs x (setWord T) at ht
  have hr := Machine.runs_batchAt (List.ofFn fun w : V G => setWord (G.component T w)) v.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hr
  have hc := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hv hm) hr
  have he := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hg
    (Machine.runs_pairOutput _ _ x _ _ ht hc)) (Machine.runs_induceEdgeMask G T C)
  have hn := Machine.runs_countFlags (setWord C)
  have hm' := Machine.runs_countFlags (setWord (G.internal T C))
  rw [setWord_countP] at hn hm'
  have hN := Machine.runs_compose _ _ _ _ _ hc hn
  have hM := Machine.runs_compose _ _ _ _ _ he hm'
  have hC : C ∈ G.components (P ∪ J) := (G.mem_components_iff _ _).mpr ⟨v,rfl⟩
  have hE := Machine.runs_equalNat (G.internal T C).card C.card
  have hbe : decide ((G.internal T C).card = C.card) = decide (C ∈ G.closedPieces P J) :=
    decide_eq_decide.mpr (closed_iff_size hD hloop hC)
  rw [hbe] at hE
  have hQ := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hM hN) hE
  have h := Machine.runs_pairOutput _ _ x _ _ hc hQ
  have ho : Machine.frameEntry.runs (pieceRowWord G P J v) (batchEntryWord (pieceRowWord G P J v)) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (pieceRowWord G P J v)
  exact Machine.runs_compose _ _ _ _ _ h ho

noncomputable def Machine.pieceTable : Machine :=
  let g := Machine.keepFrameContext
  let T := Machine.takeFramePayload
  let masks := (g.concatOutput T).compose Machine.markedComponentMasks
  let count := g.compose Machine.takeUnaryPrefix
  (count.pairOutput (masks.pairOutput Machine.identityWord)).compose (Machine.indexedBatch pieceTableRow)

theorem Machine.runs_pieceTable (G : Graph) (P J : Edges G) (hD : ∀ v, G.degree (P ∪ J) v ≤ 2)
    (hloop : ∀ e ∈ P ∪ J, (G.ends e).1 ≠ (G.ends e).2) :
    Machine.pieceTable.runs (frameWord (graphWord G) (setWord (P ∪ J))) (pieceRowsWord G P J) := by
  let T := P ∪ J
  let w := frameWord (graphWord G) (setWord T)
  have hg := Machine.runs_keepFrameContext (graphWord G) (setWord T)
  have ht := Machine.runs_takeFramePayload (graphWord G) (setWord T)
  have hn : Machine.takeUnaryPrefix.runs (graphWord G) (List.replicate G.n true) := by
    simpa only [graphWord,List.append_assoc,List.cons_append,List.nil_append] using Machine.runs_takeUnaryPrefix G.n _
  have hN := Machine.runs_compose _ _ _ _ _ hg hn
  have hc := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hg ht) (Machine.runs_markedComponentMasks G T)
  have hb := Machine.runs_indexedBatch pieceTableRow G.n _ _ (runs_pieceTableRow G P J hD hloop)
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hN
    (Machine.runs_pairOutput _ _ w _ _ hc (Machine.runs_identityWord w))) hb
  simpa only [Machine.pieceTable,pieceRowsWord,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def] using h

end WeightedECSS
