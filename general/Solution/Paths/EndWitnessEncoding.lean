module

public import Solution.Paths.EndWitnesses
public import Solution.Machines.QueryFields
import Solution.Paths.PieceTables
import Solution.Paths.InducedMask
import Solution.Paths.WorkingPieces
import Solution.Paths.OpenChain
import Solution.Exchanges.ScanCuts
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEncoding
import Solution.Graph.DegreeEncoding
import Solution.Graph.MarkedFreeEncoding
import Solution.Graph.PathEncoding
import Solution.Machines.FamilyEncoding
import Solution.Machines.Conditional
import Solution.Machines.FlagCounts
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.IndexedMinimum
import Solution.Machines.MaskOperations
import Solution.Machines.MaskRanks
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Compute the extreme witnesses using the original edge indices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

private structure EndsInput where
  G : Graph
  F : Edges G
  R : Edges G
  J : Edges G
  X : Edges G
  U : Finset (Shore G)
  valid : G.provisional F X R J U

@[expose] def endWitnessInput (G : Graph) (F R J X : Edges G) : Word :=
  frameWord (graphWord G) (frameWord (setWord F) (frameWord (setWord R) (frameWord (setWord J) (setWord X))))

private def EndsInput.word (a : EndsInput) : Word := endWitnessInput a.G a.F a.R a.J a.X
private abbrev EndsInput.P (a : EndsInput) := a.F \ a.R
private abbrev EndsInput.T (a : EndsInput) := a.P ∪ a.J

private def EndsInput.table (a : EndsInput) : Word := wordBatch (List.ofFn fun v : V a.G => setWord (a.G.component a.F v))

private def EndsInput.prepared (a : EndsInput) : Word :=
  frameWord a.word (frameWord (setWord a.T) (frameWord (pieceRowsWord a.G a.P a.J) a.table))

private def prepareEnds : WordQuery EndsInput.word EndsInput.prepared :=
  let raw := WordQuery.id EndsInput.word
  let p : WordQuery EndsInput.word (fun a => setWord a.P) :=
    (raw.right.left.pair raw.right.right.left).mapOutput (Machine.zipMasks (fun a b => a && !b)) fun a => by
      have h := Machine.runs_zipMasks (fun a b => a && !b) (setWord a.F) (setWord a.R) (by simp [setWord])
      rwa [zipMasks_setWord (fun a b => a && !b) a.F a.R a.P (by simp [Bool.decide_and,decide_not])] at h
  let T : WordQuery EndsInput.word (fun a => setWord a.T) :=
    (p.pair raw.right.right.right.left).mapOutput (Machine.zipMasks (· || ·)) fun a => by
      have h := Machine.runs_zipMasks (· || ·) (setWord a.P) (setWord a.J) (by simp [setWord])
      rwa [zipMasks_setWord (· || ·) a.P a.J a.T (by simp [Bool.decide_or])] at h
  let pieces := (raw.left.pair T).mapOutput Machine.pieceTable fun a =>
    Machine.runs_pieceTable a.G a.P a.J a.valid.2.2.2.2.2.2.2 (fun _ hf => a.G.provisional_loopless a.valid hf)
  let old := (raw.left.append raw.right.left).mapOutput Machine.markedComponentMasks fun a =>
    Machine.runs_markedComponentMasks a.G a.F
  raw.pair (T.pair (pieces.pair old))

private abbrev EndVertex := (a : EndsInput) × V a.G
private def endVertexWord (v : EndVertex) : Word := frameWord (List.replicate v.2.val true) v.1.prepared

private def endVertexPiece : WordQuery endVertexWord (fun v => pieceRowWord v.1.G v.1.P v.1.J v.2) :=
  let raw := WordQuery.id endVertexWord
  raw.left.batchLookup (n := fun v : EndVertex => v.1.G.n) (i := fun v => v.2)
    (record := fun v => pieceRowWord v.1.G v.1.P v.1.J) raw.right.right.right.left

private def endVertexChild : WordQuery endVertexWord (fun v => setWord (v.1.G.component v.1.F v.2)) :=
  let raw := WordQuery.id endVertexWord
  raw.left.batchLookup (n := fun v : EndVertex => v.1.G.n) (i := fun v => v.2)
    (record := fun v q => setWord (v.1.G.component v.1.F q)) raw.right.right.right.right

private def attachmentsMask : WordQuery endVertexWord (fun v => setWord (v.1.G.endAttachments v.1.F v.1.R v.1.J v.1.X v.2)) :=
  let raw := WordQuery.id endVertexWord
  let G := raw.right.left.left
  let X := raw.right.left.right.right.right.right
  let inside : WordQuery endVertexWord (fun v => setWord (v.1.G.internal v.1.X (v.1.G.component v.1.T v.2))) :=
    (G.pair (X.pair endVertexPiece.left)).mapOutput Machine.induceEdgeMask fun v =>
      Machine.runs_induceEdgeMask v.1.G v.1.X (v.1.G.component v.1.T v.2)
  let crosses : WordQuery endVertexWord (fun v => setWord (v.1.G.cut v.1.X (v.1.G.component v.1.F v.2))) :=
    (G.pair (endVertexChild.pair X)).mapOutput Machine.scanCutMask fun v => by
      change Machine.scanCutMask.runs (scanCutWord v.1.G (v.1.G.component v.1.F v.2) v.1.X) _
      exact Machine.runs_scanCutMask _ _ _
  (inside.pair crosses).mapOutput (Machine.zipMasks (· && ·)) fun v => by
    let A := v.1.G.internal v.1.X (v.1.G.component v.1.T v.2)
    let B := v.1.G.cut v.1.X (v.1.G.component v.1.F v.2)
    have h := Machine.runs_zipMasks (· && ·) (setWord A) (setWord B) (by simp [setWord])
    rw [zipMasks_setWord (· && ·) A B (A ∩ B) (fun e => by rw [← Bool.decide_and]; exact decide_eq_decide.mpr mem_inter.symm)] at h
    exact h

private def eligibleEndpoint (v : EndVertex) : Prop :=
  v.2 ∈ v.1.G.chainEnds v.1.P v.1.J ∧ (v.1.G.endAttachments v.1.F v.1.R v.1.J v.1.X v.2).Nonempty

private def endVertexActive : WordQuery endVertexWord (fun v => [decide (eligibleEndpoint v)]) :=
  let raw := WordQuery.id endVertexWord
  let deg := (raw.left.pair (raw.right.left.left.pair raw.right.right.left)).mapOutput Machine.degreeOnMask
    (fun v => Machine.runs_degreeOnMask v.1.G v.1.T v.2)
  let one := deg.eqNat (WordQuery.const endVertexWord (natWord 1))
  let openPiece := endVertexPiece.right.notBit
  let count := attachmentsMask.mapOutput Machine.countFlags fun v => by
    simpa only [setWord_countP] using Machine.runs_countFlags (setWord (v.1.G.endAttachments v.1.F v.1.R v.1.J v.1.X v.2))
  let some := (WordQuery.const endVertexWord (natWord 0)).compareNat count
  (one.andBit (openPiece.andBit some)).castOutput fun v => by
    congr 1
    rw [← decide_not,← Bool.decide_and,← Bool.decide_and]
    apply decide_eq_decide.mpr
    let C := v.1.G.component v.1.T v.2
    have hC : C ∈ v.1.G.components v.1.T := (v.1.G.mem_components_iff _ _).mpr ⟨v.2,rfl⟩
    change (v.1.G.degree v.1.T v.2 = 1 ∧ ¬ C ∈ v.1.G.closedPieces v.1.P v.1.J ∧
      0 < (v.1.G.endAttachments v.1.F v.1.R v.1.J v.1.X v.2).card) ↔ _
    simp only [eligibleEndpoint,chainEnds,mem_filter,mem_univ,true_and,card_pos]
    constructor
    · rintro ⟨hd,hO,e,he⟩
      have hOpen : C ∈ v.1.G.openPieces v.1.P v.1.J := by
        by_contra hn
        exact hO (mem_sdiff.mpr ⟨hC,hn⟩)
      exact ⟨⟨hd,v.1.G.open_piece_used_of_label v.1.valid hOpen (mem_inter.mp he).1⟩,e,he⟩
    · rintro ⟨⟨hd,hI⟩,he⟩
      exact ⟨hd,fun hClosed => (mem_sdiff.mp hClosed).2 (mem_filter.mp hI).1,he⟩

private def endSelectionWord (v : EndVertex) : Word :=
  frameWord (setWord (v.1.G.endAttachments v.1.F v.1.R v.1.J v.1.X v.2)) (endVertexWord v)

private abbrev EndEdge := (v : EndVertex) × E v.1.G
private def endEdgeWord (e : EndEdge) : Word := frameWord (List.replicate e.2.val true) (endSelectionWord e.1)

private def endAttachmentTicks : WordQuery endEdgeWord (fun e => List.replicate (e.1.1.G.chainAttachment e.1.1.F e.1.2 e.2).val true) :=
  let raw := WordQuery.id endEdgeWord
  let ends := (raw.left.pair raw.right.right.right.left.left).mapOutput Machine.edgeEndpointsAt
    (fun e => Machine.runs_edgeEndpointsAt e.1.1.G e.2)
  let old := raw.right.right.pipe (endVertexChild.reindex Sigma.fst)
  (ends.left.maskBit old).choose ends.left ends.right |>.castOutput fun e => by
    by_cases h : (e.1.1.G.ends e.2).1 ∈ e.1.1.G.component e.1.1.F e.1.2 <;> simp [h,chainAttachment]

private def typedNatRat {A : Type} {word : A → Word} {n : A → ℕ} (q : WordQuery word (fun a => natWord (n a))) :
    WordQuery word (fun a => ratWord (n a : ℚ)) :=
  ((WordQuery.const word [false]).append (q.append (WordQuery.const word (natWord 1)))).castOutput fun a => by
    simp [ratWord]

private def attachmentValue : WordQuery endEdgeWord (fun e => ratWord (e.1.1.G.attachmentRank e.1.1.F e.1.2 e.2 : ℚ)) :=
  let raw := WordQuery.id endEdgeWord
  let G := raw.right.right.right.left.left
  let F := raw.right.right.right.left.right.left
  let mask : WordQuery endEdgeWord (fun e => setWord (e.1.1.G.path e.1.1.F e.1.2 (e.1.1.G.chainAttachment e.1.1.F e.1.2 e.2))) :=
    (raw.right.right.left.pair (endAttachmentTicks.pair (G.pair F))).mapOutput Machine.pathMaskAt fun e =>
      Machine.runs_pathMaskAt _ _ _ _
  typedNatRat (mask.mapOutput Machine.countFlags fun e => by
    simpa only [setWord_countP,attachmentRank] using Machine.runs_countFlags
      (setWord (e.1.1.G.path e.1.1.F e.1.2 (e.1.1.G.chainAttachment e.1.1.F e.1.2 e.2))))

private def attachmentScore (v : EndVertex) (e : E v.1.G) : ℚ :=
  if e ∈ v.1.G.endAttachments v.1.F v.1.R v.1.J v.1.X v.2 then v.1.G.attachmentRank v.1.F v.2 e else v.1.G.m + 1

private def scoredAttachment : WordQuery endEdgeWord (fun e => ratWord (attachmentScore e.1 e.2)) :=
  let raw := WordQuery.id endEdgeWord
  let width := raw.right.right.right.left.left.mapOutput Machine.binaryEdgeCount (fun e => Machine.runs_binaryEdgeCount e.1.1.G)
  let big := (typedNatRat width).addRat (WordQuery.const endEdgeWord (ratWord 1))
  (raw.left.maskBit raw.right.left).choose attachmentValue big |>.castOutput fun e => by
    by_cases h : e.2 ∈ e.1.1.G.endAttachments e.1.1.F e.1.1.R e.1.1.J e.1.1.X e.1.2 <;> simp [h,attachmentScore]

private def emptyAttachmentMask : WordQuery endSelectionWord (fun v => setWord (∅ : Edges v.1.G)) :=
  let raw := WordQuery.id endSelectionWord
  raw.left.mapOutput (Machine.mapWord (fun _ => [false]) []) fun a => by
    simpa only [setWord,List.ofFn_const,List.length_ofFn,List.append_nil,← List.map_eq_flatMap,List.map_const',notMem_empty,decide_false] using
      Machine.runs_mapWord (fun _ => [false]) [] (setWord (a.1.G.endAttachments a.1.F a.1.R a.1.J a.1.X a.2))

private def singleAttachment : WordQuery endEdgeWord (fun e => setWord ({e.2} : Edges e.1.1.G)) :=
  let raw := WordQuery.id endEdgeWord
  (raw.left.pair (raw.right.pipe (emptyAttachmentMask.reindex Sigma.fst))).mapOutput Machine.insertMaskBit
    (fun e => Machine.runs_insertMaskBit ∅ e.2)

private def prepareEndSelection : WordQuery endVertexWord endSelectionWord :=
  attachmentsMask.pair (WordQuery.id endVertexWord)

private def selectAtEnd : Machine :=
  let raw := WordQuery.id endSelectionWord
  let n := raw.right.right.left.left.mapOutput Machine.edgeCount (fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.1.G [])
  let min := (n.pair raw).machine.compose (Machine.indexedMinimum scoredAttachment.machine singleAttachment.machine)
  endVertexActive.machine.chooseQuery (prepareEndSelection.machine.compose min)
    ((prepareEndSelection.pipe emptyAttachmentMask).machine)

private theorem runs_selectAtEnd (v : EndVertex) : ∃ W : Edges v.1.G,
    selectAtEnd.runs (endVertexWord v) (setWord W) ∧
    (if eligibleEndpoint v then W ⊆ v.1.G.endAttachments v.1.F v.1.R v.1.J v.1.X v.2 ∧ W.card ≤ 1 ∧
      ∀ e ∈ v.1.G.endAttachments v.1.F v.1.R v.1.J v.1.X v.2, ∃ f ∈ W, v.1.G.attachmentRank v.1.F v.2 f ≤ v.1.G.attachmentRank v.1.F v.2 e
    else W = ∅) := by
  let raw := WordQuery.id endSelectionWord
  let count := raw.right.right.left.left.mapOutput Machine.edgeCount (fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.1.G [])
  by_cases he : eligibleEndpoint v
  · obtain ⟨e,heA⟩ := he.2
    obtain ⟨i,hi,hRun⟩ := Machine.runs_indexedMinimum scoredAttachment.machine singleAttachment.machine e.isLt.pos
      (endSelectionWord v) (attachmentScore v) (fun f => setWord ({f} : Edges v.1.G))
      (fun f => scoredAttachment.runs ⟨v,f⟩) (fun f => singleAttachment.runs ⟨v,f⟩)
    have hI : i ∈ v.1.G.endAttachments v.1.F v.1.R v.1.J v.1.X v.2 := by
      by_contra hNo
      have hC := hi e
      rw [attachmentScore,ite_eq_right hNo,attachmentScore,ite_eq_left heA] at hC
      have hB : v.1.G.attachmentRank v.1.F v.2 e ≤ v.1.G.m := (card_le_card (subset_univ _)).trans_eq (by simp)
      exact (not_le_of_gt (show (v.1.G.attachmentRank v.1.F v.2 e : ℚ) < v.1.G.m + 1 by exact_mod_cast Nat.lt_succ_of_le hB)) hC
    have hSel := Machine.runs_compose _ _ _ _ _ ((count.pair raw).runs v) hRun
    refine ⟨{i},Machine.runs_chooseQuery _ _ _ (endVertexActive.runs v) (fun _ =>
      Machine.runs_compose _ _ _ _ _ (prepareEndSelection.runs v) hSel) (fun hf => (of_decide_eq_false hf he).elim),?_⟩
    rw [ite_eq_left he]
    refine ⟨singleton_subset_iff.mpr hI,by simp,fun e he => ⟨i,mem_singleton_self _,?_⟩⟩
    have h := hi e
    rw [attachmentScore,ite_eq_left hI,attachmentScore,ite_eq_left he] at h
    exact_mod_cast h
  · refine ⟨∅,Machine.runs_chooseQuery _ _ _ (endVertexActive.runs v) (fun ht => (he (of_decide_eq_true ht)).elim)
      (fun _ => (prepareEndSelection.pipe emptyAttachmentMask).runs v),by simp [he]⟩

private def witnessBatch : Machine := Machine.indexedBatch (selectAtEnd.compose Machine.frameEntry)

private def gatherWitnesses : Machine :=
  let raw := WordQuery.id EndsInput.prepared
  let G := raw.left.left
  let n := G.mapOutput Machine.takeUnaryPrefix fun a => by
    simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix a.G.n _
  let m := G.mapOutput Machine.edgeCount (fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.G [])
  (m.machine.pairOutput ((n.pair raw).machine.compose witnessBatch)).compose Machine.unionMasks

def Machine.endWitnesses : Machine := prepareEnds.machine.compose gatherWitnesses

theorem Machine.runs_endWitnesses (G : Graph) (F R J X : Edges G) (U : Finset (Shore G)) (h : G.provisional F X R J U) :
    ∃ W, Machine.endWitnesses.runs (endWitnessInput G F R J X) (setWord W) ∧ G.EndWitnesses F R J X W := by
  let a : EndsInput := ⟨G,F,R,J,X,U,h⟩
  choose W₀ hW hS using fun v : V G => runs_selectAtEnd ⟨a,v⟩
  let W : V G → Edges G := W₀
  let L := G.chainEnds (F \ R) J
  have hBatch : witnessBatch.runs (frameWord (List.replicate G.n true) a.prepared)
      (wordBatch ((List.ofFn W).map setWord)) := by
    have hb := Machine.runs_indexedBatch (selectAtEnd.compose Machine.frameEntry) G.n a.prepared
      (fun v => batchEntryWord (setWord (W v))) fun v => Machine.runs_compose _ _ _ _ _ (hW v) (by
        simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (setWord (W v)))
    simpa only [witnessBatch,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def] using hb
  have hShape : (List.ofFn W).toFinset.biUnion id = L.biUnion W := by
    ext e
    simp only [mem_biUnion,List.mem_toFinset,List.mem_ofFn,id_eq]
    constructor
    · rintro ⟨_,⟨v,rfl⟩,he⟩
      refine ⟨v,?_,he⟩
      by_contra hn
      have hNo : ¬ eligibleEndpoint ⟨a,v⟩ := fun hv => hn hv.1
      have hh := hS v
      rw [ite_eq_right hNo] at hh
      exact notMem_empty e (hh ▸ he)
    · exact fun ⟨v,_,he⟩ => ⟨W v,⟨v,rfl⟩,he⟩
  have hproof : G.EndWitnesses F R J X (L.biUnion W) := G.endWitnesses_of_choices h W fun q hq => by
    by_cases hN : (G.endAttachments F R J X q).Nonempty
    · have hY : eligibleEndpoint ⟨a,q⟩ := ⟨hq,hN⟩
      have hh := hS q
      rwa [ite_eq_left hY] at hh
    · have hNo : ¬ eligibleEndpoint ⟨a,q⟩ := fun h => hN h.2
      have hh := hS q
      rw [ite_eq_right hNo] at hh
      change W q = ∅ at hh
      simp [hh,not_nonempty_iff_eq_empty.mp hN]
  let raw := WordQuery.id EndsInput.prepared
  let n := raw.left.left.mapOutput Machine.takeUnaryPrefix fun a => by
    simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix a.G.n _
  let m := raw.left.left.mapOutput Machine.edgeCount (fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.G [])
  have hv := Machine.runs_compose _ _ _ _ _ ((n.pair raw).runs a) hBatch
  have hm := Machine.runs_pairOutput _ _ _ _ _ (m.runs a) hv
  have hu := Machine.runs_unionMasks (List.ofFn W)
  rw [hShape] at hu
  exact ⟨_,Machine.runs_compose _ _ _ _ _ (prepareEnds.runs a) (Machine.runs_compose _ _ _ _ _ hm hu),hproof⟩

end WeightedECSS
