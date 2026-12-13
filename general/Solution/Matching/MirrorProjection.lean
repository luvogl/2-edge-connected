module

public import Solution.Matching.MirrorFeasibility
public import Solution.Matching.PeelWalk
import all Solution.Matching.PeelWalk
import all Solution.Matching.PeelTick
import all Solution.Matching.MirrorFeasibility
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingRelabel
import all Solution.Optimization.ExactLP.TerminalCover.PerfectMatching
import Solution.Machines.BatchLength
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.QueryFields
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Project a mirrored perfect matching onto the first copy of the input graph. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def Graph.mirrorFirst (G : Graph) (J : Finset (Fin (G.m+G.m+G.n))) : Edges G :=
  J.preimage (fun e => (e.castAdd G.m).castAdd G.n) (Fin.castAdd_injective _ _ |>.comp (Fin.castAdd_injective _ _)).injOn

private theorem mirrorFirst_mem (G : Graph) (J : Finset (Fin (G.m+G.m+G.n))) (e : E G) :
    e ∈ G.mirrorFirst J ↔ (e.castAdd G.m).castAdd G.n ∈ J := Finset.mem_preimage

private theorem mirrorFirst_degree (G : Graph) (J : Finset (Fin (G.m+G.m+G.n)))
    (hn : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hJ : ExactLP.LabelPerfectMatching (indexedMirrorEnds G) J) (v : V G) :
    G.degree (G.mirrorFirst J) v ≤ 1 := by
  let i : E G ↪ Fin (G.m+G.m+G.n) :=
    ⟨fun e => (e.castAdd G.m).castAdd G.n,(Fin.castAdd_injective _ _).comp (Fin.castAdd_injective _ _)⟩
  let U := ExactLP.matchingCut (indexedMirrorEnds G) {v.castAdd G.n}
  have hsub : (G.cut (G.mirrorFirst J) {v}).map i ⊆ J ∩ U := by
    intro f hf
    obtain ⟨e,he,rfl⟩ := mem_map.mp hf
    rw [G.mem_cut_iff] at he
    refine mem_inter.mpr ⟨(mirrorFirst_mem G J e).mp he.1,?_⟩
    change i e ∈ ExactLP.matchingCut (indexedMirrorEnds G) {v.castAdd G.n}
    rw [ExactLP.matchingCut_singleton_mem (indexedMirrorEnds G) (indexedMirrorEnds_ne G hn)]
    have hi : indexedMirrorEnds G (i e) =
        (((G.ends e).1).castAdd G.n,((G.ends e).2).castAdd G.n) := by
      simp only [i,Function.Embedding.coeFn_mk,indexedMirrorEnds,mirrorLabelIndex_castAdd,Graph.bidirectedArc_castAdd]
      rfl
    rw [hi]
    simp only [mem_singleton,Fin.castAdd_inj] at he ⊢
    tauto
  have hc := card_le_card hsub
  have hCard : (J ∩ U).card = 1 := by
    convert hJ (v.castAdd G.n) using 2
    ext f
    simp only [mem_inter,U]
  rw [card_map,hCard] at hc
  exact hc

private def projectedMix (G : Graph) (xs : List (Finset (Fin (G.m+G.m+G.n)) × ℚ)) : Mix (Edges G) :=
  xs.map (fun a => (G.mirrorFirst a.1,a.2))

private theorem firstMask_eq (G : Graph) (J : Finset (Fin (G.m+G.m+G.n))) :
    setWord J = setWord (G.mirrorFirst J) ++ (setWord J).drop G.m := by
  have h : (setWord J).take G.m = setWord (G.mirrorFirst J) := by
    apply List.ext_getElem
    · simp [setWord,Nat.min_eq_left (show G.m ≤ G.m+G.m+G.n by omega)]
    · intro i h1 h2
      simp only [List.getElem_take,setWord,List.getElem_ofFn]
      exact decide_eq_decide.mpr (mirrorFirst_mem G J ⟨i,by simpa only [setWord,List.length_ofFn] using h2⟩).symm
  rw [← h,List.take_append_drop]

private structure ProjectionSlots where
  G : Graph
  xs : List (Finset (Fin (G.m+G.m+G.n)) × ℚ)

private def ProjectionSlots.table (a : ProjectionSlots) : Word :=
  wordBatch (a.xs.map ExactLP.peelItemWord)

private def ProjectionSlots.word (a : ProjectionSlots) : Word := frameWord (graphWord a.G) a.table

private def ProjectionSlots.widths (a : ProjectionSlots) : Word :=
  frameWord (List.replicate a.G.m true) (List.replicate (a.G.m+a.G.m+a.G.n) true)

private def projectionWidths : WordQuery ProjectionSlots.word (fun a => a.widths) :=
  let raw := WordQuery.id ProjectionSlots.word
  let m := raw.left.mapOutput Machine.edgeCount (fun a => by
    simpa only [List.append_nil] using Machine.runs_edgeCount a.G [])
  let n : WordQuery ProjectionSlots.word (fun a => List.replicate a.G.n true) :=
    raw.left.mapOutput Machine.takeUnaryPrefix (fun a => by
      simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix a.G.n _)
  let width := ((m.append m).append n).castOutput (fun x => by simp only [List.replicate_append_replicate])
  m.pair width

private abbrev ProjectionIndex := (a : ProjectionSlots) × Fin a.xs.length

private def projectionIndexWord (a : ProjectionIndex) : Word :=
  frameWord (List.replicate a.2.val true) (frameWord a.1.widths a.1.table)

private def projectionEntry (a : ProjectionIndex) : Word :=
  setWord (a.1.G.mirrorFirst (a.1.xs[a.2.val]).1) ++ ratWord (a.1.xs[a.2.val]).2

private def projectionSlot : WordQuery projectionIndexWord projectionEntry :=
  let raw := WordQuery.id projectionIndexWord
  let word : WordQuery projectionIndexWord (fun a => ExactLP.peelItemWord (a.1.xs[a.2.val])) :=
    raw.left.batchLookup (n := fun a => a.1.xs.length) (i := fun a => a.2)
      (record := fun a i => ExactLP.peelItemWord (a.1.xs[i.val]))
      (raw.right.right.castOutput fun a => by
        unfold ProjectionSlots.table
        congr 1
        apply List.ext_getElem
        · simp
        · simp)
  let pick : WordQuery projectionIndexWord (fun a => setWord (a.1.G.mirrorFirst (a.1.xs[a.2.val]).1)) :=
    (raw.right.left.left.pair word).mapOutput Machine.takeCountedPrefix fun a => by
      let J := (a.1.xs[a.2.val]).1
      let h := firstMask_eq a.1.G J
      have hh := Machine.runs_takeCountedPrefix (setWord (a.1.G.mirrorFirst J))
        ((setWord J).drop a.1.G.m ++ ratWord (a.1.xs[a.2.val]).2)
      simp only [setWord,List.length_ofFn] at hh
      unfold ExactLP.peelItemWord
      rw [h,List.append_assoc]
      exact hh
  let amount : WordQuery projectionIndexWord (fun a => ratWord (a.1.xs[a.2.val]).2) :=
    (raw.right.left.right.pair word).mapOutput Machine.dropCountedPrefix fun a => by
      simpa only [ExactLP.peelItemWord,setWord,List.length_ofFn] using
        Machine.runs_dropCountedPrefix (setWord (a.1.xs[a.2.val]).1) (ratWord (a.1.xs[a.2.val]).2)
  pick.append amount

private def renderProjection : WordQuery ProjectionSlots.word (fun a => mixWord setWord (projectedMix a.G a.xs)) :=
  let raw := WordQuery.id ProjectionSlots.word
  let count : WordQuery ProjectionSlots.word (fun a => List.replicate a.xs.length true) :=
    raw.right.mapOutput Machine.batchUnaryLength fun a => by
      simpa only [List.length_map,ProjectionSlots.table] using Machine.runs_batchUnaryLength (a.xs.map ExactLP.peelItemWord)
  let dataWord := projectionWidths.pair raw.right
  let rendered := (count.pair dataWord).indexed (entry := fun a i => projectionEntry ⟨a,i⟩) projectionSlot
  (count.natValue.append rendered).castOutput fun a => by
    simp only [mixWord,listWord,projectedMix,List.length_map,List.flatMap_map,Function.comp_def,projectionEntry]
    congr 1
    rw [List.flatten_eq_flatMap,List.ofFn_eq_map,List.flatMap_map]
    have he : (List.finRange a.xs.length).map (fun i => a.xs[i.val]) = a.xs := by
      rw [← List.ofFn_eq_map]
      simp
    conv_rhs => rw [← he,List.flatMap_map]
    rfl

def Machine.renderMirrorProjection : Machine := renderProjection.machine

private theorem runs_renderMirrorProjection (G : Graph) (xs : List (Finset (Fin (G.m+G.m+G.n)) × ℚ)) :
    Machine.renderMirrorProjection.runs (frameWord (graphWord G) (wordBatch (xs.map ExactLP.peelItemWord)))
      (mixWord setWord (projectedMix G xs)) := renderProjection.runs ⟨G,xs⟩

def Machine.matchingMixture : Machine :=
  (Machine.keepFrameContext.pairOutput (Machine.mirrorPoint.compose ExactLP.perfectMatchingMixture)).compose
    Machine.renderMirrorProjection

set_option maxHeartbeats 1500000 in
theorem Machine.runs_matchingMixture (G : Graph) (p : Guide G) (hn : 0 < G.n)
    (hEnds : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hp : G.matchingPoint (realPoint p)) :
    ∃ w : Mix (Edges G), Machine.matchingMixture.runs (frameWord (graphWord G) (vectorWord p)) (mixWord setWord w) ∧
      distribution w ∧ (∀ a ∈ w, ∀ v, G.degree a.1 v ≤ 1) ∧
      (∀ e, mean w (fun H => G.incidence H e) = realPoint p e) := by
  have hn' : 2 ≤ G.n+G.n := by omega
  have he : Even (G.n+G.n) := ⟨G.n,rfl⟩
  have hFeas := (mirror_feasible_iff G p hEnds).mpr hp
  obtain ⟨xs,hTrace,hRun⟩ := ExactLP.runs_perfectMatchingMixture hn' he (indexedMirrorEnds G) (indexedMirrorEnds_ne G hEnds)
    (mirroredResidual G p) hFeas rfl
  have hw : ExactLP.matchingResidualInputWord (mirrorInstance G hn hEnds) (mirroredResidual G p) = mirroredPointPacket G p := by
    have hRat : ExactLP.ratWord = ratWord := funext ExactLP.ratWord_eq
    simp only [ExactLP.matchingResidualInputWord,ExactLP.pointWord,mirroredPointPacket,hRat,
      ← mirrorGraphWord_eq G hn hEnds,mirroredResidual,vectorWord]
    rfl
  change ExactLP.perfectMatchingMixture.runs (ExactLP.matchingResidualInputWord (mirrorInstance G hn hEnds) (mirroredResidual G p)) _ at hRun
  rw [hw] at hRun
  let w := projectedMix G xs
  have hDone := ExactLP.matching_peel_trace_atoms hTrace
  refine ⟨w,?_,⟨?_,?_⟩,?_,?_⟩
  · exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _
      (Machine.runs_keepFrameContext (graphWord G) (vectorWord p))
      (Machine.runs_compose _ _ _ _ _ (Machine.runs_mirrorPoint G p) hRun))
      (runs_renderMirrorProjection G xs)
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (hDone b hb).2.le
  · simp only [w,projectedMix,List.map_map,Function.comp_def]
    exact ExactLP.matching_peel_trace_mass hTrace
  · intro a ha v
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact mirrorFirst_degree G b.1 hEnds (hDone b hb).1 v
  · intro e
    let f := (e.castAdd G.m).castAdd G.n
    have hMarg := ExactLP.matching_peel_trace_marginal hTrace f
    have hR : mirroredResidual G p (some f) = p e := by
      simp only [mirroredResidual,Option.elim_some,indexedMirrorPoint,f,Fin.append_left]
    rw [hR] at hMarg
    have hPoint (b : Finset (Fin (G.m+G.m+G.n)) × ℚ) :
        (b.2 : ℝ) * G.incidence (G.mirrorFirst b.1) e = ((if f ∈ b.1 then b.2 else 0 : ℚ) : ℝ) := by
      by_cases h : f ∈ b.1 <;> simp [Graph.incidence,mirrorFirst_mem,h,f] at *
    simp only [mean,w,projectedMix,List.map_map,Function.comp_def,hPoint]
    have hm := congrArg (fun q : ℚ => (q : ℝ)) hMarg
    simp only [Rat.cast_list_sum,List.map_map,Function.comp_def] at hm
    change (List.map _ xs).sum = (p e : ℝ)
    convert hm using 1
    congr 1
    apply List.map_congr_left
    intro b _
    split <;> simp_all

end WeightedECSS
