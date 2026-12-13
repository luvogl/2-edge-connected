module

public import Solution.Matching.MatchLimitMachine
public import Solution.Matching.CapCover
import Solution.Graph.Connectivity
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphRows
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms
import Solution.Flow.MixtureBounds
import Mathlib.Tactic

/-! Raise the edge coordinates in label order until each is capped or on a tight odd row. -/

public section
noncomputable section
open Finset
open WeightedECSS.Flow
set_option autoImplicit false

namespace WeightedECSS

private def capPad (G : Graph) (x : Guide G) : Word :=
  List.replicate (G.m * (4*(vectorWord x).length+7)) true

private def capJob (G : Graph) (x : Guide G) (e : E G) : Word :=
  frameFields [List.replicate e.val true,graphWord G,vectorWord x] (capPad G x)

private def capTick : Machine :=
  let p := Machine.keepFrameContext
  let job := Machine.takeFramePayload
  let e := job.compose (Machine.frameField 0)
  let graph := job.compose (Machine.frameField 1)
  let x := job.compose (Machine.frameField 2)
  let eFramed := e.compose Machine.frameEntry
  let slot := graph.pairOutput (x.pairOutput (p.pairOutput eFramed))
  let t := slot.compose Machine.exactMatchLimit
  (graph.pairOutput (e.pairOutput (t.pairOutput p))).compose Machine.matchAdd

private theorem runs_capTick (a : MatchSlot) (hn : 0 < a.G.n)
    (hEnds : ∀ e, (a.G.ends e).1 ≠ (a.G.ends e).2) (hp : a.G.matchCapped a.x a.p)
    (hx : a.x a.e ≤ 1) (hGrid : ∀ e, integralAtScale (capacityScale a.x) (a.p e)) :
    capTick.runs (frameWord (vectorWord a.p) (capJob a.G a.x a.e))
      (vectorWord (a.G.matchAdd a.p a.e (a.G.matchLimit a.x a.p a.e))) := by
  let fields := [List.replicate a.e.val true,graphWord a.G,vectorWord a.x]
  let pad := capPad a.G a.x
  let job := capJob a.G a.x a.e
  let p := vectorWord a.p
  let input := frameWord p job
  have hp' := Machine.runs_keepFrameContext p job
  have hJob := Machine.runs_takeFramePayload p job
  have hE := Machine.runs_compose _ _ _ _ _ hJob (Machine.runs_frameField fields pad 0 (by simp [fields]))
  have hG := Machine.runs_compose _ _ _ _ _ hJob (Machine.runs_frameField fields pad 1 (by simp [fields]))
  have hX := Machine.runs_compose _ _ _ _ _ hJob (Machine.runs_frameField fields pad 2 (by simp [fields]))
  change (Machine.takeFramePayload.compose (Machine.frameField 0)).runs input (List.replicate a.e.val true) at hE
  change (Machine.takeFramePayload.compose (Machine.frameField 1)).runs input (graphWord a.G) at hG
  change (Machine.takeFramePayload.compose (Machine.frameField 2)).runs input (vectorWord a.x) at hX
  have hEF := Machine.runs_compose _ _ _ _ _ hE (Machine.runs_frameEntry (List.replicate a.e.val true))
  have hSlot := Machine.runs_pairOutput _ _ input _ _ hG (Machine.runs_pairOutput _ _ input _ _ hX
    (Machine.runs_pairOutput _ _ input _ _ hp' hEF))
  have hT := Machine.runs_compose _ _ _ _ _ hSlot (Machine.runs_exactMatchLimit a hn hEnds hp hx hGrid)
  have hReq := Machine.runs_pairOutput _ _ input _ _ hG (Machine.runs_pairOutput _ _ input _ _ hE
    (Machine.runs_pairOutput _ _ input _ _ hT hp'))
  exact Machine.runs_compose _ _ _ _ _ hReq (Machine.runs_matchAdd ⟨a.G,a.p,a.e,a.G.matchLimit a.x a.p a.e⟩)

private theorem capState_length (G : Graph) (x p : Guide G) (hx : ∀ e, x e ≤ 1)
    (hp : G.matchCapped x p) (hGrid : ∀ e, integralAtScale (capacityScale x) (p e)) :
    (vectorWord p).length ≤ (capPad G x).length := by
  let Q := capacityScale x
  have hQ : 0 < Q := prod_pos fun i _ => (x i).pos
  have hBound : Q ≤ 2^((vectorWord x).length) := capacityScale_le_vectorWord x
  have hEach (e : E G) : (ratWord (p e)).length ≤ 4*(vectorWord x).length+7 :=
    rational_word_bound_on_scale _ _ hQ hBound (p e) ((Rat.cast_nonneg (K := ℝ)).mp (hp.1.1 e))
      ((hp.2 e).trans (hx e)) (hGrid e)
  rw [vectorWord,List.length_flatMap,List.map_ofFn,List.sum_ofFn,capPad,List.length_replicate]
  calc
    _ ≤ ∑ _e : E G, (4*(vectorWord x).length+7) := sum_le_sum fun e _ => hEach e
    _ = _ := by simp

set_option maxHeartbeats 650000 in
private theorem capTrace (G : Graph) (x p : Guide G) (labels : List (E G))
    (hn : 0 < G.n) (hEnds : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hp : G.matchCapped x p)
    (hx : ∀ e, x e ≤ 1) (hDegree : ∀ v, G.mass (realPoint x) (G.cut univ {v}) ≤ 1)
    (hGrid : ∀ e, integralAtScale (capacityScale x) (p e)) :
    ∃ q : Guide G, InputBoundedWordFold capTick (vectorWord p) (labels.map (capJob G x)) (vectorWord q) ∧
      G.matchCapped x q ∧ (∀ e, p e ≤ q e) ∧ ∀ e ∈ labels, G.matchLabelDone x q e := by
  induction labels generalizing p with
  | nil => exact ⟨p,.nil _,hp,fun _ => le_rfl,by simp⟩
  | cons e es ih =>
    let t := G.matchLimit x p e
    let a := G.matchAdd p e t
    have hNonneg : 0 ≤ t := G.matchLimit_nonneg hp e
    have ha : G.matchCapped x a := (G.matchLimit_iff hp e hNonneg).mpr le_rfl
    have hAgrid := G.matchAdd_grid p e t (capacityScale x) hGrid
      (G.matchLimit_grid (capacityScale x) x p (capacity_integral_at_scale x) hGrid e)
    obtain ⟨q,hTrace,hq,hMono,hDone⟩ := ih a ha hAgrid
    have hStep := runs_capTick ⟨G,x,p,e⟩ hn hEnds hp (hx e) hGrid
    have hz : (capPad G x).length ≤ (capJob G x e).length := by
      unfold capJob frameFields
      simp only [List.foldr_cons,List.foldr_nil,frameWord_length]
      omega
    have hWidth : (vectorWord a).length ≤ (vectorWord p).length + (capJob G x e).length :=
      (capState_length G x a hx ha hAgrid).trans (hz.trans (Nat.le_add_left _ _))
    exact ⟨q,.cons hStep hWidth hTrace,hq,fun f => (G.matchAdd_mono p e hNonneg f).trans (hMono f),fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact G.matchLabelDone_mono hq hMono (G.matchLimit_marksLabel hp hDegree f)
      · exact hDone f hf⟩

private def prepareCap : Machine :=
  let graph := Machine.keepFrameContext
  let x := Machine.takeFramePayload
  let m := graph.compose Machine.edgeCount
  let length := x.compose (Machine.unaryLengthAffine 4 7)
  let pad := (m.pairOutput length).compose Machine.repeatWord
  let dataWord := graph.pairOutput (x.pairOutput pad)
  let jobs := (m.pairOutput dataWord).compose (Machine.indexedBatch Machine.frameEntry)
  let p := m.compose (Machine.mapWord (fun _ => ratWord 0) [])
  p.pairOutput jobs

private theorem runs_prepareCap (G : Graph) (x : Guide G) :
    prepareCap.runs (frameWord (graphWord G) (vectorWord x))
      (frameWord (vectorWord (fun _ : E G => 0)) (wordBatch ((List.finRange G.m).map (capJob G x)))) := by
  let w := frameWord (graphWord G) (vectorWord x)
  let m := List.replicate G.m true
  let width := 4*(vectorWord x).length+7
  let dataWord := frameFields [graphWord G,vectorWord x] (capPad G x)
  have hg := Machine.runs_keepFrameContext (graphWord G) (vectorWord x)
  have hx := Machine.runs_takeFramePayload (graphWord G) (vectorWord x)
  have hDim := Machine.runs_edgeCount G []
  rw [List.append_nil] at hDim
  have hm := Machine.runs_compose _ _ _ _ _ hg hDim
  have hLen := Machine.runs_unaryLengthAffine 4 7 (vectorWord x)
  rw [Nat.mul_comm] at hLen
  have hL := Machine.runs_compose _ _ _ _ _ hx hLen
  have hPad := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hm hL)
    (Machine.runs_multiplyUnary G.m width)
  have hContext := Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hx hPad)
  have hBatch := Machine.runs_indexedBatch Machine.frameEntry G.m dataWord (fun e => batchEntryWord (capJob G x e))
    (fun e => by simpa only [dataWord,capJob,frameFields,List.foldr_cons,List.foldr_nil,batchEntryWord,frameWord,
      List.append_nil] using Machine.runs_frameEntry (capJob G x e))
  have hEq : (List.ofFn fun e => batchEntryWord (capJob G x e)).flatten =
      wordBatch ((List.finRange G.m).map (capJob G x)) := by
    simp only [wordBatch,List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,Function.comp_def,id_eq]
  rw [hEq] at hBatch
  have hJobs := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hm hContext) hBatch
  have hInit := Machine.runs_mapWord (fun _ => ratWord 0) [] m
  have hZero : (m.flatMap fun _ => ratWord 0) ++ [] = vectorWord (fun _ : E G => 0) := by
    simp only [m,vectorWord,List.ofFn_const,List.flatMap_replicate,List.append_nil]
  rw [hZero] at hInit
  exact Machine.runs_pairOutput _ _ w _ _ (Machine.runs_compose _ _ _ _ _ hm hInit) hJobs

def Machine.cappedMatching : Machine := prepareCap.compose (Machine.foldWords capTick)

theorem Machine.runs_cappedMatching (G : Graph) (x : Guide G) (hn : 0 < G.n)
    (hEnds : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hx : ∀ e, 0 ≤ x e)
    (hDegree : ∀ v, G.mass (realPoint x) (G.cut univ {v}) ≤ 1) :
    ∃ p : Guide G, G.matchCapped x p ∧ (∀ e, G.matchLabelDone x p e) ∧
      Machine.cappedMatching.runs (frameWord (graphWord G) (vectorWord x)) (vectorWord p) := by
  let p : Guide G := fun _ => 0
  have hp : G.matchCapped x p := by
    refine ⟨⟨by simp [realPoint,p],by simp [realPoint,p,Graph.mass],?_⟩,hx⟩
    intro S h
    have hn' : 1 ≤ S.card := by obtain ⟨k,hk⟩ := h; omega
    have hu : (1 : ℝ) ≤ S.card := by exact_mod_cast hn'
    simp [realPoint,p,Graph.mass,hu]
  have hBound (e : E G) : x e ≤ 1 := by
    have he : e ∈ G.cut univ {(G.ends e).1} := by simp [G.mem_cut_iff,(hEnds e).symm]
    have h := sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr he) (f := realPoint x)
      (fun f _ _ => (Rat.cast_nonneg (K := ℝ)).mpr (hx f))
    simp only [sum_singleton] at h
    have h' : (x e : ℝ) ≤ (1 : ℝ) := h.trans (hDegree (G.ends e).1)
    exact_mod_cast h'
  obtain ⟨q,hTrace,hq,_,hMark⟩ := capTrace G x p (List.finRange G.m) hn hEnds hp hBound hDegree
    (fun _ => integral_at_scale_zero _)
  exact ⟨q,hq,fun e => hMark e (List.mem_finRange e),Machine.runs_compose _ _ _ _ _
    (runs_prepareCap G x) (Machine.runs_foldWords_inputBounded _ _ _ _ hTrace)⟩

end WeightedECSS
