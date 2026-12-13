module

public import Solution.Exchanges.MoveOffers
import Solution.Machines.Composition
import Solution.Machines.RecordProducts
import Mathlib.Tactic

/-! Select the first strict improvement across every support packing. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

@[expose] def Graph.moveStable (G : Graph) (h : ℚ) (x : Point G) (r : V G) (w : Mix (Arcs G)) (D : Arcs G) : Prop :=
  ∀ a ∈ w, ∃ l, G.moveList r D a.1 l ∧
    ∀ b ∈ l, G.potential h D ≤ G.potential h b.1 + G.tolerance h x

@[expose] def searchJob (a : PackingInput) (t : ℚ) (w : Mix (Arcs a.G)) : Word :=
  frameWord a.prefix (frameWord (ratWord t) (wordBatch (w.map (moveItem a.G))))

def Machine.searchStep (h : ℚ) : Machine :=
  let D := Machine.keepFrameContext
  let job := Machine.takeFramePayload
  let header := job.compose Machine.keepFrameContext
  let tail := job.compose Machine.takeFramePayload
  let tolerance := tail.compose Machine.keepFrameContext
  let original := header.concatOutput D
  let p := original.compose (Machine.packingPotential h)
  let limit := (p.pairOutput tolerance).compose Machine.subtractRat
  let shared := limit.pairOutput original
  let table := tail.compose Machine.takeFramePayload
  let offers := (shared.pairOutput table).compose (Machine.mapSharedRecords (Machine.supportOffers h))
  (offers.concatOutput (D.compose Machine.frameEntry)).compose Machine.keepFrameContext

private theorem runs_firstMask (G : Graph) (xs : List (Arcs G)) (D : Arcs G) :
    Machine.keepFrameContext.runs (wordBatch (xs.map G.arcsWord) ++ batchEntryWord (G.arcsWord D))
      (G.arcsWord (xs.headD D)) := by
  have he : wordBatch (xs.map G.arcsWord) ++ batchEntryWord (G.arcsWord D) =
      wordBatch ((xs ++ [D]).map G.arcsWord) := by
    simp only [wordBatch,List.map_append,List.map_cons,List.map_nil,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
  rw [he]
  cases xs with
  | nil =>
    simpa only [List.nil_append,List.map_cons,List.map_nil,List.headD_nil,wordBatch,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,batchEntryWord,frameWord] using Machine.runs_keepFrameContext (G.arcsWord D) []
  | cons Y xs =>
    have h := Machine.runs_keepFrameContext (G.arcsWord Y) (wordBatch ((xs ++ [D]).map G.arcsWord))
    simpa only [List.cons_append,List.map_cons,List.headD_cons,wordBatch,List.flatMap_cons,
      batchEntryWord,frameWord,List.append_assoc,List.cons_append] using h

private theorem offerFlatMap (G : Graph) {α : Type} (w : List α) (offers : α → List (Arcs G)) :
    w.flatMap (fun a => wordBatch ((offers a).map G.arcsWord)) =
      wordBatch ((w.flatMap offers).map G.arcsWord) := by
  simp only [wordBatch,List.flatMap_map,List.flatMap_assoc]

set_option maxHeartbeats 650000 in
theorem Machine.runs_searchStep (a : PackingInput) (h t : ℚ) (w : Mix (Arcs a.G))
    (hctx : a.G.context (realPoint a.g)) (hD : a.G.packing a.r a.D)
    (hw : a.G.dominated (realPoint a.g) a.r w) (ht : (t : ℝ) = a.G.tolerance h (realPoint a.g)) :
    ∃ Y : Arcs a.G, (Machine.searchStep h).runs (frameWord (a.G.arcsWord a.D) (searchJob a t w)) (a.G.arcsWord Y) ∧
      a.G.packing a.r Y ∧
      ((Y = a.D ∧ a.G.moveStable h (realPoint a.g) a.r w a.D) ∨
        a.G.potential h Y < a.G.potential h a.D - (t : ℝ)) := by
  classical
  let job := searchJob a t w
  let input := frameWord (a.G.arcsWord a.D) job
  let table := wordBatch (w.map (moveItem a.G))
  let tail := frameWord (ratWord t) table
  obtain ⟨p,hp,hP⟩ := Machine.runs_packingPotential h a hD hctx.2.1
  let q := p-t
  let context := offerContext a q
  let ok (b : Arcs a.G × ℚ) (xs : Mix (Arcs a.G)) :=
    a.G.moveList a.r a.D b.1 xs ∧ (Machine.supportOffers h).runs (frameWord (moveItem a.G b) context)
      (wordBatch ((improvingMoves a h q xs).map a.G.arcsWord))
  let lists (b : Arcs a.G × ℚ) : Mix (Arcs a.G) :=
    if e : ∃ xs, ok b xs then e.choose else []
  have hLists (b : Arcs a.G × ℚ) (hb : b ∈ w) : ok b (lists b) := by
    have e : ∃ xs, ok b xs := Machine.runs_supportOffers a h q b hctx.2.1 hD (hw.2.1 b hb)
    simpa only [lists,dite_eq_left e] using e.choose_spec
  let offers (b : Arcs a.G × ℚ) := improvingMoves a h q (lists b)
  let xs := w.flatMap offers
  have hRows : (Machine.mapSharedRecords (Machine.supportOffers h)).runs (frameWord context table)
      (wordBatch (xs.map a.G.arcsWord)) := by
    have hr := Machine.runs_mapSharedRecords (Machine.supportOffers h) context w (moveItem a.G)
      (fun b => wordBatch ((offers b).map a.G.arcsWord)) (fun b hb => (hLists b hb).2)
    rwa [offerFlatMap] at hr
  have hMask := Machine.runs_keepFrameContext (a.G.arcsWord a.D) job
  have hJob := Machine.runs_takeFramePayload (a.G.arcsWord a.D) job
  have hPrefix := Machine.runs_compose _ _ _ _ _ hJob (Machine.runs_keepFrameContext a.prefix tail)
  have hTail := Machine.runs_compose _ _ _ _ _ hJob (Machine.runs_takeFramePayload a.prefix tail)
  have hTolerance := Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_keepFrameContext (ratWord t) table)
  have hTable := Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_takeFramePayload (ratWord t) table)
  have hOriginal := Machine.runs_concatOutput _ _ input _ _ hPrefix hMask
  rw [show a.prefix ++ a.G.arcsWord a.D = a.word by simp only [PackingInput.prefix,PackingInput.word,PackingInput.tail,List.append_assoc]] at hOriginal
  have hValue := Machine.runs_compose _ _ _ _ _ hOriginal hP
  have hLimit := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hValue hTolerance)
    (Machine.runs_subtractRat p t)
  have hCtx := Machine.runs_pairOutput _ _ input _ _ hLimit hOriginal
  have hOffers := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hCtx hTable) hRows
  have hDefault : Machine.frameEntry.runs (a.G.arcsWord a.D) (batchEntryWord (a.G.arcsWord a.D)) := by
    simpa only [frameWord,batchEntryWord,List.append_nil] using Machine.runs_frameEntry (a.G.arcsWord a.D)
  have hFinish := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hOffers
    (Machine.runs_compose _ _ _ _ _ hMask hDefault)) (runs_firstMask a.G xs a.D)
  have he : (q : ℝ) = a.G.potential h a.D - (t : ℝ) := by simp only [q,Rat.cast_sub,hp]
  refine ⟨xs.headD a.D,hFinish,?_⟩
  cases hxs : xs with
  | nil =>
    refine ⟨hD,Or.inl ⟨rfl,?_⟩⟩
    intro b hb
    refine ⟨lists b,(hLists b hb).1,?_⟩
    intro m hm
    by_contra! hBad
    have hlt : a.G.potential h m.1 < (q : ℝ) := by rw [he,ht]; linarith
    have hmem : m.1 ∈ offers b := List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨hm,by simpa only [decide_eq_true_eq] using hlt⟩,rfl⟩
    have h := List.mem_flatMap.mpr ⟨b,hb,hmem⟩
    change m.1 ∈ xs at h
    rw [hxs] at h
    exact List.not_mem_nil h
  | cons Y rest =>
    have hY : Y ∈ xs := hxs ▸ List.mem_cons_self
    obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hY
    change Y ∈ ((lists b).filter fun z => decide (a.G.potential h z.1 < (q : ℝ))).map Prod.fst at hm
    obtain ⟨m,hmFiltered,hmEq⟩ := List.mem_map.mp hm
    obtain ⟨hmMem,hn⟩ := List.mem_filter.mp hmFiltered
    have hn' := of_decide_eq_true hn
    rw [he] at hn'
    change a.G.packing a.r Y ∧ _
    rw [← hmEq]
    exact ⟨((hLists b hb).1.1 m hmMem).1.2.1,Or.inr hn'⟩

end WeightedECSS
