module

public import Solution.Exchanges.AdjacentMoves
public import Solution.Exchanges.PackingLists
public import Solution.Exchanges.PackingPrices
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.RecordProducts
import Solution.Machines.RationalComparison
import Solution.Machines.UnaryArithmetic
import Mathlib.Tactic

/-! Inspect the adjacent moves for one support packing, writing only strict improvements. -/

public section
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def PackingInput.prefix (a : PackingInput) : Word :=
  graphWord a.G ++ guideWord a.g ++ natWord a.r.val

def PackingInput.prefixQuery : WordQuery PackingInput.word PackingInput.prefix :=
  (PackingInput.graph.append PackingInput.guide).append PackingInput.root

@[expose] def offerContext (a : PackingInput) (q : ℚ) : Word := frameWord (ratWord q) a.word

@[expose] def improvingMoves (a : PackingInput) (h q : ℚ) (xs : Mix (Arcs a.G)) : List (Arcs a.G) :=
  (xs.filter fun b => decide (a.G.potential h b.1 < (q : ℝ))).map Prod.fst

private def offerMask : Machine := Machine.keepFrameContext.compose Machine.keepFrameContext

private def offerTest (h : ℚ) : Machine :=
  let context := Machine.takeFramePayload
  let goal := context.compose Machine.keepFrameContext
  let original := context.compose Machine.takeFramePayload
  let header := original.compose PackingInput.prefixQuery.machine
  let candidate := (header.concatOutput offerMask).compose (Machine.packingPotential h)
  (candidate.concatOutput goal).compose Machine.lessRat

private def acceptOffer (h : ℚ) : Machine :=
  (offerTest h).runWhen (offerMask.compose Machine.frameEntry)

private theorem runs_acceptOffer (a : PackingInput) (h q : ℚ) (b : Arcs a.G × ℚ) (hn : a.G.normal)
    (hb : a.G.packing a.r b.1) :
    (acceptOffer h).runs (frameWord (moveItem a.G b) (offerContext a q))
      (if a.G.potential h b.1 < (q : ℝ) then batchEntryWord (a.G.arcsWord b.1) else []) := by
  let w := offerContext a q
  let input := frameWord (moveItem a.G b) w
  let candidate : PackingInput := ⟨a.G,a.g,a.r,b.1⟩
  have hc := Machine.runs_takeFramePayload (moveItem a.G b) w
  have hLimit := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_keepFrameContext (ratWord q) a.word)
  have hOriginal := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_takeFramePayload (ratWord q) a.word)
  have hPrefix := Machine.runs_compose _ _ _ _ _ hOriginal (PackingInput.prefixQuery.runs a)
  have hMask := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (moveItem a.G b) w)
    (Machine.runs_keepFrameContext (a.G.arcsWord b.1) (ratWord b.2))
  have hCand := Machine.runs_concatOutput _ _ input _ _ hPrefix hMask
  rw [show a.prefix ++ a.G.arcsWord b.1 = candidate.word by simp only [PackingInput.prefix,PackingInput.word,
    PackingInput.tail,candidate,List.append_assoc]] at hCand
  obtain ⟨p,hp,hRun⟩ := Machine.runs_packingPotential h candidate hb hn
  have hPot := Machine.runs_compose _ _ _ _ _ hCand hRun
  have ht := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hPot hLimit)
    (Machine.runs_lessRat p q)
  have he : decide (p < q) = decide (a.G.potential h b.1 < (q : ℝ)) := by
    apply decide_eq_decide.mpr
    rw [← hp,Rat.cast_lt]
  rw [he] at ht
  have hEntry : Machine.frameEntry.runs (a.G.arcsWord b.1) (batchEntryWord (a.G.arcsWord b.1)) := by
    simpa only [frameWord,batchEntryWord,List.append_nil] using Machine.runs_frameEntry (a.G.arcsWord b.1)
  have hRow := Machine.runs_compose _ _ _ _ _ hMask hEntry
  have hout := Machine.runs_runWhen (offerTest h) _ ht (fun _ => hRow)
  simpa only [id_eq,decide_eq_true_eq,acceptOffer,offerMask,input,w] using hout

private theorem improving_moves_batch (a : PackingInput) (h q : ℚ) (xs : Mix (Arcs a.G)) :
    xs.flatMap (fun b => if a.G.potential h b.1 < (q : ℝ) then batchEntryWord (a.G.arcsWord b.1) else []) =
      wordBatch ((improvingMoves a h q xs).map a.G.arcsWord) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    by_cases hb : a.G.potential h b.1 < (q : ℝ) <;>
      simp only [List.flatMap_cons,improvingMoves,List.filter_cons,hb,ite_true,ite_false,decide_true,decide_false,
        Bool.false_eq_true,List.map_cons,wordBatch,List.nil_append] at ih ⊢ <;> rw [ih]

def Machine.supportOffers (h : ℚ) : Machine :=
  let support := Machine.keepFrameContext.compose Machine.keepFrameContext
  let shared := Machine.takeFramePayload
  let a := shared.compose Machine.takeFramePayload
  let graph := a.compose PackingInput.graph.machine
  let r := a.compose PackingInput.root.machine
  let D := a.compose PackingInput.arcs.machine
  let width := (a.compose PackingInput.width.machine).compose (Machine.unaryLengthAffine 2 0)
  let request := ((graph.concatOutput r).concatOutput D).concatOutput support
  let moves := request.compose Machine.adjacentMoves
  let rows := (width.pairOutput moves).compose Machine.framePackingList
  (shared.pairOutput rows).compose (Machine.mapSharedRecords (acceptOffer h))

theorem Machine.runs_supportOffers (a : PackingInput) (h q : ℚ) (b : Arcs a.G × ℚ) (hn : a.G.normal)
    (hD : a.G.packing a.r a.D) (hb : a.G.packing a.r b.1) :
    ∃ xs : Mix (Arcs a.G), a.G.moveList a.r a.D b.1 xs ∧
      (Machine.supportOffers h).runs (frameWord (moveItem a.G b) (offerContext a q))
        (wordBatch ((improvingMoves a h q xs).map a.G.arcsWord)) := by
  let w := offerContext a q
  let input := frameWord (moveItem a.G b) w
  let s : MoveInput := ⟨a.G,a.r,a.D,b.1⟩
  obtain ⟨xs,hRun,hValid⟩ := Machine.runs_adjacentMoves s hD hb
  have hShared := Machine.runs_takeFramePayload (moveItem a.G b) w
  have ha := Machine.runs_compose _ _ _ _ _ hShared (Machine.runs_takeFramePayload (ratWord q) a.word)
  have hg := Machine.runs_compose _ _ _ _ _ ha (PackingInput.graph.runs a)
  have hr := Machine.runs_compose _ _ _ _ _ ha (PackingInput.root.runs a)
  have hD' := Machine.runs_compose _ _ _ _ _ ha (PackingInput.arcs.runs a)
  have hWidth := Machine.runs_unaryLengthAffine 2 0 (List.replicate a.G.m true)
  simp only [List.length_replicate,Nat.mul_two,Nat.add_zero] at hWidth
  have hCount := Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ ha (PackingInput.width.runs a)) hWidth
  have hSupport := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (moveItem a.G b) w)
    (Machine.runs_keepFrameContext (a.G.arcsWord b.1) (ratWord b.2))
  have hRequest := Machine.runs_concatOutput _ _ input _ _
    (Machine.runs_concatOutput _ _ input _ _ (Machine.runs_concatOutput _ _ input _ _ hg hr) hD') hSupport
  have hMoves := Machine.runs_compose _ _ _ _ _ hRequest hRun
  have hRows := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hCount hMoves)
    (Machine.runs_framePackingList a.G xs)
  have hSelect := Machine.runs_mapSharedRecords (acceptOffer h) w xs (moveItem a.G)
    (fun z => if a.G.potential h z.1 < (q : ℝ) then batchEntryWord (a.G.arcsWord z.1) else [])
    (fun z hz => runs_acceptOffer a h q z hn (hValid.1 _ hz).1.2.1)
  rw [improving_moves_batch] at hSelect
  exact ⟨xs,hValid,Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hShared hRows) hSelect⟩

end WeightedECSS
