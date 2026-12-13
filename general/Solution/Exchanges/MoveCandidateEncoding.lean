module

public import Solution.Exchanges.MoveInput
import Solution.Machines.FrameFields
import Solution.Machines.UnaryLookups
import Mathlib.Tactic

/-! Write the rational coordinates of the initial point of the move slice. -/

public section
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

abbrev PositiveMoveInput := {s : MoveInput // 0 < s.G.moveSize s.D s.Y}

private abbrev MoveCoordinate := (s : PositiveMoveInput) × Fin (s.val.G.m+s.val.G.m)

private def moveScale (s : PositiveMoveInput) : ℚ := 2*(s.val.G.moveSize s.val.D s.val.Y : ℚ)

private theorem moveScale_ne (s : PositiveMoveInput) : moveScale s ≠ 0 := by
  have h : (0 : ℚ) < s.val.G.moveSize s.val.D s.val.Y := by exact_mod_cast s.property
  unfold moveScale
  positivity

private def coordinateData (s : PositiveMoveInput) : Word :=
  frameWord (s.val.G.arcsWord s.val.D) (frameWord (s.val.G.arcsWord s.val.Y) (ratWord (moveScale s)))

private def coordinateWord (a : MoveCoordinate) : Word := frameWord (List.replicate a.2.val true) (coordinateData a.1)

private def coordinateIndex : WordQuery coordinateWord (fun a => List.replicate a.2.val true) :=
  (WordQuery.id coordinateWord).left

private def coordinateMasks : WordQuery coordinateWord (fun a => coordinateData a.1) :=
  (WordQuery.id coordinateWord).right


private def indicatorQuery {A : MoveCoordinate → Word} {S : (a : MoveCoordinate) → Arcs a.1.val.G}
    (q : WordQuery coordinateWord A) (hq : ∀ a, A a = a.1.val.G.arcsWord (S a)) :
    WordQuery coordinateWord (fun a => ratWord (a.1.val.G.moveBase (S a) a.2)) :=
  let bits : WordQuery coordinateWord (fun a => [decide (a.1.val.G.bidirectedArc a.2 ∈ S a)]) :=
    (coordinateIndex.pair (q.castOutput hq)).mapOutput Machine.bitAt fun a => by
      rw [arcsWord_ofFn]
      have h := Machine.runs_bitAt
        (List.ofFn fun e : Fin (a.1.val.G.m+a.1.val.G.m) => decide (a.1.val.G.bidirectedArc e ∈ S a))
        a.2.val (by simp)
      rw [List.getElem_ofFn] at h
      exact h
  (bits.choose (WordQuery.const coordinateWord (ratWord 1)) (WordQuery.const coordinateWord (ratWord 0))).castOutput
    fun a => by by_cases h : a.1.val.G.bidirectedArc a.2 ∈ S a <;> simp [h,Graph.moveBase]

private def coordinate : WordQuery coordinateWord (fun a => ratWord (a.1.val.G.moveCandidate a.1.val.D a.1.val.Y a.2)) :=
  let base := indicatorQuery (S := fun a => a.1.val.D) coordinateMasks.left (fun _ => rfl)
  let rest : WordQuery coordinateWord
      (fun a => frameWord (a.1.val.G.arcsWord a.1.val.Y) (ratWord (moveScale a.1))) := coordinateMasks.right
  let target := indicatorQuery (S := fun a => a.1.val.Y) rest.left (fun _ => rfl)
  let difference := target.subRat base
  let change := (difference.pair rest.right).mapOutput Machine.divideRat fun a =>
    Machine.runs_divideRat _ _ (moveScale_ne a.1)
  (base.addRat change).castOutput fun _ => rfl

set_option maxHeartbeats 650000 in
def MoveInput.capacityQuery : WordQuery (MoveInput.framed ∘ Subtype.val : PositiveMoveInput → Word)
    (fun s => (s.val.G.packingNetwork s.val.r).capacityWord (s.val.G.moveCandidate s.val.D s.val.Y)) :=
  let base := MoveInput.baseQuery.reindex Subtype.val
  let target := MoveInput.targetQuery.reindex Subtype.val
  let width := MoveInput.widthQuery.reindex Subtype.val
  let size := (MoveInput.sizeQuery.reindex Subtype.val).ratNaturals
  let scale := (WordQuery.const _ (ratWord 2)).mulRat size
  let data : WordQuery (MoveInput.framed ∘ Subtype.val : PositiveMoveInput → Word)
      (fun s => frameWord (List.replicate (s.val.G.m+s.val.G.m) true) (coordinateData s)) :=
    width.pair (base.pair (target.pair scale))
  (data.indexed (dataWord := coordinateData)
    (entry := fun s e => ratWord (s.val.G.moveCandidate s.val.D s.val.Y e)) coordinate).castOutput fun s => by
    change (List.ofFn fun e => ratWord (s.val.G.moveCandidate s.val.D s.val.Y e)).flatten =
      (List.ofFn (s.val.G.moveCandidate s.val.D s.val.Y)).flatMap ratWord
    rw [List.flatMap_def,List.map_ofFn]
    rfl

end WeightedECSS
