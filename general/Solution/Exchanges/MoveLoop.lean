module

public import Solution.Exchanges.MoveCandidateEncoding
public import Solution.Exchanges.MoveTrace
import Solution.Machines.Composition
import Solution.Machines.UnaryArithmetic
import Mathlib.Tactic

/-! Run the move decomposition with a polynomial allowance for the words in the fold. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

private def unaryAffine {A : Type} {input output : A → Word} (q : WordQuery input output) (p k : ℕ) :
    WordQuery input (fun s => List.replicate ((output s).length*p+k) true) :=
  q.mapOutput (Machine.unaryLengthAffine p k) fun s => Machine.runs_unaryLengthAffine p k (output s)

private def unaryProduct {A : Type} {input : A → Word} {m n : A → ℕ}
    (a : WordQuery input (fun s => List.replicate (m s) true)) (b : WordQuery input (fun s => List.replicate (n s) true)) :
    WordQuery input (fun s => List.replicate (m s*n s) true) :=
  (a.pair b).mapOutput Machine.repeatWord fun s => Machine.runs_multiplyUnary (m s) (n s)

private abbrev MoveIndex := PositiveMoveInput

private def initialPoint (s : MoveIndex) : Fin (s.val.G.m+s.val.G.m) → ℚ := s.val.G.moveCandidate s.val.D s.val.Y

private def initialState (s : MoveIndex) : Word := moveState s.val.G s.val.r (initialPoint s) 1 []

private def oneJob (s : MoveIndex) : Word := moveJob s.val.G s.val.r s.val.D (moveTracePad s.val.G s.val.r (initialPoint s))

private def arcCount (s : MoveIndex) : ℕ := s.val.G.m+s.val.G.m

private def prepareMoves : WordQuery (MoveInput.framed ∘ Subtype.val : MoveIndex → Word)
    (fun s => frameWord (initialState s) (wordBatch (List.replicate (arcCount s+1) (oneJob s)))) :=
  let caps := MoveInput.capacityQuery
  let m := MoveInput.widthQuery.reindex Subtype.val
  let n : WordQuery _ (fun s => List.replicate (arcCount s+1) true) :=
    (unaryAffine m 1 1).castOutput fun s => by simp [arcCount]
  let w : WordQuery _ (fun s => List.replicate (3*(arcCount s+3)) true) :=
    (unaryAffine m 3 9).castOutput fun s => by
      simp only [Function.comp_def,List.length_replicate]
      rw [show (s.val.G.m+s.val.G.m)*3+9 = 3*(arcCount s+3) by unfold arcCount; ring]
  let grid := unaryProduct w n
  let bits : WordQuery _ (fun s => List.replicate (moveTraceBound s.val.G s.val.r (initialPoint s)) true) :=
    ((unaryAffine caps 1 0).append grid).castOutput fun s => by
      simp only [List.replicate_append_replicate,Nat.mul_one,Nat.add_zero,arcCount,moveTraceBound,initialPoint]
  let width : WordQuery _ (fun s => List.replicate (4*moveTraceBound s.val.G s.val.r (initialPoint s)+20) true) :=
    (unaryAffine bits 4 20).castOutput fun _ => by simp only [List.length_replicate,Nat.mul_comm 4]
  let copies : WordQuery _ (fun s => List.replicate (2*arcCount s+10) true) :=
    (unaryAffine m 2 10).castOutput fun s => by simp [arcCount,Nat.mul_comm 2]
  let pad := unaryProduct copies width
  let graph := MoveInput.graphQuery.reindex Subtype.val
  let r := MoveInput.rootQuery.reindex Subtype.val
  let D := MoveInput.baseQuery.reindex Subtype.val
  let network := MoveInput.networkQuery.reindex Subtype.val
  let job : WordQuery _ oneJob := graph.pair (r.pair (D.pair (network.pair pad)))
  let jobs := (n.pair job.frame).mapOutput Machine.repeatWord fun s => by
    have h := Machine.runs_repeatWord (arcCount s+1) (batchEntryWord (oneJob s))
    simpa only [wordBatch,List.flatMap_replicate] using h
  let one := WordQuery.const (MoveInput.framed ∘ Subtype.val : MoveIndex → Word) (ratWord 1)
  let initial : WordQuery _ initialState := ((one.pair caps).pair (WordQuery.const _ [])).castOutput fun _ => rfl
  initial.pair jobs

def Machine.rawMoves : Machine :=
  prepareMoves.machine.compose ((Machine.foldWords Machine.moveTick).compose Machine.takeFramePayload)

theorem Machine.runs_rawMoves (s : PositiveMoveInput) (hD : s.val.G.packing s.val.r s.val.D)
    (hY : s.val.G.packing s.val.r s.val.Y) :
    ∃ xs : Mix (Arcs s.val.G), validMoveTrace s.val.G s.val.r s.val.D xs 1 (s.val.G.moveCandidate s.val.D s.val.Y) ∧
      Machine.rawMoves.runs s.val.framed (wordBatch (xs.map (moveItem s.val.G))) := by
  let a := s.val
  have hn : a.Y ≠ a.D := by
    intro he
    have hs := s.property
    change 0 < a.G.moveSize a.D a.Y at hs
    simp [he,Graph.moveSize] at hs
  obtain ⟨xs,h,hTrace⟩ := move_trace_start a.G a.r a.D hD (initialPoint s) (a.G.moveCandidate_feasible hD hY hn)
  have hRun := Machine.runs_foldWords_inputBounded _ _ _ _ hTrace
  have hTail := Machine.runs_takeFramePayload (frameWord (ratWord 0) ((a.G.packingNetwork a.r).capacityWord (fun _ => 0)))
    (wordBatch (xs.map (moveItem a.G)))
  exact ⟨xs,h,Machine.runs_compose _ _ _ _ _ (prepareMoves.runs s) (Machine.runs_compose _ _ _ _ _ hRun hTail)⟩

end WeightedECSS
