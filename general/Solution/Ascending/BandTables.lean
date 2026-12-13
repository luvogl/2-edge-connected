module

public import Solution.Ascending.Hierarchy
public import Solution.Graph.QueryOperations
import Solution.Ascending.GuideMasks
import Solution.Optimization.RationalArithmetic
import Solution.Machines.UnaryArithmetic
import Mathlib.Tactic

/-! From the rational grid, tabulate pending masks and the internal component at every vertex. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

@[expose] def Graph.Climb.partAt {G : Graph} (a : Climb G) (j : ℕ) (v : V G) : Shore G :=
  G.component (univ \ a.rest j) v

@[expose] def Graph.Climb.bandRow {G : Graph} (a : Climb G) (j : ℕ) : Word :=
  frameWord (setWord (a.rest j)) (wordBatch (List.ofFn fun v : V G => setWord (a.partAt j v)))

@[expose] def Graph.Climb.bandTable {G : Graph} (a : Climb G) (n : ℕ) : Word :=
  wordBatch (List.ofFn fun j : Fin n => a.bandRow j.val)

private structure BandData where
  G : Graph
  a : Climb G
  count : ℕ

private def BandData.context (x : BandData) : Word :=
  frameWord (graphWord x.G) (frameWord (guideWord x.a.d) (ratWord (x.a.p.top 0)))

private def BandData.word (x : BandData) : Word := frameWord (List.replicate x.count true) x.context

private abbrev BandIndex := (x : BandData) × Fin x.count

private def bandIndexWord (x : BandIndex) : Word := frameWord (List.replicate x.2.val true) x.1.context

private theorem top_eq (p : Grid) (j : ℕ) : p.top j = p.top 0*qGrid^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [p.top_succ,ih,pow_succ,mul_assoc]

private def readBandRow : WordQuery bandIndexWord (fun x => x.1.a.bandRow x.2.val) :=
  let raw := WordQuery.id bandIndexWord
  let graph := raw.right.left
  let pow : WordQuery bandIndexWord (fun x => ratWord (qGrid^x.2.val)) :=
    raw.left.mapOutput (Machine.unaryPowerRat qGrid) fun x => by
      simpa only [List.length_replicate] using Machine.runs_unaryPowerRat qGrid (List.replicate x.2.val true)
  let top : WordQuery bandIndexWord (fun x => ratWord (x.1.a.p.top x.2.val)) :=
    (raw.right.right.right.pair pow).mapOutput Machine.multiplyRat (fun x => by
      simpa only [← top_eq x.1.a.p x.2.val] using Machine.runs_multiplyRat (x.1.a.p.top 0) (qGrid^x.2.val))
  let threshold := (top.pair (WordQuery.const bandIndexWord (ratWord qGrid))).mapOutput Machine.divideRat
    (fun x => Machine.runs_divideRat (x.1.a.p.top x.2.val) qGrid (zero_lt_one.trans qGrid_gt_one).ne')
  let low : WordQuery bandIndexWord (fun x => setWord (univ \ x.1.a.rest x.2.val)) :=
    ((graph.edgeTicks (G := fun x => x.1.G)).pair (threshold.pair raw.right.right.left)).mapOutput Machine.guideThresholdMask fun x => by
      have he : (univ : Edges x.1.G).filter (fun e => x.1.a.d e ≤ x.1.a.p.top x.2.val/qGrid) = univ \ x.1.a.rest x.2.val := by
        ext e; simp [Climb.rest,pending,not_lt]
      rw [← he]
      exact Machine.runs_guideThresholdMask _ _
  let pending := low.complementMask (n := fun x : BandIndex => x.1.G.m) |>.castOutput
    (right := fun (x : BandIndex) => setWord (x.1.a.rest x.2.val)) (fun x => by
      congr 1; ext e; simp)
  pending.pair (graph.componentMasks (G := fun x : BandIndex => x.1.G) low)

private def readBandTable : WordQuery BandData.word (fun x => x.a.bandTable x.count) :=
  (WordQuery.id BandData.word).indexedFramed (dataWord := BandData.context) (entry := fun x j => x.a.bandRow j.val) readBandRow

def Machine.bandTable : Machine := readBandTable.machine

theorem Machine.runs_bandTable {G : Graph} (a : Climb G) (count : ℕ) :
    Machine.bandTable.runs (frameWord (List.replicate count true) (frameWord (graphWord G)
      (frameWord (guideWord a.d) (ratWord (a.p.top 0))))) (a.bandTable count) := readBandTable.runs ⟨G,a,count⟩

namespace WordQuery

variable {T : Type} {input : T → Word} {G : T → Graph} {a : (x : T) → Climb (G x)}
  {j : T → ℕ} {count : T → ℕ}

def bandRowAt (table : WordQuery input (fun x => (a x).bandTable (count x))) (hj : ∀ x, j x < count x)
    (idx : WordQuery input (fun x => List.replicate (j x) true)) : WordQuery input (fun x => (a x).bandRow (j x)) :=
  idx.batchLookup (i := fun x => ⟨j x,hj x⟩) (record := fun x k => (a x).bandRow k.val) table

def bandNowAt (table : WordQuery input (fun x => (a x).bandTable (count x))) (hj : ∀ x, j x+1 < count x)
    (idx : WordQuery input (fun x => List.replicate (j x) true)) : WordQuery input (fun x => setWord ((a x).now (j x))) :=
  let next := idx.append (WordQuery.const input [true]) |>.castOutput
    (right := fun x => List.replicate (j x+1) true) (fun x => by
      change List.replicate (j x) true ++ List.replicate 1 true = _
      rw [List.replicate_append_replicate])
  ((table.bandRowAt (j := j) (fun x => (Nat.lt_succ_self _).trans (hj x)) idx).left.diffMask
    (table.bandRowAt (j := fun x => j x+1) hj next).left).castOutput fun x => by rw [(a x).band_eq_rest_diff]

def bandPartAt {v : (x : T) → V (G x)} (q : WordQuery input (fun x => (a x).bandRow (j x)))
    (idx : WordQuery input (fun x => List.replicate (v x).val true)) :
    WordQuery input (fun x => setWord ((a x).partAt (j x) (v x))) :=
  idx.batchLookup (i := v) (record := fun x u => setWord ((a x).partAt (j x) u)) q.right

end WordQuery
end WeightedECSS
