module

public import Solution.Frontier.RepresentativeRows
public import Solution.Frontier.OrderedColumns
import Solution.Machines.IndexedMinimum
import Solution.Optimization.RationalQueries
import Solution.Ascending.EligibilityEncoding
import Mathlib.Tactic

/-! Select the largest shore among the minimal deficient cuts. The
column order breaks ties, and its two shores determine the orientation. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

namespace WordQuery

def minimumAt {A : Type} {input dataWord : A → Word} {n : A → ℕ}
    (q : WordQuery input (fun a => frameWord (List.replicate (n a) true) (dataWord a)))
    {score : (a : A) → Fin (n a) → ℚ} {entry : (a : A) → Fin (n a) → Word}
    (s : WordQuery (fun x : (a : A) × Fin (n a) => frameWord (List.replicate x.2.val true) (dataWord x.1))
      (fun x => ratWord (score x.1 x.2)))
    (r : WordQuery (fun x : (a : A) × Fin (n a) => frameWord (List.replicate x.2.val true) (dataWord x.1))
      (fun x => entry x.1 x.2))
    (index : (a : A) → Fin (n a))
    (h : ∀ a, (List.finRange (n a)).find? (fun i => decide (∀ j, score a i ≤ score a j)) = some (index a)) :
    WordQuery input (fun a => entry a (index a)) :=
  q.mapOutput (Machine.indexedMinimum s.machine r.machine) fun a =>
    Machine.runs_indexedMinimum_at s.machine r.machine (dataWord a) (score a) (entry a)
      (fun i => s.runs ⟨a,i⟩) (fun i => r.runs ⟨a,i⟩) (h a)

end WordQuery

lemma firstMinimum_exists {n : ℕ} (hn : 0 < n) (score : Fin n → ℚ) :
    ∃ i, (List.finRange n).find? (fun i => decide (∀ j, score i ≤ score j)) = some i := by
  let P (i : Fin n) := decide (∀ j, score i ≤ score j)
  have hn' : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image univ score hn'
  have hp : P k = true := decide_eq_true (fun j => hk j (mem_univ _))
  change ∃ i, (List.finRange n).find? P = some i
  cases h : (List.finRange n).find? P with
  | none => exact (List.find?_eq_none.mp h k (List.mem_finRange k) hp).elim
  | some i => exact ⟨i,rfl⟩

namespace Frontier.FrontierInput.GuessJob
open Graph

variable (x : GuessJob)

lemma column_count_pos : 0 < (x.a.columns x.guess).card := by
  have hc : x.a.C.Nonempty := card_pos.mp (by have := x.a.stateIndex.2.1; omega)
  obtain ⟨v,hv⟩ := hc
  have hv' : originalVertex x.a.G x.a.heavyLabels v ∈ x.a.expandedRoot := (original_mem_extended _ _ _ _).mpr hv
  exact card_pos.mpr ⟨_,mem_union_right _ (mem_image_of_mem _ hv')⟩

@[expose] def flip (i : x.Column) : Bool := decide ((x.rightSide i).card < (x.leftSide i).card)

@[expose] def maxShore (i : x.Column) : ℕ :=
  if x.flip i then (x.leftSide i).card else (x.rightSide i).card

@[expose] def pivotScore (i : x.Column) : ℚ := if x.isRep i then -1 - x.maxShore i else 0

@[expose] def pivotIndex : x.Column := Classical.choose (firstMinimum_exists x.column_count_pos x.pivotScore)

lemma pivot_index_spec :
    (List.finRange (x.a.columns x.guess).card).find? (fun i => decide (∀ j, x.pivotScore i ≤ x.pivotScore j)) =
      some x.pivotIndex := Classical.choose_spec (firstMinimum_exists x.column_count_pos x.pivotScore)

lemma pivot_min (i : x.Column) : x.pivotScore x.pivotIndex ≤ x.pivotScore i := by
  have h := List.find?_some x.pivot_index_spec
  exact (of_decide_eq_true h : ∀ j, x.pivotScore x.pivotIndex ≤ x.pivotScore j) i

lemma pivot_exists_iff : x.isRep x.pivotIndex = true ↔ Nonempty x.Rep := by
  refine ⟨fun h => ⟨x.representative _ h⟩,?_⟩
  rintro ⟨r⟩
  obtain ⟨i,hi,_⟩ := x.index_of_rep r
  by_contra h
  have hMin := x.pivot_min i
  have he : x.isRep x.pivotIndex = false := Bool.eq_false_iff.mpr h
  simp only [pivotScore,he,hi,ite_true,Bool.false_eq_true,ite_false] at hMin
  have hN : (0 : ℚ) ≤ x.maxShore i := by positivity
  linarith

@[expose] def pivotRecord (i : x.Column) : Word :=
  frameWord [x.isRep i] (frameWord (setWord (x.column i)) (frameWord [x.flip i] (List.replicate i.val true)))

@[reducible, expose] def pivotData : Word := frameWord (x.pivotRecord x.pivotIndex) x.repData

def repLeft : WordQuery repRead (fun r => setWord (r.1.leftSide r.2)) :=
  repAt.right.right.right.right.right.left

def repRight : WordQuery repRead (fun r => setWord (r.1.rightSide r.2)) :=
  repAt.right.right.right.right.right.right.left

def flipQuery : WordQuery repRead (fun r => [r.1.flip r.2]) :=
  repRight.maskTicks.natValue.compareNat repLeft.maskTicks.natValue

private def pivotScoreQuery : WordQuery repRead (fun r => ratWord (r.1.pivotScore r.2)) :=
  let n : WordQuery repRead (fun r => natWord (r.1.maxShore r.2)) :=
    (flipQuery.choose repLeft.maskTicks.natValue repRight.maskTicks.natValue).castOutput
      (fun r => by unfold maxShore; split <;> rfl)
  let score := (WordQuery.const repRead (ratWord (-1))).subRat n.ratNaturals
  (repAt.left.choose score (WordQuery.const repRead (ratWord 0))).castOutput fun r => by
    unfold pivotScore
    split <;> rfl

private def pivotRow : WordQuery repRead (fun r => r.1.pivotRecord r.2) :=
  let raw := WordQuery.id repRead
  let scope : WordQuery repRead (fun r => setWord (r.1.column r.2)) :=
    repAt.right.right.right.left.castOutput fun r => congrArg setWord (r.1.columnRecord_shore r.2)
  repAt.left.pair (scope.pair (flipQuery.pair raw.left))

def pivotQuery : WordQuery repData pivotData :=
  let raw := WordQuery.id repData
  ((raw.left.pair raw).minimumAt (dataWord := repData) pivotScoreQuery pivotRow pivotIndex
    pivot_index_spec).pair raw

end Frontier.FrontierInput.GuessJob
end WeightedECSS
