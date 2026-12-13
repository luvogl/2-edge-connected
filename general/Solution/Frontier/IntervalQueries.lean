module

public import Solution.Frontier.LeafRankQueries
import Solution.Machines.IndexedMinimum
import Solution.Machines.SelectionQueries
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.Composition
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Read the minimum and maximum leaf ranks of a nonempty column. The
predecessor table is shared by all columns of the current guess. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.ColumnTable

variable (a : ColumnTable)

@[expose] def rankTable : Word := wordBatch (List.ofFn fun v : Fin a.n => List.replicate (a.predecessors v).card true)

def allRanks : WordQuery word rankTable :=
  let raw := WordQuery.id word
  let root : WordQuery word (fun a => setWord a.root) := raw.right.left
  (root.maskWidth.pair raw).indexedFramed (dataWord := word)
    (entry := fun a v => List.replicate (a.predecessors v).card true) rankQuery

structure RangeJob where
  a : ColumnTable
  F : Finset (Fin a.n)
  nonempty : F.Nonempty

namespace RangeJob

variable (x : RangeJob)

@[reducible, expose] def word : Word := frameWord (setWord x.F) x.a.rankTable

@[expose] def ranks : Finset ℕ := x.F.image fun v => (x.a.predecessors v).card

lemma ranks_ne : x.ranks.Nonempty := x.nonempty.image _

@[expose] def lo : ℕ := x.ranks.min' x.ranks_ne
@[expose] def hi : ℕ := x.ranks.max' x.ranks_ne + 1

abbrev LeafJob := (x : RangeJob) × Fin x.a.n

@[reducible] private def leafJob (r : LeafJob) : Word :=
  frameWord (List.replicate r.2.val true) r.1.word

private def unaryRank : WordQuery leafJob (fun r => List.replicate (r.1.a.predecessors r.2).card true) :=
  let raw := WordQuery.id leafJob
  raw.left.batchLookup (i := fun r : LeafJob => r.2)
    (record := fun r v => List.replicate (r.1.a.predecessors v).card true) raw.right.right

private def score (last : Bool) (x : RangeJob) (v : Fin x.a.n) : ℚ :=
  if v ∈ x.F then
    if last then -((x.a.predecessors v).card : ℚ) else ((x.a.predecessors v).card : ℚ)
  else x.a.n + 1

private def scoreQuery (last : Bool) : WordQuery leafJob (fun r => ratWord (score last r.1 r.2)) :=
  let raw := WordQuery.id leafJob
  let mask : WordQuery leafJob (fun r => setWord r.1.F) := raw.right.left
  let h := raw.left.maskBit (mask := fun r : LeafJob => r.1.F) (i := fun r => r.2) mask
  let n := mask.maskWidth.nextTicks.natValue.ratNaturals
  let rank := unaryRank.natValue.ratNaturals
  let positive := h.choose rank n
  let negative := h.choose ((WordQuery.const leafJob (ratWord 0)).subRat rank) n
  match last with
  | false => positive.castOutput fun r => by
      by_cases h : r.2 ∈ r.1.F <;> simp [h,score]
  | true => negative.castOutput fun r => by
      by_cases h : r.2 ∈ r.1.F <;> simp [h,score]

private def answer (last : Bool) (x : RangeJob) (v : Fin x.a.n) : Word :=
  List.replicate ((x.a.predecessors v).card+(if last then 1 else 0)) true

private def answerQuery (last : Bool) : WordQuery leafJob (fun r => answer last r.1 r.2) :=
  match last with
  | false => unaryRank.castOutput fun r => by simp [answer]
  | true => unaryRank.nextTicks.castOutput fun r => by simp [answer]

private lemma rank_le_width (v : Fin x.a.n) : (x.a.predecessors v).card ≤ x.a.n := by
  simpa only [card_univ,Fintype.card_fin] using card_le_card (subset_univ (x.a.predecessors v))

private lemma end_value (last : Bool) (v : Fin x.a.n) (hv : ∀ w, score last x v ≤ score last x w) :
    answer last x v = List.replicate (if last then x.hi else x.lo) true := by
  have hIn : v ∈ x.F := by
    by_contra h
    obtain ⟨w,hw⟩ := x.nonempty
    have hh := hv w
    have hLe : ((x.a.predecessors w).card : ℚ) ≤ x.a.n := by exact_mod_cast x.rank_le_width w
    have hn : (0 : ℚ) ≤ (x.a.predecessors w).card := by positivity
    cases last <;> simp [score,h,hw] at hh <;> linarith only [hh,hLe,hn]
  cases last
  · have hMin : (x.a.predecessors v).card = x.lo := by
      refine le_antisymm ?_ (min'_le _ _ (mem_image_of_mem _ hIn))
      obtain ⟨w,hw,hEq⟩ := mem_image.mp (min'_mem _ x.ranks_ne)
      have hh := hv w
      simp only [score,ite_eq_left hIn,ite_eq_left hw,Bool.false_eq_true,ite_false,Nat.cast_le] at hh
      change (x.a.predecessors v).card ≤ x.ranks.min' x.ranks_ne
      rwa [← hEq]
    simp [answer,hMin]
  · have hMax : (x.a.predecessors v).card+1 = x.hi := by
      have hh : (x.a.predecessors v).card = x.ranks.max' x.ranks_ne := by
        have hMember : (x.a.predecessors v).card ∈ x.ranks := mem_image_of_mem _ hIn
        refine le_antisymm (le_max' _ _ hMember) ?_
        obtain ⟨w,hw,hEq⟩ := mem_image.mp (max'_mem _ x.ranks_ne)
        have hh := hv w
        simp only [score,ite_eq_left hIn,ite_eq_left hw,ite_true,neg_le_neg_iff,Nat.cast_le] at hh
        rwa [← hEq]
      rw [hi,hh]
    simpa only [answer,ite_true] using congrArg (fun n => List.replicate n true) hMax

def endQuery (last : Bool) : WordQuery word (fun x => List.replicate (if last then x.hi else x.lo) true) :=
  let raw := WordQuery.id word
  (raw.left.maskWidth.pair raw).mapOutput (Machine.indexedMinimum (scoreQuery last).machine (answerQuery last).machine) fun x => by
    have hN : 0 < x.a.n := by obtain ⟨v,_⟩ := x.nonempty; exact v.isLt.pos
    obtain ⟨v,hv,hRun⟩ := Machine.runs_indexedMinimum _ _ hN x.word
      (score last x) (answer last x) (fun v => (scoreQuery last).runs ⟨x,v⟩)
        (fun v => (answerQuery last).runs ⟨x,v⟩)
    rwa [x.end_value last v hv] at hRun

def endpoints : WordQuery word (fun x => frameWord (List.replicate x.lo true) (List.replicate x.hi true)) :=
  (endQuery false).pair (endQuery true)

end RangeJob
end WeightedECSS.Frontier.ColumnTable
