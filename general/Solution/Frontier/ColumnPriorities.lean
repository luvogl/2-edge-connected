module

public import Solution.Frontier.RankedColumns
public import Solution.Frontier.IntervalQueries
import Solution.Machines.IndexedMinimum
import Solution.Machines.UnaryArithmetic
import Solution.Machines.CountedWords
import Solution.Ascending.EligibilityEncoding
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Read the earliest representative contained in each column, then
encode the ordering keys used by the leaf rank machine. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput.GuessJob
open Graph

variable (x : GuessJob)

@[reducible, expose] def pivotRead (r : ReadColumn) : Word :=
  frameWord (List.replicate r.2.val true) r.1.pivotData

def pivotAt : WordQuery pivotRead (fun r => r.1.repRecord r.2) :=
  let raw := WordQuery.id pivotRead
  (raw.left.pair raw.right.right).pipe repAt

def pivotRoot : WordQuery pivotData (fun x => setWord x.a.expandedRoot) :=
  (WordQuery.id pivotData).right.right.left.left.right.left.right

private def repRankQuery : WordQuery pivotRead (fun r => List.replicate (r.1.repRank r.2) true) :=
  let raw := WordQuery.id pivotRead
  let info : WordQuery pivotRead (fun r => r.1.pivotRecord r.1.pivotIndex) := raw.right.left
  let asRead : WordQuery pivotRead repRead := raw.left.pair raw.right.right
  let left := asRead.pipe repLeft
  let right := asRead.pipe repRight
  let same := raw.left.natValue.eqNat info.right.right.right.natValue
  let turn := info.right.right.left
  let behind := info.right.left.subsetBit left
  (same.choose (turn.choose right.maskTicks left.maskTicks) (behind.choose left.maskTicks right.maskTicks)).castOutput
    (fun r => by
      by_cases he : r.2.val = r.1.pivotIndex.val
      · have h : r.2 = r.1.pivotIndex := Fin.ext he
        simp only [repRank,he,h,decide_true,ite_true]
        split <;> rfl
      · have h : r.2 ≠ r.1.pivotIndex := fun hh => he (congrArg Fin.val hh)
        simp only [repRank,he,h,decide_false,Bool.false_eq_true,ite_false,decide_eq_true_eq]
        split <;> rfl)

private abbrev PriorityJob := (r : ReadColumn) × r.1.Column

@[reducible] private def priorityJob (s : PriorityJob) : Word :=
  frameWord (List.replicate s.2.val true) (pivotRead s.1)

private def priorityCandidate (x : GuessJob) (i j : x.Column) : ℕ :=
  if x.isRep j = true ∧ x.column j ⊆ x.column i then x.repRank j else x.a.Expanded.n+1

private def priorityValue : WordQuery priorityJob (fun s => List.replicate (s.1.1.priorityCandidate s.1.2 s.2) true) :=
  let raw := WordQuery.id priorityJob
  let read : WordQuery priorityJob (fun s : PriorityJob => pivotRead ⟨s.1.1,s.2⟩) := raw.left.pair raw.right.right
  let r := read.pipe (pivotAt.reindex (fun s : PriorityJob => ⟨s.1.1,s.2⟩))
  let t := raw.right.pipe (pivotAt.reindex (fun s : PriorityJob => s.1))
  let keep := r.left
  let sub := r.right.right.right.left.subsetBit t.right.right.right.left
  let rank := read.pipe (repRankQuery.reindex (fun s : PriorityJob => ⟨s.1.1,s.2⟩))
  let width := (raw.right.right.pipe (pivotRoot.reindex (fun s : PriorityJob => s.1.1))).maskWidth.nextTicks
  ((keep.andBit sub).choose rank width).castOutput fun s => by
    simp only [priorityCandidate,s.1.1.columnRecord_shore,← Bool.decide_and]
    by_cases h : s.1.1.isRep s.2 = true ∧ s.1.1.column s.2 ⊆ s.1.1.column s.1.2
    · simp [h.1,h.2,h]
    · rcases not_and_or.mp h with hRep | hSub
      · simp [Bool.eq_false_of_not_eq_true hRep,h]
      · simp [hSub,h]

private def priorityScore : WordQuery priorityJob (fun s => ratWord (s.1.1.priorityCandidate s.1.2 s.2 : ℚ)) :=
  priorityValue.natValue.ratNaturals

private lemma priority_of_minimum (i j : x.Column)
    (h : ∀ k, x.priorityCandidate i j ≤ x.priorityCandidate i k) :
    x.priorityCandidate i j = x.modelRanks.priority i := by
  let R := x.modelRanks
  let F := (R.candidates i).image R.rank
  change _ = if h : F.Nonempty then F.min' h else x.a.Expanded.n+1
  have P (k : x.Column) (hk : x.isRep k = true) (hS : x.column k ⊆ x.column i) :
      x.priorityCandidate i k ∈ F := by
    rw [priorityCandidate,ite_eq_left ⟨hk,hS⟩,x.representative_rank k hk]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hS⟩)
  by_cases hn : F.Nonempty
  · rw [dite_eq_left hn]
    obtain ⟨r,hr,hEq⟩ := mem_image.mp (min'_mem _ hn)
    obtain ⟨k,hk,hRep⟩ := x.index_of_rep r
    have hS : x.column k ⊆ x.column i := by
      have hSub : r.val ⊆ x.column i := (mem_filter.mp hr).2
      change (x.representative k hk).val ⊆ x.column i
      rwa [hRep]
    have hK : x.priorityCandidate i k = F.min' hn := by
      rw [priorityCandidate,ite_eq_left ⟨hk,hS⟩,x.representative_rank k hk,hRep,hEq]
    refine le_antisymm ((h k).trans_eq hK) ?_
    by_cases hJ : x.isRep j = true ∧ x.column j ⊆ x.column i
    · exact min'_le _ _ (P j hJ.1 hJ.2)
    · rw [priorityCandidate,ite_eq_right hJ,← hEq]
      exact (R.rank_le r).trans (Nat.le_succ _)
  · rw [dite_eq_right hn,priorityCandidate]
    split
    · rename_i hJ
      exact (hn ⟨_,P j hJ.1 hJ.2⟩).elim
    · rfl

private def priorityQuery : WordQuery pivotRead (fun r => List.replicate (r.1.modelRanks.priority r.2) true) :=
  let raw := WordQuery.id pivotRead
  let args : WordQuery pivotRead (fun r => frameWord (List.replicate (r.1.a.columns r.1.guess).card true) (pivotRead r)) :=
    raw.right.right.left.pair raw
  args.mapOutput (Machine.indexedMinimum priorityScore.machine priorityValue.machine) fun r => by
    obtain ⟨j,hMin,hRun⟩ := Machine.runs_indexedMinimum _ _ r.1.column_count_pos (pivotRead r)
      (fun j => (r.1.priorityCandidate r.2 j : ℚ))
      (fun j => List.replicate (r.1.priorityCandidate r.2 j) true)
      (fun j => priorityScore.runs ⟨r,j⟩) (fun j => priorityValue.runs ⟨r,j⟩)
    have hEq := r.1.priority_of_minimum r.2 j (fun k => by exact_mod_cast hMin k)
    rwa [hEq] at hRun

@[reducible, expose] def columnTable : ColumnTable where
  n := x.a.Expanded.n
  k := (x.a.columns x.guess).card
  root := x.a.expandedRoot
  column := x.column
  key := x.modelRanks.key

private def orderRow : WordQuery pivotRead (fun r => r.1.columnTable.record r.2) :=
  let raw := WordQuery.id pivotRead
  let root := raw.right.pipe (pivotRoot.reindex fun r : ReadColumn => r.1)
  let c : WordQuery pivotRead (fun r => setWord (r.1.column r.2)) :=
    pivotAt.right.right.right.left.castOutput fun r => congrArg setWord (r.1.columnRecord_shore r.2)
  let width := root.maskWidth
  let tie : WordQuery pivotRead (fun r => List.replicate (r.1.modelRanks.tie r.2) true) :=
    (c.maskTicks.pair width).mapOutput Machine.dropCountedPrefix (fun r => by
      have hh : (r.1.column r.2).card ≤ r.1.a.Expanded.n := by
        simpa using card_le_card (subset_univ (r.1.column r.2))
      have he : (r.1.column r.2).card + r.1.modelRanks.tie r.2 = r.1.a.Expanded.n := Nat.add_sub_of_le hh
      simpa only [List.replicate_append_replicate,List.length_replicate,he] using
        Machine.runs_dropCountedPrefix (List.replicate (r.1.column r.2).card true)
          (List.replicate (r.1.modelRanks.tie r.2) true))
  let first : WordQuery pivotRead (fun r => List.replicate
      (r.1.modelRanks.priority r.2 * (r.1.a.Expanded.n + 1)) true) :=
    (priorityQuery.pair width.nextTicks).mapOutput Machine.repeatWord (fun _ => Machine.runs_multiplyUnary _ _)
  let primary : WordQuery pivotRead (fun r => List.replicate (r.1.modelRanks.primary r.2) true) :=
    (first.append tie).castOutput (fun _ => List.replicate_append_replicate)
  let prod : WordQuery pivotRead (fun r => List.replicate
      (r.1.modelRanks.primary r.2 * (r.1.a.columns r.1.guess).card) true) :=
    (primary.pair raw.right.right.left).mapOutput Machine.repeatWord (fun _ => Machine.runs_multiplyUnary _ _)
  let key : WordQuery pivotRead (fun r => List.replicate (r.1.columnTable.key r.2) true) :=
    (prod.append raw.left).castOutput (fun _ => List.replicate_append_replicate)
  c.pair key.natValue

def tableQuery : WordQuery pivotData (fun x => x.columnTable.word) :=
  let raw := WordQuery.id pivotData
  let size := raw.right.left
  let rows := (size.pair raw).indexedFramed (dataWord := pivotData) (entry := fun x i => x.columnTable.record i) orderRow
  size.pair (pivotRoot.pair rows)

end WeightedECSS.Frontier.FrontierInput.GuessJob
