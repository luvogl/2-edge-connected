module

public import Solution.Ascending.EntryInvariant
public import Solution.Terminal.TraceBands
public import Solution.Terminal.TraceEntries
import Mathlib.Tactic

/-! Replacing an unprocessed trace entry or extending the trace preserves
every certificate obtained from its completed bands. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

structure SamePrefix (t u : Trace G) (n : ℕ) : Prop where
  residue : t.residue = u.residue
  saving : t.saving = u.saving
  bought : ∀ i ≤ n, t.bought i = u.bought i
  flags : ∀ i ≤ n, t.flags i = u.flags i
  entry : ∀ i < n, t.entry i = u.entry i
  stored : ∀ i < n, t.stored i = u.stored i
  connectors : ∀ i < n, t.connectors i = u.connectors i

variable {t u : Trace G} {n : ℕ} (h : SamePrefix t u n)
include h

theorem SamePrefix.plan (hp : a.plan t) : a.plan u := by
  simpa only [Climb.plan,← h.residue,← h.saving] using hp

theorem SamePrefix.traceEntry {i : ℕ} (hi : i < n) :
    traceEntryWord G t i = traceEntryWord G u i := by
  simp only [traceEntryWord,h.bought i hi.le,h.entry i hi,h.flags i hi.le,h.saving]

theorem SamePrefix.clusterRows {i : ℕ} (hi : i < n) :
    a.traceClusterRows t i = a.traceClusterRows u i := by
  have he : traceClusterRecord t i = traceClusterRecord u i := by
    funext C
    simp only [traceClusterRecord,h.stored i hi,h.connectors i hi]
  simp only [traceClusterRows,he]

theorem SamePrefix.bandWord {i : ℕ} (hi : i < n) :
    a.traceBandWord t i = a.traceBandWord u i := by
  rw [traceBandWord,traceBandWord,h.traceEntry hi,h.clusterRows a hi]

theorem SamePrefix.bandWords :
    (List.range n).flatMap (a.traceBandWord t) = (List.range n).flatMap (a.traceBandWord u) := by
  exact List.flatMap_congr fun i hi => h.bandWord a (List.mem_range.mp hi)

private theorem SamePrefix.resetAt_eq (i : ℕ) : resetAt t i = resetAt u i := by
  rw [resetAt,resetAt,h.residue]

private theorem SamePrefix.age_eq (i : ℕ) : age t i = age u i := by
  simp only [age,h.residue]

private theorem SamePrefix.fresh_eq {i : ℕ} (hi : i < n) (C S : Shore G) :
    a.fresh t i C S = a.fresh u i C S := by
  rw [fresh,fresh,h.bought _ (Nat.succ_le_of_lt hi)]

private theorem SamePrefix.freshPenalty_eq {i : ℕ} (hi : i < n) (C S : Shore G) (P : Penalty G) :
    a.freshPenalty t i C S P = a.freshPenalty u i C S P := by
  unfold freshPenalty
  dsimp only
  rw [h.fresh_eq a hi C S,h.entry _ hi,h.connectors _ hi,h.bought _ (Nat.succ_le_of_lt hi)]

private theorem SamePrefix.resetPenalty_eq {i : ℕ} (hi : i < n) (S : Shore G) (P : Penalty G) :
    a.resetPenalty t i S P = a.resetPenalty u i S P := by
  unfold resetPenalty
  dsimp only
  rw [h.entry i hi]
  split
  · apply propext
    have hf (j : ℕ) (hj : j < i) (C : Shore G) :
        a.freshPenalty t j C S P = a.freshPenalty u j C S P :=
      h.freshPenalty_eq a (hj.trans hi) C S P
    constructor <;> rintro ⟨j,hj,C,hDefer,hLatest,hTail⟩ <;> refine ⟨j,hj,C,hDefer,hLatest,?_⟩
    · simpa only [h.saving,h.connectors _ (hj.trans hi),h.fresh_eq a (hj.trans hi),h.flags _ hi.le,hf _ hj] using hTail
    · simpa only [← h.saving,← h.connectors _ (hj.trans hi),← h.fresh_eq a (hj.trans hi),← h.flags _ hi.le,← hf _ hj] using hTail
  · rfl

private theorem SamePrefix.stepPenalty_eq {i : ℕ} (hi : i < n) (S : Shore G)
    {prev prev' : Penalty G → Prop} (hp : prev = prev') (P : Penalty G) :
    a.stepPenalty t i S prev P = a.stepPenalty u i S prev' P := by
  unfold stepPenalty
  simp only [h.bought _ (Nat.succ_le_of_lt hi),h.fresh_eq a hi,h.freshPenalty_eq a hi,h.entry _ hi,hp]

private theorem SamePrefix.entryPenalty_eq {i : ℕ} (hi : i < n) (S : Shore G) :
    a.entryPenalty t i S = a.entryPenalty u i S := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext P
    rw [entryPenalty,entryPenalty,h.resetAt_eq]
    split
    · exact h.resetPenalty_eq a hi S P
    · exact h.stepPenalty_eq a ((Nat.lt_succ_self _).trans hi) S
        (ih ((Nat.lt_succ_self _).trans hi)) P

private theorem SamePrefix.resetRule_eq {i : ℕ} (hi : i < n) :
    a.resetRule t i = a.resetRule u i := by
  have hs : ∀ j ∈ range i, t.stored j = u.stored j :=
    fun j hj => h.stored j ((mem_range.mp hj).trans hi)
  unfold resetRule
  rw [h.resetAt_eq,h.bought _ hi.le,h.entry _ hi]
  congr 1
  apply propext
  constructor <;> rintro ⟨C,hC,hLeaf,hEntry⟩ <;> refine ⟨C,hC,hLeaf,hEntry.trans ?_⟩
  all_goals
    congr 1
    apply biUnion_congr rfl
    intro j hj
    rw [hs j hj]

private theorem SamePrefix.bandStep_eq {i : ℕ} (hi : i < n) : a.bandStep t i = a.bandStep u i := by
  unfold bandStep
  simp only [h.entry _ hi,h.bought _ (Nat.succ_le_of_lt hi),h.flags _ hi.le,
    h.flags _ (Nat.succ_le_of_lt hi),h.saving,h.stored _ hi,h.connectors _ hi]

theorem SamePrefix.history (ht : a.history t n) : a.history u n := by
  refine ⟨h.residue ▸ ht.1,(h.bought _ (Nat.zero_le _)).symm.trans ht.2.1,
    (h.flags _ (Nat.zero_le _)).symm.trans ht.2.2.1,?_⟩
  intro i hi
  obtain ⟨hR,hP,hInv,hFlag,hStep⟩ := ht.2.2.2 i hi
  have hP' : a.entryPenalty t i = a.entryPenalty u i := funext (h.entryPenalty_eq a hi)
  refine ⟨h.resetRule_eq a hi ▸ hR, h.entry _ hi ▸ hP,?_,?_,h.bandStep_eq a hi ▸ hStep⟩
  · simpa only [h.entry _ hi,h.age_eq,h.flags _ hi.le,hP'] using hInv
  · simpa only [h.flags _ hi.le,h.saving] using hFlag

omit h

@[expose] def updateEntry (t : Trace G) (i : ℕ) (A : Edges G) : Trace G :=
  {t with entry := Function.update t.entry i A}

theorem updateEntry_same (t : Trace G) (i : ℕ) (A : Edges G) : SamePrefix t (updateEntry t i A) i := by
  refine ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  intro j hj
  simp [updateEntry,Function.update_of_ne hj.ne]

@[expose] def extendBand (i : ℕ) (t : Trace G) (B : Edges G) (Z K : Shore G → Edges G) : Trace G :=
  {t with bought := Function.update t.bought (i+1) B,
          flags := Function.update t.flags (i+1) (a.nextFlags i (t.flags i) (t.saving i)),
          stored := Function.update t.stored i Z,
          connectors := Function.update t.connectors i K}

theorem extendBand_same (i : ℕ) (t : Trace G) (B : Edges G) (Z K : Shore G → Edges G) :
    SamePrefix t (a.extendBand i t B Z K) i := by
  refine ⟨rfl,rfl,?_,?_,fun _ _ => rfl,?_,?_⟩
  · intro j hj
    simp [extendBand,Function.update_of_ne (by omega : j ≠ i+1)]
  · intro j hj
    simp [extendBand,Function.update_of_ne (by omega : j ≠ i+1)]
  · intro j hj
    simp [extendBand,Function.update_of_ne hj.ne]
  · intro j hj
    simp [extendBand,Function.update_of_ne hj.ne]

theorem extendBand_ready (i : ℕ) (t : Trace G) (B : Edges G) (Z K : Shore G → Edges G)
    (hReady : a.ready t i) : a.ready (a.extendBand i t B Z K) i := by
  let u := a.extendBand i t B Z K
  have h := a.extendBand_same i t B Z K
  exact a.ready_after_reset hReady.1 (h.plan a hReady.2.1) hReady.2.2.1
    (h.history a hReady.2.2.2.1) (by
      have hR := hReady.2.2.2.2.1
      unfold resetRule at hR ⊢
      rw [← h.resetAt_eq,← h.bought i le_rfl]
      by_cases hr : resetAt t i
      · simp only [ite_eq_left hr] at hR ⊢
        obtain ⟨S,hS,hB,he⟩ := hR
        refine ⟨S,hS,hB,he.trans ?_⟩
        congr 1
        apply biUnion_congr rfl
        intro j hj
        rw [h.stored j (mem_range.mp hj)]
      · simp only [ite_eq_right hr] at hR ⊢
        exact hR)

theorem history_succ {t : Trace G} {i : ℕ} (hReady : a.ready t i) (hStep : a.bandStep t i) :
    a.history t (i+1) := by
  have ht := hReady.2.2.2.1
  refine ⟨ht.1,ht.2.1,ht.2.2.1,fun j hj => ?_⟩
  by_cases h : j < i
  · exact ht.2.2.2 j h
  · have he : j = i := by omega
    subst j
    exact ⟨hReady.2.2.2.2.1,hReady.2.2.2.2.2.1,hReady.2.2.2.2.2.2.1,hReady.2.2.2.2.2.2.2,hStep⟩

end WeightedECSS.Graph.Climb
