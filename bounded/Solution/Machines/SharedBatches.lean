module

public import Solution.Machines.Batch
public import Solution.Machines.Framing
import Mathlib.Tactic.Ring

/-! Append a shared word to every entry of a framed batch.

Adapted from `forest-augmentation/Solution/Machines/Batch.lean` at revision `ff10561`.
-/

public section
set_option autoImplicit false

namespace BoundedWeights

open Finset Function Turing

@[expose] def sharedBatchWord (shared : Word) (prefixes : List Word) : Word :=
  wordBatch (prefixes.map (fun entry => entry ++ shared))

lemma shared_batch_word_length (shared : Word) (prefixes : List Word) :
    (sharedBatchWord shared prefixes).length = (wordBatch prefixes).length + 2 * shared.length * prefixes.length := by
  induction prefixes with
  | nil => simp [sharedBatchWord, wordBatch]
  | cons head tail ih =>
    change (batchEntryWord (head ++ shared) ++ sharedBatchWord shared tail).length =
      (batchEntryWord head ++ wordBatch tail).length + 2 * shared.length * (head :: tail).length
    simp only [List.length_append, batch_entry_word_length, ih, List.length_cons]
    ring

private inductive SharedBatchRegister
  | wire | shared | savedShared | sharedTicks | savedTicks | remaining | output
  deriving DecidableEq

private instance : Fintype SharedBatchRegister where
  elems := {.wire, .shared, .savedShared, .sharedTicks, .savedTicks, .remaining, .output}
  complete k := by cases k <;> simp

private inductive SharedBatchPhase
  | readSharedLength | readShared | restoreShared | readEntryLength | writeSharedLength | restoreSharedLength
  | writeEntry | writeShared | clearSharedLength | clearShared | print
  deriving DecidableEq

private instance : Fintype SharedBatchPhase where
  elems := {.readSharedLength, .readShared, .restoreShared, .readEntryLength, .writeSharedLength,
    .restoreSharedLength, .writeEntry, .writeShared, .clearSharedLength, .clearShared, .print}
  complete p := by cases p <;> simp

private abbrev SharedBatchStmt :=
  TM2.Stmt (fun _ : SharedBatchRegister => Bool) SharedBatchPhase (Option Bool)

private abbrev SharedBatchCfg :=
  TM2.Cfg (fun _ : SharedBatchRegister => Bool) SharedBatchPhase (Option Bool)

private def shareGoto (phase : SharedBatchPhase) : SharedBatchStmt := .goto fun _ => phase

private def sharePop (k : SharedBatchRegister) (next : SharedBatchStmt) : SharedBatchStmt :=
  .pop k (fun _ b => b) next

private def shareBit (v : Option Bool) : Bool := v.getD false

private def sharePushTick (k : SharedBatchRegister) (next : SharedBatchStmt) : SharedBatchStmt :=
  .push k (fun _ => true) next

private def shareTransfer (src dst : SharedBatchRegister) (again : SharedBatchPhase) (done : SharedBatchStmt) :
    SharedBatchStmt :=
  sharePop src (.branch Option.isSome (.push dst shareBit (shareGoto again)) done)

private def shareClear (src : SharedBatchRegister) (again next : SharedBatchPhase) : SharedBatchStmt :=
  sharePop src (.branch Option.isSome (shareGoto again) (shareGoto next))

private def sharedBatchProgram : SharedBatchPhase → SharedBatchStmt
  | .readSharedLength =>
    sharePop .wire (.branch Option.isSome
      (.branch shareBit (sharePushTick .remaining (shareGoto .readSharedLength)) (shareGoto .readShared)) .halt)
  | .readShared =>
    sharePop .remaining (.branch Option.isSome
      (sharePop .wire (.branch Option.isSome
        (.push .savedShared shareBit (sharePushTick .sharedTicks (shareGoto .readShared))) .halt))
      (shareGoto .restoreShared))
  | .restoreShared => shareTransfer .savedShared .shared .restoreShared (shareGoto .readEntryLength)
  | .readEntryLength =>
    sharePop .wire (.branch Option.isSome
      (.branch shareBit (sharePushTick .remaining (sharePushTick .output (shareGoto .readEntryLength)))
        (shareGoto .writeSharedLength))
      (shareGoto .clearSharedLength))
  | .writeSharedLength =>
    sharePop .sharedTicks (.branch Option.isSome
      (.push .savedTicks shareBit (.push .output shareBit (shareGoto .writeSharedLength)))
      (.push .output (fun _ => false) (shareGoto .restoreSharedLength)))
  | .restoreSharedLength => shareTransfer .savedTicks .sharedTicks .restoreSharedLength (shareGoto .writeEntry)
  | .writeEntry =>
    sharePop .remaining (.branch Option.isSome
      (sharePop .wire (.branch Option.isSome (.push .output shareBit (shareGoto .writeEntry)) .halt))
      (shareGoto .writeShared))
  | .writeShared =>
    sharePop .shared (.branch Option.isSome
      (.push .savedShared shareBit (.push .output shareBit (shareGoto .writeShared)))
      (shareGoto .restoreShared))
  | .clearSharedLength => shareClear .sharedTicks .clearSharedLength .clearShared
  | .clearShared => shareClear .shared .clearShared .print
  | .print => shareTransfer .output .wire .print .halt

private abbrev sharedBatchTM : FinTM2 where
  K := SharedBatchRegister
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := SharedBatchPhase
  main := .readSharedLength
  σ := Option Bool
  initialState := none
  m := sharedBatchProgram

private def shareRegisters (wire shared savedShared sharedTicks savedTicks remaining output : Word) :
    SharedBatchRegister → Word
  | .wire => wire
  | .shared => shared
  | .savedShared => savedShared
  | .sharedTicks => sharedTicks
  | .savedTicks => savedTicks
  | .remaining => remaining
  | .output => output

private theorem share_set_wire (w h s t u k o v : Word) :
    update (shareRegisters w h s t u k o) .wire v = shareRegisters v h s t u k o := by funext j; cases j <;> rfl
private theorem share_set_shared (w h s t u k o v : Word) :
    update (shareRegisters w h s t u k o) .shared v = shareRegisters w v s t u k o := by funext j; cases j <;> rfl
private theorem share_set_saved_shared (w h s t u k o v : Word) :
    update (shareRegisters w h s t u k o) .savedShared v = shareRegisters w h v t u k o := by funext j; cases j <;> rfl
private theorem share_set_shared_ticks (w h s t u k o v : Word) :
    update (shareRegisters w h s t u k o) .sharedTicks v = shareRegisters w h s v u k o := by funext j; cases j <;> rfl
private theorem share_set_saved_ticks (w h s t u k o v : Word) :
    update (shareRegisters w h s t u k o) .savedTicks v = shareRegisters w h s t v k o := by funext j; cases j <;> rfl
private theorem share_set_remaining (w h s t u k o v : Word) :
    update (shareRegisters w h s t u k o) .remaining v = shareRegisters w h s t u v o := by funext j; cases j <;> rfl
private theorem share_set_output (w h s t u k o v : Word) :
    update (shareRegisters w h s t u k o) .output v = shareRegisters w h s t u k v := by funext j; cases j <;> rfl

private abbrev shareAt (phase : SharedBatchPhase) (cache : Option Bool) (w h s t u k o : Word) : SharedBatchCfg :=
  ⟨some phase, cache, shareRegisters w h s t u k o⟩

private abbrev shareRun : Option SharedBatchCfg → Option SharedBatchCfg :=
  fun c => c.bind sharedBatchTM.step

private theorem share_run_after {a b c : SharedBatchCfg} {n : ℕ}
    (hab : sharedBatchTM.step a = some b) (hbc : shareRun^[n] (some b) = some c) :
    shareRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change shareRun^[n] (sharedBatchTM.step a) = some c
  rwa [hab]

private theorem share_header_bit (bit : Bool) (w k : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .readSharedLength cache (bit :: w) [] [] [] [] k []) =
      some (if bit then shareAt .readSharedLength (some true) w [] [] [] [] (true :: k) []
        else shareAt .readShared (some false) w [] [] [] [] k []) := by
  cases bit <;> change some (TM2.stepAux (sharedBatchProgram .readSharedLength) _ _) = _
  all_goals simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, Bool.cond_false, shareBit, Option.getD_some, sharePushTick, shareGoto,
    share_set_wire, share_set_remaining, Bool.false_eq_true, ite_true, ite_false]

private theorem share_header_runs (width : ℕ) (w k : Word) (cache : Option Bool) :
    shareRun^[width + 1] (some (shareAt .readSharedLength cache
      (List.replicate width true ++ false :: w) [] [] [] [] k [])) =
      some (shareAt .readShared (some false) w [] [] [] [] (List.replicate width true ++ k) []) := by
  induction width generalizing k cache with
  | zero => exact share_header_bit false w k cache
  | succ n ih =>
    apply share_run_after (share_header_bit true (List.replicate n true ++ false :: w) k cache)
    simpa only [ite_true, List.replicate_succ', List.append_assoc, List.singleton_append]
      using ih (true :: k) (some true)

private theorem share_read_shared_bit (bit : Bool) (w s t k : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .readShared cache (bit :: w) [] s t [] (true :: k) []) =
      some (shareAt .readShared (some bit) w [] (bit :: s) (true :: t) [] k []) := by
  change some (TM2.stepAux (sharedBatchProgram .readShared) _ _) = _
  simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, shareBit, Option.getD_some, sharePushTick, shareGoto,
    share_set_remaining, share_set_wire, share_set_saved_shared, share_set_shared_ticks]

private theorem share_read_shared_end (w s t : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .readShared cache w [] s t [] [] []) =
      some (shareAt .restoreShared none w [] s t [] [] []) := by
  change some (TM2.stepAux (sharedBatchProgram .readShared) _ _) = _
  simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, shareGoto, share_set_remaining]

private theorem share_read_shared_runs (shared w s t : Word) (cache : Option Bool) :
    shareRun^[shared.length + 1]
      (some (shareAt .readShared cache (shared ++ w) [] s t [] (List.replicate shared.length true) [])) =
      some (shareAt .restoreShared none w [] (shared.reverse ++ s) (List.replicate shared.length true ++ t) [] [] []) := by
  induction shared generalizing s t cache with
  | nil => exact share_read_shared_end w s t cache
  | cons bit shared ih =>
    apply share_run_after (share_read_shared_bit bit (shared ++ w) s t (List.replicate shared.length true) cache)
    rw [List.reverse_cons, List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append,
      List.append_assoc, List.singleton_append]
    exact ih (bit :: s) (true :: t) (some bit)

private theorem share_restore_shared_bit (bit : Bool) (w h s t o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .restoreShared cache w h (bit :: s) t [] [] o) =
      some (shareAt .restoreShared (some bit) w (bit :: h) s t [] [] o) := by
  change some (TM2.stepAux (sharedBatchProgram .restoreShared) _ _) = _
  simp only [sharedBatchProgram, shareTransfer, sharePop, TM2.stepAux, shareRegisters, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, shareBit, Option.getD_some, shareGoto,
    share_set_saved_shared, share_set_shared]

private theorem share_restore_shared_end (w h t o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .restoreShared cache w h [] t [] [] o) =
      some (shareAt .readEntryLength none w h [] t [] [] o) := by
  change some (TM2.stepAux (sharedBatchProgram .restoreShared) _ _) = _
  simp only [sharedBatchProgram, shareTransfer, sharePop, TM2.stepAux, shareRegisters, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, shareGoto, share_set_saved_shared]

private theorem share_restore_shared_runs (w h s t o : Word) (cache : Option Bool) :
    shareRun^[s.length + 1] (some (shareAt .restoreShared cache w h s t [] [] o)) =
      some (shareAt .readEntryLength none w (s.reverse ++ h) [] t [] [] o) := by
  induction s generalizing h cache with
  | nil => exact share_restore_shared_end w h t o cache
  | cons bit s ih =>
    change shareRun^[s.length + 1 + 1] (some (shareAt .restoreShared cache w h (bit :: s) t [] [] o)) = _
    apply share_run_after (share_restore_shared_bit bit w h s t o cache)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (bit :: h) (some bit)

private theorem share_prepare (shared tail : Word) :
    shareRun^[shared.length + 1 + (shared.length + 1) + (shared.length + 1)]
      (some (initList sharedBatchTM (frameWord shared tail))) =
      some (shareAt .readEntryLength none tail shared [] (List.replicate shared.length true) [] [] []) := by
  let w := frameWord shared tail
  have hi : initList sharedBatchTM w = shareAt .readSharedLength none w [] [] [] [] [] [] := by
    have hs : (initList sharedBatchTM w).stk = shareRegisters w [] [] [] [] [] [] := by funext k; cases k <;> rfl
    exact congrArg (fun S => (⟨some .readSharedLength, none, S⟩ : SharedBatchCfg)) hs
  have h₁ := share_header_runs shared.length (shared ++ tail) [] none
  have h₂ := share_read_shared_runs shared tail [] [] (some false)
  have h₃ := share_restore_shared_runs tail [] shared.reverse (List.replicate shared.length true) [] none
  rw [List.append_nil] at h₁
  simp only [List.append_nil] at h₂
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h₃
  rw [hi, Function.iterate_add_apply, Function.iterate_add_apply]
  dsimp only [w, frameWord]
  rw [h₁, h₂]
  exact h₃

private theorem share_entry_length_bit (bit : Bool) (w h t k o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .readEntryLength cache (bit :: w) h [] t [] k o) =
      some (if bit then shareAt .readEntryLength (some true) w h [] t [] (true :: k) (true :: o)
        else shareAt .writeSharedLength (some false) w h [] t [] k o) := by
  cases bit <;> change some (TM2.stepAux (sharedBatchProgram .readEntryLength) _ _) = _
  all_goals simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, Bool.cond_false, shareBit, Option.getD_some, sharePushTick, shareGoto,
    share_set_wire, share_set_remaining, share_set_output, Bool.false_eq_true, ite_true, ite_false]

private theorem share_entry_length_runs (size : ℕ) (w h t k o : Word) (cache : Option Bool) :
    shareRun^[size + 1] (some (shareAt .readEntryLength cache (List.replicate size true ++ false :: w) h [] t [] k o)) =
      some (shareAt .writeSharedLength (some false) w h [] t []
        (List.replicate size true ++ k) (List.replicate size true ++ o)) := by
  induction size generalizing k o cache with
  | zero => exact share_entry_length_bit false w h t k o cache
  | succ n ih =>
    apply share_run_after (share_entry_length_bit true (List.replicate n true ++ false :: w) h t k o cache)
    simpa only [ite_true, List.replicate_succ', List.append_assoc, List.singleton_append]
      using ih (true :: k) (true :: o) (some true)

private theorem share_length_write_bit (w h t u k o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .writeSharedLength cache w h [] (true :: t) u k o) =
      some (shareAt .writeSharedLength (some true) w h [] t (true :: u) k (true :: o)) := by
  change some (TM2.stepAux (sharedBatchProgram .writeSharedLength) _ _) = _
  simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, shareBit, Option.getD_some, shareGoto, share_set_shared_ticks,
    share_set_saved_ticks, share_set_output]

private theorem share_length_write_end (w h u k o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .writeSharedLength cache w h [] [] u k o) =
      some (shareAt .restoreSharedLength none w h [] [] u k (false :: o)) := by
  change some (TM2.stepAux (sharedBatchProgram .writeSharedLength) _ _) = _
  simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, shareGoto, share_set_shared_ticks, share_set_output]

private theorem share_length_write_runs (width : ℕ) (w h u k o : Word) (cache : Option Bool) :
    shareRun^[width + 1] (some (shareAt .writeSharedLength cache w h [] (List.replicate width true) u k o)) =
      some (shareAt .restoreSharedLength none w h [] [] (List.replicate width true ++ u) k
        (false :: (List.replicate width true ++ o))) := by
  induction width generalizing u o cache with
  | zero => exact share_length_write_end w h u k o cache
  | succ n ih =>
    apply share_run_after (share_length_write_bit w h (List.replicate n true) u k o cache)
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (true :: u) (true :: o) (some true)

private theorem share_length_restore_bit (bit : Bool) (w h t u k o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .restoreSharedLength cache w h [] t (bit :: u) k o) =
      some (shareAt .restoreSharedLength (some bit) w h [] (bit :: t) u k o) := by
  change some (TM2.stepAux (sharedBatchProgram .restoreSharedLength) _ _) = _
  simp only [sharedBatchProgram, shareTransfer, sharePop, TM2.stepAux, shareRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, shareBit, Option.getD_some, shareGoto,
    share_set_saved_ticks, share_set_shared_ticks]

private theorem share_length_restore_end (w h t k o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .restoreSharedLength cache w h [] t [] k o) =
      some (shareAt .writeEntry none w h [] t [] k o) := by
  change some (TM2.stepAux (sharedBatchProgram .restoreSharedLength) _ _) = _
  simp only [sharedBatchProgram, shareTransfer, sharePop, TM2.stepAux, shareRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, shareGoto, share_set_saved_ticks]

private theorem share_length_restore_runs (w h t u k o : Word) (cache : Option Bool) :
    shareRun^[u.length + 1] (some (shareAt .restoreSharedLength cache w h [] t u k o)) =
      some (shareAt .writeEntry none w h [] (u.reverse ++ t) [] k o) := by
  induction u generalizing t cache with
  | nil => exact share_length_restore_end w h t k o cache
  | cons bit u ih =>
    change shareRun^[u.length + 1 + 1] (some (shareAt .restoreSharedLength cache w h [] t (bit :: u) k o)) = _
    apply share_run_after (share_length_restore_bit bit w h t u k o cache)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (bit :: t) (some bit)

private theorem share_write_entry_bit (bit : Bool) (w h t k o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .writeEntry cache (bit :: w) h [] t [] (true :: k) o) =
      some (shareAt .writeEntry (some bit) w h [] t [] k (bit :: o)) := by
  change some (TM2.stepAux (sharedBatchProgram .writeEntry) _ _) = _
  simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, shareBit, Option.getD_some, shareGoto,
    share_set_remaining, share_set_wire, share_set_output]

private theorem share_write_entry_end (w h t o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .writeEntry cache w h [] t [] [] o) =
      some (shareAt .writeShared none w h [] t [] [] o) := by
  change some (TM2.stepAux (sharedBatchProgram .writeEntry) _ _) = _
  simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, shareGoto, share_set_remaining]

private theorem share_write_entry_runs (entry w h t o : Word) (cache : Option Bool) :
    shareRun^[entry.length + 1] (some (shareAt .writeEntry cache (entry ++ w) h [] t []
      (List.replicate entry.length true) o)) =
      some (shareAt .writeShared none w h [] t [] [] (entry.reverse ++ o)) := by
  induction entry generalizing o cache with
  | nil => exact share_write_entry_end w h t o cache
  | cons bit entry ih =>
    apply share_run_after (share_write_entry_bit bit (entry ++ w) h t (List.replicate entry.length true) o cache)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (bit :: o) (some bit)

private theorem share_write_shared_bit (bit : Bool) (w h s t o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .writeShared cache w (bit :: h) s t [] [] o) =
      some (shareAt .writeShared (some bit) w h (bit :: s) t [] [] (bit :: o)) := by
  change some (TM2.stepAux (sharedBatchProgram .writeShared) _ _) = _
  simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, shareBit, Option.getD_some, shareGoto,
    share_set_shared, share_set_saved_shared, share_set_output]

private theorem share_write_shared_end (w s t o : Word) (cache : Option Bool) :
    sharedBatchTM.step (shareAt .writeShared cache w [] s t [] [] o) =
      some (shareAt .restoreShared none w [] s t [] [] o) := by
  change some (TM2.stepAux (sharedBatchProgram .writeShared) _ _) = _
  simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, shareGoto, share_set_shared]

private theorem share_write_shared_runs (w h s t o : Word) (cache : Option Bool) :
    shareRun^[h.length + 1] (some (shareAt .writeShared cache w h s t [] [] o)) =
      some (shareAt .restoreShared none w [] (h.reverse ++ s) t [] [] (h.reverse ++ o)) := by
  induction h generalizing s o cache with
  | nil => exact share_write_shared_end w s t o cache
  | cons bit h ih =>
    change shareRun^[h.length + 1 + 1] (some (shareAt .writeShared cache w (bit :: h) s t [] [] o)) = _
    apply share_run_after (share_write_shared_bit bit w h s t o cache)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.append_assoc, List.singleton_append]
    exact ih (bit :: s) (bit :: o) (some bit)

private def shareEntryCost (shared entry : Word) : ℕ :=
  2 * entry.length + 4 * shared.length + 6

private theorem share_entry_runs (shared entry tail o : Word) :
    shareRun^[shareEntryCost shared entry] (some (shareAt .readEntryLength none (batchEntryWord entry ++ tail)
      shared [] (List.replicate shared.length true) [] [] o)) =
      some (shareAt .readEntryLength none tail shared [] (List.replicate shared.length true)
        [] [] ((batchEntryWord (entry ++ shared)).reverse ++ o)) := by
  let t := List.replicate shared.length true
  let k := List.replicate entry.length true
  let header := false :: (t ++ (k ++ o))
  have h₁ := share_entry_length_runs entry.length (entry ++ tail) shared t [] o none
  have h₂ := share_length_write_runs shared.length (entry ++ tail) shared [] k (k ++ o) (some false)
  have h₃ := share_length_restore_runs (entry ++ tail) shared [] t k header none
  have h₄ := share_write_entry_runs entry tail shared t header none
  have h₅ := share_write_shared_runs tail shared [] t (entry.reverse ++ header) none
  have h₆ := share_restore_shared_runs tail [] shared.reverse t (shared.reverse ++ (entry.reverse ++ header)) none
  simp only [List.append_nil] at h₁ h₂ h₅ h₆
  simp only [t, List.length_replicate, List.reverse_replicate, List.append_nil] at h₃
  simp only [List.length_reverse, List.reverse_reverse] at h₆
  have hout : (batchEntryWord (entry ++ shared)).reverse ++ o =
      shared.reverse ++ (entry.reverse ++ header) := by
    simp only [batchEntryWord, List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.length_append, List.append_assoc, List.cons_append, List.nil_append, header, t, k]
    rw [Nat.add_comm entry.length shared.length, List.replicate_add, List.append_assoc]
  have htime : shareEntryCost shared entry =
      shared.length + 1 + (shared.length + 1) + (entry.length + 1) + (shared.length + 1) +
      (shared.length + 1) + (entry.length + 1) := by unfold shareEntryCost; omega
  rw [htime]
  simp only [batchEntryWord, List.append_assoc, List.cons_append]
  rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply,
    h₃, Function.iterate_add_apply, h₄, Function.iterate_add_apply, h₅]
  change _ = some (shareAt .readEntryLength none tail shared [] t [] []
    ((batchEntryWord (entry ++ shared)).reverse ++ o))
  rw [hout]
  exact h₆

private def shareEntriesCost (shared : Word) (entries : List Word) : ℕ :=
  (entries.map (shareEntryCost shared)).sum

private theorem share_entries_runs (shared : Word) (entries : List Word) (o : Word) :
    shareRun^[shareEntriesCost shared entries + 1]
      (some (shareAt .readEntryLength none (wordBatch entries) shared [] (List.replicate shared.length true) [] [] o)) =
      some (shareAt .clearSharedLength none [] shared [] (List.replicate shared.length true) [] []
        ((sharedBatchWord shared entries).reverse ++ o)) := by
  induction entries generalizing o with
  | nil =>
    change some (TM2.stepAux (sharedBatchProgram .readEntryLength) _ _) = _
    simp only [sharedBatchProgram, sharePop, TM2.stepAux, shareRegisters, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, shareGoto, share_set_wire, sharedBatchWord, List.map_nil, wordBatch,
      List.flatMap_nil, List.reverse_nil, List.nil_append]
  | cons entry entries ih =>
    have ht : shareEntriesCost shared (entry :: entries) + 1 =
        shareEntriesCost shared entries + 1 + shareEntryCost shared entry := by
      simp only [shareEntriesCost, List.map_cons, List.sum_cons]
      omega
    change shareRun^[shareEntriesCost shared (entry :: entries) + 1]
      (some (shareAt .readEntryLength none (batchEntryWord entry ++ wordBatch entries) shared []
        (List.replicate shared.length true) [] [] o)) = _
    rw [ht, Function.iterate_add_apply, share_entry_runs]
    change _ = some (shareAt .clearSharedLength none [] shared [] (List.replicate shared.length true) [] []
      ((batchEntryWord (entry ++ shared) ++ sharedBatchWord shared entries).reverse ++ o))
    rw [List.reverse_append, List.append_assoc]
    exact ih _

private theorem share_clear_length_runs (w h t o : Word) (cache : Option Bool) :
    shareRun^[t.length + 1] (some (shareAt .clearSharedLength cache w h [] t [] [] o)) =
      some (shareAt .clearShared none w h [] [] [] [] o) := by
  induction t generalizing cache with
  | nil =>
    change some (TM2.stepAux (sharedBatchProgram .clearSharedLength) _ _) = _
    simp only [sharedBatchProgram, shareClear, sharePop, TM2.stepAux, shareRegisters, List.head?_nil,
      List.tail_nil, Option.isSome_none, Bool.cond_false, shareGoto, share_set_shared_ticks]
  | cons bit t ih =>
    have hStep : sharedBatchTM.step (shareAt .clearSharedLength cache w h [] (bit :: t) [] [] o) =
        some (shareAt .clearSharedLength (some bit) w h [] t [] [] o) := by
      change some (TM2.stepAux (sharedBatchProgram .clearSharedLength) _ _) = _
      simp only [sharedBatchProgram, shareClear, sharePop, TM2.stepAux, shareRegisters, List.head?_cons,
        List.tail_cons, Option.isSome_some, Bool.cond_true, shareGoto, share_set_shared_ticks]
    exact share_run_after hStep (ih (some bit))

private theorem share_clear_shared_runs (w h o : Word) (cache : Option Bool) :
    shareRun^[h.length + 1] (some (shareAt .clearShared cache w h [] [] [] [] o)) =
      some (shareAt .print none w [] [] [] [] [] o) := by
  induction h generalizing cache with
  | nil =>
    change some (TM2.stepAux (sharedBatchProgram .clearShared) _ _) = _
    simp only [sharedBatchProgram, shareClear, sharePop, TM2.stepAux, shareRegisters, List.head?_nil,
      List.tail_nil, Option.isSome_none, Bool.cond_false, shareGoto, share_set_shared]
  | cons bit h ih =>
    have hStep : sharedBatchTM.step (shareAt .clearShared cache w (bit :: h) [] [] [] [] o) =
        some (shareAt .clearShared (some bit) w h [] [] [] [] o) := by
      change some (TM2.stepAux (sharedBatchProgram .clearShared) _ _) = _
      simp only [sharedBatchProgram, shareClear, sharePop, TM2.stepAux, shareRegisters, List.head?_cons,
        List.tail_cons, Option.isSome_some, Bool.cond_true, shareGoto, share_set_shared]
    exact share_run_after hStep (ih (some bit))

private theorem share_print_runs (w o : Word) (cache : Option Bool) :
    shareRun^[o.length + 1] (some (shareAt .print cache w [] [] [] [] [] o)) =
      some (haltList sharedBatchTM (o.reverse ++ w)) := by
  induction o generalizing w cache with
  | nil =>
    change some (TM2.stepAux (sharedBatchProgram .print) _ _) = _
    simp only [sharedBatchProgram, shareTransfer, sharePop, TM2.stepAux, shareRegisters, List.head?_nil,
      List.tail_nil, Option.isSome_none, Bool.cond_false, share_set_output, List.reverse_nil, List.nil_append]
    have hs : (haltList sharedBatchTM w).stk = shareRegisters w [] [] [] [] [] [] := by
      funext k
      cases k <;> rfl
    exact congrArg (fun S => some (⟨none, none, S⟩ : SharedBatchCfg)) hs.symm
  | cons bit o ih =>
    have hStep : sharedBatchTM.step (shareAt .print cache w [] [] [] [] [] (bit :: o)) =
        some (shareAt .print (some bit) (bit :: w) [] [] [] [] [] o) := by
      change some (TM2.stepAux (sharedBatchProgram .print) _ _) = _
      simp only [sharedBatchProgram, shareTransfer, sharePop, TM2.stepAux, shareRegisters, List.head?_cons,
        List.tail_cons, Option.isSome_some, Bool.cond_true, shareBit, Option.getD_some,
        shareGoto, share_set_wire, share_set_output]
    apply share_run_after hStep
    exact (ih (bit :: w) (some bit)).trans (by rw [List.reverse_cons, List.append_assoc, List.singleton_append]; rfl)

private theorem share_entries_cost_le (shared : Word) (entries : List Word) :
    shareEntriesCost shared entries ≤ 6 * (wordBatch entries).length + 4 * (shared.length * entries.length) := by
  induction entries with
  | nil => exact Nat.zero_le _
  | cons entry entries ih =>
    change shareEntryCost shared entry + shareEntriesCost shared entries ≤
      6 * (batchEntryWord entry ++ wordBatch entries).length + 4 * (shared.length * (entry :: entries).length)
    simp only [shareEntryCost, List.length_append, batch_entry_word_length, List.length_cons, Nat.mul_succ]
    omega

noncomputable def Machine.shareBatch : Machine where
  tm := sharedBatchTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  bound := Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 12 * Polynomial.X + Polynomial.C 7

/-- Append the shared word to each entry, updating each unary length
prefix. The machine restores the shared word and its length after each entry. -/
theorem Machine.runs_shareBatch (shared : Word) (entries : List Word) :
    Machine.shareBatch.runs (frameWord shared (wordBatch entries)) (sharedBatchWord shared entries) := by
  let w := frameWord shared (wordBatch entries)
  let out := sharedBatchWord shared entries
  let width := shared.length
  let prep := width + 1 + (width + 1) + (width + 1)
  let steps := out.length + 1 + (width + 1) + (width + 1) + (shareEntriesCost shared entries + 1) + prep
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have h₁ := share_prepare shared (wordBatch entries)
    have h₂ := share_entries_runs shared entries []
    have h₃ := share_clear_length_runs [] shared (List.replicate width true) out.reverse none
    have h₄ := share_clear_shared_runs [] shared out.reverse none
    have h₅ := share_print_runs [] out.reverse none
    rw [List.append_nil] at h₂
    rw [List.length_replicate] at h₃
    rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h₅
    change shareRun^[steps] (some (initList sharedBatchTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList sharedBatchTM (out.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, steps]
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, Function.iterate_add_apply,
      h₃, Function.iterate_add_apply, h₄]
    exact h₅
  · have hIn : w.length = 2 * width + 1 + (wordBatch entries).length := frameWord_length _ _
    have hOut : out.length = (wordBatch entries).length + 2 * (width * entries.length) := by
      change (sharedBatchWord shared entries).length = _
      rw [shared_batch_word_length, Nat.mul_assoc]
    have hBound : shareEntriesCost shared entries ≤ 6 * (wordBatch entries).length + 4 * (width * entries.length) :=
      share_entries_cost_le shared entries
    have hCount := word_batch_nonshort entries
    have hProduct : width * entries.length ≤ w.length ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    simp only [Machine.shareBatch, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    change steps ≤ 6 * w.length ^ 2 + 12 * w.length + 7
    dsimp only [steps, prep]
    omega

theorem Machine.runs_batch_map {α : Type} (m : Machine) (entries : List α)
    (encode decode : α → Word) (h : ∀ x ∈ entries, m.runs (encode x) (decode x)) :
    (Machine.batch m).runs (wordBatch (entries.map encode)) (entries.flatMap decode) := by
  have hEntries : List.Forall₂ m.runs (entries.map encode) (entries.map decode) := by
    induction entries with
    | nil => exact .nil
    | cons a entries ih =>
      exact .cons (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))
  simpa only [List.flatten_eq_flatMap, List.flatMap_map, id_eq, Function.comp_def] using
    Machine.runs_batch m _ _ hEntries

end BoundedWeights
