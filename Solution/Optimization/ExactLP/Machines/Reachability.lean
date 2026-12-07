module

public import Solution.Optimization.ExactLP.Model
import Solution.Optimization.ExactLP.Imports

/-! # Bit-mask reachability and residual cut extraction -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

/-- A delimiter distinguishes the end of a row from a false entry. -/
private def maskRowWord (row : Word) : Word :=
  row.flatMap (fun b => [true, b]) ++ [false]

private theorem mask_row_word_length (row : Word) : (maskRowWord row).length = 2 * row.length + 1 := by
  induction row with
  | nil => rfl
  | cons b row ih =>
    change (true :: b :: maskRowWord row).length = _
    simp only [List.length_cons, ih]
    omega

private def maskMatrixWord (rows : List Word) : Word := rows.flatMap maskRowWord

private def reachabilityWord (rounds : ℕ) (rows : List Word) (mask : Word) : Word :=
  List.replicate rounds true ++ false :: (maskRowWord mask ++ maskMatrixWord rows)

private def maskProduct (row mask : Word) : Bool :=
  (List.zipWith (· && ·) row mask).any id

private def maskStep (rows : List Word) (mask : Word) : Word :=
  rows.map (fun row => maskProduct row mask)

private inductive ReachRegister
  | wire | counter | mask | maskReverse | matrixReverse | nextMask
  deriving DecidableEq

private instance : Fintype ReachRegister where
  elems := {.wire, .counter, .mask, .maskReverse, .matrixReverse, .nextMask}
  complete k := by cases k <;> simp

private inductive ReachMove
  | loadMask | resetRow | nextMask | resetMatrix | reverseOutput | output
  deriving DecidableEq

private instance : Fintype ReachMove where
  elems := {.loadMask, .resetRow, .nextMask, .resetMatrix, .reverseOutput, .output}
  complete m := by cases m <;> simp

private inductive ReachControl
  | readRounds | readMask | pass | scan | clearMask | clearMatrix
  deriving DecidableEq

private instance : Fintype ReachControl where
  elems := {.readRounds, .readMask, .pass, .scan, .clearMask, .clearMatrix}
  complete p := by cases p <;> simp

private abbrev ReachLabel := ReachControl ⊕ ReachMove
private abbrev ReachMemory := Option Bool × Bool
private abbrev ReachStmt := TM2.Stmt (fun _ : ReachRegister => Bool) ReachLabel ReachMemory
private abbrev ReachCfg := TM2.Cfg (fun _ : ReachRegister => Bool) ReachLabel ReachMemory

private def reachPop (k : ReachRegister) (q : ReachStmt) : ReachStmt :=
  .pop k (fun s b => (b, s.2)) q

private def reachBit (s : ReachMemory) : Bool := s.1.getD false

private def reachGoto (l : ReachLabel) : ReachStmt := .goto fun _ => l

private def reachMoveSource : ReachMove → ReachRegister
  | .loadMask | .resetRow | .output => .maskReverse
  | .nextMask => .nextMask
  | .resetMatrix => .matrixReverse
  | .reverseOutput => .mask

private def reachMoveTarget : ReachMove → ReachRegister
  | .loadMask | .resetRow | .nextMask => .mask
  | .resetMatrix | .output => .wire
  | .reverseOutput => .maskReverse

private def reachMoveNext : ReachMove → Option ReachLabel
  | .loadMask | .resetMatrix => some (.inl .pass)
  | .resetRow => some (.inl .scan)
  | .nextMask => some (.inr .resetMatrix)
  | .reverseOutput => some (.inr .output)
  | .output => none

private theorem reach_move_distinct (m : ReachMove) : reachMoveTarget m ≠ reachMoveSource m := by
  cases m <;> decide

private def reachTransfer (m : ReachMove) : ReachStmt :=
  reachPop (reachMoveSource m) (.branch (fun s => s.1.isSome)
    (.push (reachMoveTarget m) reachBit (reachGoto (.inr m)))
    ((reachMoveNext m).elim .halt reachGoto))

private def reachClear (src : ReachRegister) (p : ReachControl) (next : ReachMove) : ReachStmt :=
  reachPop src (.branch (fun s => s.1.isSome) (reachGoto (.inl p)) (reachGoto (.inr next)))

/-- Each matrix entry is copied to the reverse stack while its conjunction
with the corresponding mask bit is accumulated in the finite control. -/
private def reachScan : ReachStmt :=
  reachPop .wire (.branch (fun s => s.1.isSome)
    (.branch reachBit
      (.push .matrixReverse (fun _ => true) (reachPop .wire (.branch (fun s => s.1.isSome)
        (.push .matrixReverse reachBit
          (.pop .mask (fun s a => (a, s.2 || (reachBit s && a.getD false)))
            (.branch (fun s => s.1.isSome)
              (.push .maskReverse reachBit (reachGoto (.inl .scan)))
              .halt)))
        .halt)))
      (.push .matrixReverse (fun _ => false)
        (.push .nextMask Prod.snd (.load (fun s => (s.1, false)) (reachGoto (.inr .resetRow))))))
    (reachGoto (.inl .clearMask)))

private def reachProgram : ReachLabel → ReachStmt
  | .inr m => reachTransfer m
  | .inl .readRounds => reachPop .wire (.branch (fun s => s.1.isSome)
      (.branch reachBit
        (.push .counter (fun _ => true) (reachGoto (.inl .readRounds)))
        (reachGoto (.inl .readMask)))
      .halt)
  | .inl .readMask => reachPop .wire (.branch (fun s => s.1.isSome)
      (.branch reachBit
        (reachPop .wire (.branch (fun s => s.1.isSome)
          (.push .maskReverse reachBit (reachGoto (.inl .readMask)))
          .halt))
        (reachGoto (.inr .loadMask)))
      .halt)
  | .inl .pass => reachPop .counter (.branch (fun s => s.1.isSome)
      (reachGoto (.inl .scan)) (reachGoto (.inl .clearMatrix)))
  | .inl .scan => reachScan
  | .inl .clearMask => reachClear .mask .clearMask .nextMask
  | .inl .clearMatrix => reachClear .wire .clearMatrix .reverseOutput

private abbrev reachabilityTM : FinTM2 where
  K := ReachRegister
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := ReachLabel
  main := .inl .readRounds
  σ := ReachMemory
  initialState := (none, false)
  m := reachProgram

private def reachTapes (w k u v a o : Word) : ReachRegister → Word
  | .wire => w
  | .counter => k
  | .mask => u
  | .maskReverse => v
  | .matrixReverse => a
  | .nextMask => o

private theorem reach_write_wire (w k u v a o b : Word) :
    update (reachTapes w k u v a o) .wire b = reachTapes b k u v a o := by
  funext t
  cases t <;> rfl

private theorem reach_write_counter (w k u v a o b : Word) :
    update (reachTapes w k u v a o) .counter b = reachTapes w b u v a o := by
  funext t
  cases t <;> rfl

private theorem reach_write_mask (w k u v a o b : Word) :
    update (reachTapes w k u v a o) .mask b = reachTapes w k b v a o := by
  funext t
  cases t <;> rfl

private theorem reach_write_mask_reverse (w k u v a o b : Word) :
    update (reachTapes w k u v a o) .maskReverse b = reachTapes w k u b a o := by
  funext t
  cases t <;> rfl

private theorem reach_write_matrix_reverse (w k u v a o b : Word) :
    update (reachTapes w k u v a o) .matrixReverse b = reachTapes w k u v b o := by
  funext t
  cases t <;> rfl

private theorem reach_write_next_mask (w k u v a o b : Word) :
    update (reachTapes w k u v a o) .nextMask b = reachTapes w k u v a b := by
  funext t
  cases t <;> rfl

private abbrev reachAt (label : ReachLabel) (bit : Option Bool) (hit : Bool)
    (w k u v a o : Word) : ReachCfg :=
  ⟨some label, (bit, hit), reachTapes w k u v a o⟩

private abbrev runReach : Option ReachCfg → Option ReachCfg := fun c => c.bind reachabilityTM.step

private theorem reach_run_after {a b c : ReachCfg} {n : ℕ}
    (hab : reachabilityTM.step a = some b) (hbc : runReach^[n] (some b) = some c) :
    runReach^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change runReach^[n] (reachabilityTM.step a) = some c
  rwa [hab]

private theorem reach_transfer_cons (m : ReachMove) (S : ReachRegister → Word) (bit : Option Bool) (hit : Bool)
    (b : Bool) (bs : Word) (hs : S (reachMoveSource m) = b :: bs) :
    reachabilityTM.step ⟨some (.inr m), (bit, hit), S⟩ =
      some (⟨some (.inr m), (some b, hit),
        update (update S (reachMoveSource m) bs) (reachMoveTarget m) (b :: S (reachMoveTarget m))⟩ : ReachCfg) := by
  change some (TM2.stepAux (reachTransfer m) (bit, hit) S) = _
  simp only [reachTransfer, reachPop, TM2.stepAux, hs, List.head?_cons, List.tail_cons, Option.isSome_some,
    Bool.cond_true, reachBit, Option.getD_some, reachGoto, update_of_ne (reach_move_distinct m)]

private theorem reach_transfer_empty (m : ReachMove) (S : ReachRegister → Word) (bit : Option Bool) (hit : Bool)
    (hs : S (reachMoveSource m) = []) :
    reachabilityTM.step ⟨some (.inr m), (bit, hit), S⟩ =
      some (⟨reachMoveNext m, (none, hit), S⟩ : ReachCfg) := by
  change some (TM2.stepAux (reachTransfer m) (bit, hit) S) = _
  simp only [reachTransfer, reachPop, TM2.stepAux, hs, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  have ht : update S (reachMoveSource m) [] = S := by rw [← hs, update_eq_self]
  rw [ht]
  cases h : reachMoveNext m <;> rfl

private theorem reach_transfer_storage (m : ReachMove) (S : ReachRegister → Word)
    (r : Word) (h : S (reachMoveSource m) = r) (hit : Bool) (bit : Option Bool) :
    runReach^[r.length + 1] (some (⟨some (.inr m), (bit, hit), S⟩ : ReachCfg)) =
      some (⟨reachMoveNext m, (none, hit),
        update (update S (reachMoveSource m) []) (reachMoveTarget m) (r.reverse ++ S (reachMoveTarget m))⟩ : ReachCfg) := by
  induction r generalizing S bit with
  | nil =>
    change reachabilityTM.step (⟨some (.inr m), (bit, hit), S⟩ : ReachCfg) = _
    rw [reach_transfer_empty m S bit hit h]
    have hu : update S (reachMoveSource m) [] = S := by rw [← h, update_eq_self]
    simp only [hu, List.reverse_nil, List.nil_append, update_eq_self]
    rfl
  | cons b r ih =>
    apply reach_run_after (reach_transfer_cons m S bit hit b r h)
    let S' := update (update S (reachMoveSource m) r) (reachMoveTarget m) (b :: S (reachMoveTarget m))
    have hs : S' (reachMoveSource m) = r := by
      simp only [S', update_of_ne (Ne.symm (reach_move_distinct m)), update_self]
    have he := ih S' hs (some b)
    apply he.trans
    have hst : S' (reachMoveTarget m) = b :: S (reachMoveTarget m) := update_self _ _ _
    simp only [hst, List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 2
    funext q
    by_cases h₁ : q = reachMoveSource m
    · subst q
      simp only [update_of_ne (Ne.symm (reach_move_distinct m)), update_self]
    by_cases h₂ : q = reachMoveTarget m
    · subst q
      simp only [update_self]
    simp only [S', update_of_ne h₁, update_of_ne h₂]

private theorem reach_transfer_runs (m : ReachMove) (S : ReachRegister → Word) (hit : Bool) (bit : Option Bool) :
    runReach^[(S (reachMoveSource m)).length + 1] (some (⟨some (.inr m), (bit, hit), S⟩ : ReachCfg)) =
      some (⟨reachMoveNext m, (none, hit),
        update (update S (reachMoveSource m) []) (reachMoveTarget m)
          ((S (reachMoveSource m)).reverse ++ S (reachMoveTarget m))⟩ : ReachCfg) :=
  reach_transfer_storage m S _ rfl hit bit

private theorem reach_clear_storage (src : ReachRegister) (p : ReachControl) (next : ReachMove)
    (hcode : reachProgram (.inl p) = reachClear src p next)
    (r : Word) (S : ReachRegister → Word) (hs : S src = r) (hit : Bool) (bit : Option Bool) :
    runReach^[r.length + 1] (some (⟨some (.inl p), (bit, hit), S⟩ : ReachCfg)) =
      some (⟨some (.inr next), (none, hit), update S src []⟩ : ReachCfg) := by
  induction r generalizing S bit with
  | nil =>
    change some (TM2.stepAux (reachProgram (.inl p)) (bit, hit) S) = _
    simp only [hcode, reachClear, reachPop, TM2.stepAux, hs, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, reachGoto]
  | cons b r ih =>
    apply reach_run_after (b := (⟨some (.inl p), (some b, hit), update S src r⟩ : ReachCfg))
    · change some (TM2.stepAux (reachProgram (.inl p)) (bit, hit) S) = _
      simp only [hcode, reachClear, reachPop, TM2.stepAux, hs, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, reachGoto]
    · simpa only [List.length_cons, update_idem] using ih (update S src r) (update_self _ _ _) (some b)

private theorem reach_read_round_bit (w k : Word) (bit : Option Bool) :
    reachabilityTM.step (reachAt (.inl .readRounds) bit false (true :: w) k [] [] [] []) =
      some (reachAt (.inl .readRounds) (some true) false w (true :: k) [] [] [] []) := by
  change some (TM2.stepAux (reachProgram (.inl .readRounds)) _ _) = _
  simp only [reachProgram, reachPop, reachGoto, reachBit, TM2.stepAux, reachTapes, List.head?_cons,
    List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true, reach_write_wire, reach_write_counter]

private theorem reach_read_round_done (w k : Word) (bit : Option Bool) :
    reachabilityTM.step (reachAt (.inl .readRounds) bit false (false :: w) k [] [] [] []) =
      some (reachAt (.inl .readMask) (some false) false w k [] [] [] []) := by
  change some (TM2.stepAux (reachProgram (.inl .readRounds)) _ _) = _
  simp only [reachProgram, reachPop, reachGoto, reachBit, TM2.stepAux, reachTapes, List.head?_cons,
    List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false, reach_write_wire]

private theorem reach_read_rounds (rounds : ℕ) (w k : Word) (bit : Option Bool) :
    runReach^[rounds + 1] (some (reachAt (.inl .readRounds) bit false
      (List.replicate rounds true ++ false :: w) k [] [] [] [])) =
      some (reachAt (.inl .readMask) (some false) false w (List.replicate rounds true ++ k) [] [] [] []) := by
  induction rounds generalizing k bit with
  | zero => exact reach_read_round_done w k bit
  | succ n ih =>
    apply reach_run_after (reach_read_round_bit _ k bit)
    simpa only [List.replicate_succ', List.append_eq_has_append, List.append_assoc, List.singleton_append] using
      ih (true :: k) (some true)

private theorem reach_read_mask_bit (b : Bool) (w k v : Word) (bit : Option Bool) :
    reachabilityTM.step (reachAt (.inl .readMask) bit false (true :: b :: w) k [] v [] []) =
      some (reachAt (.inl .readMask) (some b) false w k [] (b :: v) [] []) := by
  change some (TM2.stepAux (reachProgram (.inl .readMask)) _ _) = _
  simp only [reachProgram, reachPop, reachGoto, reachBit, TM2.stepAux, reachTapes, List.head?_cons,
    List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true, reach_write_wire, reach_write_mask_reverse]

private theorem reach_read_mask_done (w k v : Word) (bit : Option Bool) :
    reachabilityTM.step (reachAt (.inl .readMask) bit false (false :: w) k [] v [] []) =
      some (reachAt (.inr .loadMask) (some false) false w k [] v [] []) := by
  change some (TM2.stepAux (reachProgram (.inl .readMask)) _ _) = _
  simp only [reachProgram, reachPop, reachGoto, reachBit, TM2.stepAux, reachTapes, List.head?_cons,
    List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false, reach_write_wire]

private theorem reach_read_mask (mask w k v : Word) (bit : Option Bool) :
    runReach^[mask.length + 1]
      (some (reachAt (.inl .readMask) bit false (maskRowWord mask ++ w) k [] v [] [])) =
      some (reachAt (.inr .loadMask) (some false) false w k [] (mask.reverse ++ v) [] []) := by
  induction mask generalizing v bit with
  | nil => exact reach_read_mask_done w k v bit
  | cons b mask ih =>
    apply reach_run_after (reach_read_mask_bit b (maskRowWord mask ++ w) k v bit)
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append] using
      ih (b :: v) (some b)

private theorem reach_start_pass (w k u : Word) (bit : Option Bool) :
    reachabilityTM.step (reachAt (.inl .pass) bit false w (true :: k) u [] [] []) =
      some (reachAt (.inl .scan) (some true) false w k u [] [] []) := by
  change some (TM2.stepAux (reachProgram (.inl .pass)) _ _) = _
  simp only [reachProgram, reachPop, reachGoto, TM2.stepAux, reachTapes, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, reach_write_counter]

private theorem reach_no_pass (w u : Word) (bit : Option Bool) :
    reachabilityTM.step (reachAt (.inl .pass) bit false w [] u [] [] []) =
      some (reachAt (.inl .clearMatrix) none false w [] u [] [] []) := by
  change some (TM2.stepAux (reachProgram (.inl .pass)) _ _) = _
  simp only [reachProgram, reachPop, reachGoto, TM2.stepAux, reachTapes, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, reach_write_counter]

private theorem reach_scan_cell (b c : Bool) (w k u v a o : Word) (cache : Option Bool) (hit : Bool) :
    reachabilityTM.step (reachAt (.inl .scan) cache hit (true :: b :: w) k (c :: u) v a o) =
      some (reachAt (.inl .scan) (some c) (hit || (b && c)) w k u (c :: v) (b :: true :: a) o) := by
  change some (TM2.stepAux reachScan _ _) = _
  simp only [reachScan, reachPop, reachGoto, reachBit, TM2.stepAux, reachTapes, List.head?_cons,
    List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true, reach_write_wire, reach_write_mask,
    reach_write_mask_reverse, reach_write_matrix_reverse]

private theorem reach_scan_row_done (w k u v a o : Word) (cache : Option Bool) (hit : Bool) :
    reachabilityTM.step (reachAt (.inl .scan) cache hit (false :: w) k u v a o) =
      some (reachAt (.inr .resetRow) (some false) false w k u v (false :: a) (hit :: o)) := by
  change some (TM2.stepAux reachScan _ _) = _
  simp only [reachScan, reachPop, reachGoto, reachBit, TM2.stepAux, reachTapes, List.head?_cons,
    List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false,
    reach_write_wire, reach_write_matrix_reverse, reach_write_next_mask]

private theorem reach_scan_matrix_done (k u a o : Word) (cache : Option Bool) :
    reachabilityTM.step (reachAt (.inl .scan) cache false [] k u [] a o) =
      some (reachAt (.inl .clearMask) none false [] k u [] a o) := by
  change some (TM2.stepAux reachScan _ _) = _
  simp only [reachScan, reachPop, reachGoto, TM2.stepAux, reachTapes, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, reach_write_wire]

private theorem reach_scan_row (row mask w k v a o : Word) (cache : Option Bool) (hit : Bool)
    (h : row.length = mask.length) :
    runReach^[row.length + 1]
      (some (reachAt (.inl .scan) cache hit (maskRowWord row ++ w) k mask v a o)) =
      some (reachAt (.inr .resetRow) (some false) false w k [] (mask.reverse ++ v)
        ((maskRowWord row).reverse ++ a) ((hit || maskProduct row mask) :: o)) := by
  induction row generalizing mask cache hit v a with
  | nil =>
    have hm : mask = [] := List.length_eq_zero_iff.mp h.symm
    subst mask
    simp only [maskProduct, maskRowWord, List.flatMap_nil, List.zipWith_nil_left, List.any_nil,
      Bool.or_false, List.reverse_nil, List.reverse_singleton, List.singleton_append, List.nil_append,
      List.length_nil, Nat.zero_add, Function.iterate_one]
    exact reach_scan_row_done w k [] v a o cache hit
  | cons b row ih =>
    cases mask with
    | nil => simp at h
    | cons c mask =>
      apply reach_run_after (reach_scan_cell b c (maskRowWord row ++ w) k mask v a o cache hit)
      have ht : row.length = mask.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using h
      have hRec := ih mask (c :: v) (b :: true :: a) (some c) (hit || (b && c)) ht
      change runReach^[row.length + 1] _ = _
      rw [hRec]
      have hRow : maskRowWord (b :: row) = true :: b :: maskRowWord row := rfl
      simp only [hRow, List.reverse_cons, List.append_assoc, maskProduct,
        List.zipWith_cons_cons, List.any_cons, id_eq, Bool.or_assoc, List.cons_append, List.nil_append]

private theorem reach_matrix_word_length (rows : List Word) (n : ℕ)
    (h : ∀ row ∈ rows, row.length = n) :
    (maskMatrixWord rows).length = rows.length * (2 * n + 1) := by
  induction rows with
  | nil => simp only [maskMatrixWord, List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons row rows ih =>
    have hr := h row List.mem_cons_self
    have ht := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [maskMatrixWord, List.flatMap_cons, List.length_append, List.length_cons, mask_row_word_length, hr]
    change 2 * n + 1 + (maskMatrixWord rows).length = _
    rw [ht, Nat.add_mul, Nat.one_mul, Nat.add_comm (2 * n + 1)]

private theorem reach_all_rows (rows : List Word) (mask k a o : Word) (cache : Option Bool)
    (h : ∀ row ∈ rows, row.length = mask.length) :
    runReach^[(maskMatrixWord rows).length + rows.length + 1]
      (some (reachAt (.inl .scan) cache false (maskMatrixWord rows) k mask [] a o)) =
      some (reachAt (.inl .clearMask) none false [] k mask []
        ((maskMatrixWord rows).reverse ++ a) ((maskStep rows mask).reverse ++ o)) := by
  induction rows generalizing a o cache with
  | nil => exact reach_scan_matrix_done k mask a o cache
  | cons row rows ih =>
    have hr := h row List.mem_cons_self
    have hScan := reach_scan_row row mask (maskMatrixWord rows) k [] a o cache false hr
    rw [List.append_nil, Bool.false_or] at hScan
    have hMask := reach_transfer_runs .resetRow (reachTapes (maskMatrixWord rows) k [] mask.reverse
      ((maskRowWord row).reverse ++ a) (maskProduct row mask :: o)) false (some false)
    simp only [reachMoveSource, reachMoveTarget, reachMoveNext, reachTapes, List.length_reverse,
      List.reverse_reverse, List.append_nil, reach_write_mask_reverse, reach_write_mask] at hMask
    have hRest := ih ((maskRowWord row).reverse ++ a) (maskProduct row mask :: o) none
      (fun r hm => h r (List.mem_cons_of_mem _ hm))
    have hSteps : (maskMatrixWord (row :: rows)).length + (row :: rows).length + 1 =
        ((maskMatrixWord rows).length + rows.length + 1) + (mask.length + 1) + (row.length + 1) := by
      simp only [maskMatrixWord, List.flatMap_cons, List.length_cons, List.length_append,
        mask_row_word_length]
      omega
    rw [hSteps, Function.iterate_add_apply]
    change runReach^[((maskMatrixWord rows).length + rows.length + 1) + (mask.length + 1)]
      (runReach^[row.length + 1]
        (some (reachAt (.inl .scan) cache false (maskRowWord row ++ maskMatrixWord rows) k mask [] a o))) = _
    rw [hScan, Function.iterate_add_apply, hMask, hRest]
    simp only [maskMatrixWord, maskStep, List.flatMap_cons, List.map_cons, List.reverse_cons, List.reverse_append,
      List.append_assoc, List.singleton_append]

private def reachPassCost (rows : List Word) (n : ℕ) : ℕ :=
  2 * (maskMatrixWord rows).length + 3 * n + 5

private theorem reach_rectangular_pass (rows : List Word) (mask k : Word)
    (h : ∀ row ∈ rows, row.length = mask.length) :
    runReach^[2 * (maskMatrixWord rows).length + 2 * rows.length + mask.length + 5]
      (some (reachAt (.inl .pass) none false (maskMatrixWord rows) (true :: k) mask [] [] [])) =
      some (reachAt (.inl .pass) none false (maskMatrixWord rows) k (maskStep rows mask) [] [] []) := by
  let matrix := maskMatrixWord rows
  let result := maskStep rows mask
  have hm : result.length = rows.length := List.length_map _
  have h₁ := reach_start_pass matrix k mask none
  have h₂ := reach_all_rows rows mask k [] [] (some true) h
  rw [List.append_nil, List.append_nil] at h₂
  have h₃ := reach_clear_storage .mask .clearMask .nextMask rfl mask
    (reachTapes [] k mask [] matrix.reverse result.reverse) rfl false none
  simp only [reach_write_mask] at h₃
  have h₄ := reach_transfer_runs .nextMask (reachTapes [] k [] [] matrix.reverse result.reverse) false none
  simp only [reachMoveSource, reachMoveTarget, reachMoveNext, reachTapes, List.length_reverse, hm,
    List.reverse_reverse, List.append_nil, reach_write_next_mask, reach_write_mask] at h₄
  have h₅ := reach_transfer_runs .resetMatrix (reachTapes [] k result [] matrix.reverse []) false none
  simp only [reachMoveSource, reachMoveTarget, reachMoveNext, reachTapes, List.length_reverse,
    List.reverse_reverse, List.append_nil, reach_write_matrix_reverse, reach_write_wire] at h₅
  have hCost : 2 * (maskMatrixWord rows).length + 2 * rows.length + mask.length + 5 =
      matrix.length + 1 + (rows.length + 1) + (mask.length + 1) + (matrix.length + rows.length + 1) + 1 := by
    change 2 * matrix.length + 2 * rows.length + mask.length + 5 = _
    omega
  rw [hCost]
  apply reach_run_after h₁
  rw [Function.iterate_add_apply, h₂, Function.iterate_add_apply, h₃, Function.iterate_add_apply, h₄]
  exact h₅

private theorem reach_one_pass (rows : List Word) (mask k : Word)
    (hsq : rows.length = mask.length) (h : ∀ row ∈ rows, row.length = mask.length) :
    runReach^[reachPassCost rows mask.length]
      (some (reachAt (.inl .pass) none false (maskMatrixWord rows) (true :: k) mask [] [] [])) =
      some (reachAt (.inl .pass) none false (maskMatrixWord rows) k (maskStep rows mask) [] [] []) := by
  have hCost : reachPassCost rows mask.length =
      2 * (maskMatrixWord rows).length + 2 * rows.length + mask.length + 5 := by
    unfold reachPassCost
    omega
  rw [hCost]
  exact reach_rectangular_pass rows mask k h

private theorem reach_passes (rows : List Word) (rounds : ℕ) (mask : Word)
    (hsq : rows.length = mask.length) (h : ∀ row ∈ rows, row.length = mask.length) :
    runReach^[rounds * reachPassCost rows mask.length]
      (some (reachAt (.inl .pass) none false (maskMatrixWord rows) (List.replicate rounds true) mask [] [] [])) =
      some (reachAt (.inl .pass) none false (maskMatrixWord rows) [] ((maskStep rows)^[rounds] mask) [] [] []) := by
  induction rounds generalizing mask with
  | zero => simp only [Nat.zero_mul, Function.iterate_zero, id_eq, List.replicate_zero]
  | succ rounds ih =>
    have hm : (maskStep rows mask).length = mask.length := (List.length_map _).trans hsq
    have h₁ := reach_one_pass rows mask (List.replicate rounds true) hsq h
    have h₂ := ih (maskStep rows mask) (hsq.trans hm.symm) (fun row hr => (h row hr).trans hm.symm)
    rw [hm] at h₂
    rw [Nat.succ_mul, Function.iterate_succ_apply, Function.iterate_add_apply]
    change runReach^[rounds * reachPassCost rows mask.length]
      (runReach^[reachPassCost rows mask.length]
        (some (reachAt (.inl .pass) none false (maskMatrixWord rows)
          (true :: List.replicate rounds true) mask [] [] []))) = _
    rw [h₁]
    exact h₂

private theorem reach_result_length (rows : List Word) (mask : Word) (rounds : ℕ)
    (h : rows.length = mask.length) : ((maskStep rows)^[rounds] mask).length = mask.length := by
  cases rounds with
  | zero => rfl
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact (List.length_map _).trans h

private theorem reach_prepare (rows : List Word) (rounds : ℕ) (mask : Word) :
    runReach^[mask.length + 1 + (mask.length + 1) + (rounds + 1)]
      (some (initList reachabilityTM (reachabilityWord rounds rows mask))) =
      some (reachAt (.inl .pass) none false (maskMatrixWord rows) (List.replicate rounds true) mask [] [] []) := by
  let matrix := maskMatrixWord rows
  let counter := List.replicate rounds true
  have hi : initList reachabilityTM (reachabilityWord rounds rows mask) =
      reachAt (.inl .readRounds) none false (reachabilityWord rounds rows mask) [] [] [] [] [] := by
    have hs : (initList reachabilityTM (reachabilityWord rounds rows mask)).stk =
        reachTapes (reachabilityWord rounds rows mask) [] [] [] [] [] := by
      funext k
      cases k <;> rfl
    exact congrArg (fun S => (⟨some (.inl .readRounds), (none, false), S⟩ : ReachCfg)) hs
  have h₁ := reach_read_rounds rounds (maskRowWord mask ++ matrix) [] none
  rw [List.append_nil] at h₁
  have h₂ := reach_read_mask mask matrix counter [] (some false)
  rw [List.append_nil] at h₂
  have h₃ := reach_transfer_runs .loadMask (reachTapes matrix counter [] mask.reverse [] []) false (some false)
  simp only [reachMoveSource, reachMoveTarget, reachMoveNext, reachTapes, List.length_reverse,
    List.reverse_reverse, List.append_nil, reach_write_mask_reverse, reach_write_mask] at h₃
  rw [hi, Function.iterate_add_apply]
  change runReach^[mask.length + 1 + (mask.length + 1)]
    (runReach^[rounds + 1] (some (reachAt (.inl .readRounds) none false
      (List.replicate rounds true ++ false :: (maskRowWord mask ++ matrix)) [] [] [] [] []))) = _
  rw [h₁, Function.iterate_add_apply, h₂]
  exact h₃

private theorem reach_finish (matrix result : Word) :
    runReach^[result.length + 1 + (result.length + 1) + (matrix.length + 1) + 1]
      (some (reachAt (.inl .pass) none false matrix [] result [] [] [])) =
      some (haltList reachabilityTM result) := by
  apply reach_run_after (reach_no_pass matrix result none)
  have h₁ := reach_clear_storage .wire .clearMatrix .reverseOutput rfl matrix
    (reachTapes matrix [] result [] [] []) rfl false none
  simp only [reach_write_wire] at h₁
  have h₂ := reach_transfer_runs .reverseOutput (reachTapes [] [] result [] [] []) false none
  simp only [reachMoveSource, reachMoveTarget, reachMoveNext, reachTapes,
    List.append_nil, reach_write_mask_reverse, reach_write_mask] at h₂
  have h₃ := reach_transfer_runs .output (reachTapes [] [] [] result.reverse [] []) false none
  simp only [reachMoveSource, reachMoveTarget, reachMoveNext, reachTapes, List.length_reverse,
    List.reverse_reverse, List.append_nil, reach_write_mask_reverse, reach_write_wire] at h₃
  have hs : (haltList reachabilityTM result).stk = reachTapes result [] [] [] [] [] := by
    funext k
    cases k <;> rfl
  have he : (⟨none, (none, false), reachTapes result [] [] [] [] []⟩ : ReachCfg) =
      haltList reachabilityTM result :=
    congrArg (fun S => (⟨none, (none, false), S⟩ : ReachCfg)) hs.symm
  rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂, h₃, he]

private noncomputable def reachabilityMachine : PolyMachine where
  tm := reachabilityTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 5 * Polynomial.X ^ 2 + Polynomial.C 11 * Polynomial.X + Polynomial.C 7

/-- Starting from the supplied mask, the machine takes the requested number
of Boolean matrix steps. The time bound covers all passes and stack transfers. -/
private theorem reachability_machine_computes (rows : List Word) (rounds : ℕ) (mask : Word)
    (hsq : rows.length = mask.length) (h : ∀ row ∈ rows, row.length = mask.length) :
    reachabilityMachine.computes (reachabilityWord rounds rows mask) ((maskStep rows)^[rounds] mask) := by
  let matrix := maskMatrixWord rows
  let result := (maskStep rows)^[rounds] mask
  let steps := result.length + 1 + (result.length + 1) + (matrix.length + 1) + 1 +
    rounds * reachPassCost rows mask.length + (mask.length + 1 + (mask.length + 1) + (rounds + 1))
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have h₁ := reach_prepare rows rounds mask
    have h₂ := reach_passes rows rounds mask hsq h
    have h₃ := reach_finish matrix result
    change runReach^[steps]
      (some (initList reachabilityTM ((reachabilityWord rounds rows mask).map (Equiv.refl Bool).symm))) =
        some (haltList reachabilityTM (result.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    dsimp only [steps]
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂]
    exact h₃
  · let l := (reachabilityWord rounds rows mask).length
    have hl : l = rounds + 1 + (2 * mask.length + 1 + matrix.length) := by
      simp only [l, reachabilityWord, matrix, List.length_append, List.length_cons,
        List.length_replicate, mask_row_word_length]
      omega
    have hm : mask.length ≤ l := by omega
    have hr : rounds ≤ l := by omega
    have hmat : matrix.length ≤ l := by omega
    have hloop : rounds * reachPassCost rows mask.length ≤ l * (5 * l + 5) := by
      apply Nat.mul_le_mul hr
      change 2 * matrix.length + 3 * mask.length + 5 ≤ _
      omega
    have hproduct : l * (5 * l + 5) = 5 * l ^ 2 + 5 * l := by ring
    rw [hproduct] at hloop
    have hlen : result.length = mask.length := reach_result_length rows mask rounds hsq
    simp only [reachabilityMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    change steps ≤ 5 * l ^ 2 + 11 * l + 7
    dsimp only [steps]
    omega

/-- One pass also works on a rectangular matrix. Later passes only require
a square matrix because the output of each pass is used as the next mask. -/
private theorem reachability_machine_computes_rectangular (rows : List Word) (mask : Word)
    (h : ∀ row ∈ rows, row.length = mask.length) :
    reachabilityMachine.computes (reachabilityWord 1 rows mask) (maskStep rows mask) := by
  let matrix := maskMatrixWord rows
  let result := maskStep rows mask
  let pass := 2 * matrix.length + 2 * rows.length + mask.length + 5
  let steps := result.length + 1 + (result.length + 1) + (matrix.length + 1) + 1 +
    pass + (mask.length + 1 + (mask.length + 1) + (1 + 1))
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have h₁ := reach_prepare rows 1 mask
    have h₂ : runReach^[pass]
        (some (reachAt (.inl .pass) none false (maskMatrixWord rows) (List.replicate 1 true) mask [] [] [])) =
        some (reachAt (.inl .pass) none false (maskMatrixWord rows) [] result [] [] []) :=
      reach_rectangular_pass rows mask [] h
    have h₃ := reach_finish matrix result
    change runReach^[steps]
      (some (initList reachabilityTM ((reachabilityWord 1 rows mask).map (Equiv.refl Bool).symm))) =
        some (haltList reachabilityTM (result.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    dsimp only [steps]
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply, h₂]
    exact h₃
  · let l := (reachabilityWord 1 rows mask).length
    have hl : l = matrix.length + 2 * mask.length + 3 := by
      simp only [l, reachabilityWord, matrix, List.length_append, List.length_cons,
        List.length_replicate, mask_row_word_length]
      omega
    have hRows : rows.length ≤ matrix.length := by
      change rows.length ≤ (maskMatrixWord rows).length
      rw [reach_matrix_word_length rows _ h]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hResult : result.length = rows.length := List.length_map _
    have hnon := Nat.zero_le (5 * l ^ 2)
    simp only [reachabilityMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    change steps ≤ 5 * l ^ 2 + 11 * l + 7
    dsimp only [steps, pass]
    omega

private def adjacencyRows {n : ℕ} (adjacent : Fin n → Fin n → Bool) : List Word :=
  List.ofFn fun v => List.ofFn (adjacent v)

private def vertexMask {n : ℕ} (U : Finset (Fin n)) : Word :=
  List.ofFn fun v : Fin n => decide (v ∈ U)

private theorem mask_product_of_fn_true {n : ℕ} (a b : Fin n → Bool) :
    maskProduct (List.ofFn a) (List.ofFn b) = true ↔ ∃ v, a v = true ∧ b v = true := by
  have he : List.zipWith (· && ·) (List.ofFn a) (List.ofFn b) = List.ofFn (fun v => a v && b v) := by
    apply List.ext_getElem
    · simp only [List.length_zipWith, List.length_ofFn, min_self]
    · intro i hi hj
      simp only [List.getElem_zipWith, List.getElem_ofFn]
  rw [maskProduct, he, List.any_eq_true]
  simp only [id_eq, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨i, by simpa only [Bool.and_eq_true] using h⟩
  · rintro ⟨i, ha, hb⟩
    exact ⟨true, ⟨i, by simp only [ha, hb, Bool.and_self]⟩, rfl⟩

private theorem mask_step_of_adjacency {n : ℕ} (adjacent : Fin n → Fin n → Bool)
    (A B : Finset (Fin n)) (h : ∀ v, (∃ w, adjacent v w = true ∧ w ∈ A) ↔ v ∈ B) :
    maskStep (adjacencyRows adjacent) (vertexMask A) = vertexMask B := by
  simp only [maskStep, adjacencyRows, List.map_ofFn, vertexMask, Function.comp_def]
  apply congrArg List.ofFn
  funext v
  apply Bool.eq_iff_iff.mpr
  rw [mask_product_of_fn_true]
  simpa only [decide_eq_true_eq] using h v

private theorem adjacency_mask_iterations {n : ℕ} (adjacent : Fin n → Fin n → Bool)
    (grow : Finset (Fin n) → Finset (Fin n))
    (h : ∀ A v, (∃ w, adjacent v w = true ∧ w ∈ A) ↔ v ∈ grow A)
    (A : Finset (Fin n)) (rounds : ℕ) :
    (maskStep (adjacencyRows adjacent))^[rounds] (vertexMask A) = vertexMask (grow^[rounds] A) := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, mask_step_of_adjacency _ _ _ (h _)]

private theorem adjacency_reachability_computes {n : ℕ} (adjacent : Fin n → Fin n → Bool)
    (grow : Finset (Fin n) → Finset (Fin n))
    (h : ∀ A v, (∃ w, adjacent v w = true ∧ w ∈ A) ↔ v ∈ grow A)
    (A : Finset (Fin n)) (rounds : ℕ) :
    reachabilityMachine.computes (reachabilityWord rounds (adjacencyRows adjacent) (vertexMask A))
      (vertexMask (grow^[rounds] A)) := by
  rw [← adjacency_mask_iterations adjacent grow h A rounds]
  apply reachability_machine_computes
  · exact List.length_ofFn.trans List.length_ofFn.symm
  · intro row hr
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    exact List.length_ofFn.trans List.length_ofFn.symm

private theorem adjacency_reachability_word_length {n : ℕ} (adjacent : Fin n → Fin n → Bool)
    (A : Finset (Fin n)) :
    (reachabilityWord n (adjacencyRows adjacent) (vertexMask A)).length = 2 * n ^ 2 + 4 * n + 2 := by
  let rows := adjacencyRows adjacent
  have hRows : ∀ row ∈ rows, row.length = n := by
    intro row hr
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    exact List.length_ofFn
  have hN : rows.length = n := List.length_ofFn
  change (reachabilityWord n rows (vertexMask A)).length = _
  simp only [reachabilityWord, List.length_append, List.length_cons, List.length_replicate, mask_row_word_length,
    vertexMask, List.length_ofFn, reach_matrix_word_length _ n hRows, hN]
  ring

private theorem mask_matrix_row_count_le (rows : List Word) : rows.length ≤ (maskMatrixWord rows).length := by
  induction rows with
  | nil => exact le_rfl
  | cons row rows ih =>
    change rows.length + 1 ≤ (maskRowWord row ++ maskMatrixWord rows).length
    rw [List.length_append, mask_row_word_length]
    omega

end BoundedWeights.ExactLP
