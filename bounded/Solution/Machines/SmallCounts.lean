module

public import Model
import Solution.Machines.BitFolds

/-! Count at most two selected entries. -/

public section
set_option autoImplicit false

namespace BoundedWeights

private def incrementIf (n : Fin 3) (b : Bool) : Fin 3 := ⟨min 2 (n.val + b.toNat),by omega⟩

noncomputable def Machine.fewerThanTwo : Machine := Machine.foldBits incrementIf (fun n => decide (n.val < 2)) 0

theorem Machine.runs_fewerThanTwo (w : Word) :
    Machine.fewerThanTwo.runs w [decide (w.countP id < 2)] := by
  have h (w : Word) (n : Fin 3) : (w.foldl incrementIf n).val = min 2 (n.val + w.countP id) := by
    induction w generalizing n with
    | nil => simp; omega
    | cons b w ih =>
      rw [List.foldl_cons,ih]
      cases b <;> simp [incrementIf,id_eq] <;> omega
  have hRun := Machine.runs_foldBits incrementIf (fun n => decide (n.val < 2)) 0 w
  have he : (w.foldl incrementIf 0).val < 2 ↔ w.countP id < 2 := by rw [h]; simp
  simpa only [Machine.fewerThanTwo,he] using hRun

end BoundedWeights
