module

public import Model
import Solution.Machines.Conditional
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.NaturalComparison
import Solution.Machines.WordTransforms

/-! Select a machine branch using a key from a fixed finite domain. -/

public section
set_option autoImplicit false

namespace BoundedWeights

noncomputable def Machine.constantWord (output : Word) : Machine :=
  Machine.mapWord (fun _ => []) output

theorem Machine.runs_constantWord (input output : Word) :
    (Machine.constantWord output).runs input output := by
  have h := Machine.runs_mapWord (fun _ => []) output input
  rwa [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at h

private noncomputable def dispatchOn {n : ℕ} (key : Machine) (branch : Fin n → Machine) : List (Fin n) → Machine
  | [] => Machine.constantWord []
  | a::tail => ((key.pairOutput (Machine.constantWord (natWord a.val))).compose Machine.equalNat).chooseQuery
      (branch a) (dispatchOn key branch tail)

private lemma runs_dispatchOn {n : ℕ} (key : Machine) (branch : Fin n → Machine)
    {input output : Word} {i : Fin n} (hKey : key.runs input (natWord i.val)) (hBranch : (branch i).runs input output)
    (indices : List (Fin n)) (h : i ∈ indices) : (dispatchOn key branch indices).runs input output := by
  induction indices with
  | nil => simp at h
  | cons a tail ih =>
    have ht := Machine.runs_compose _ _ _ _ _
      (Machine.runs_pairOutput _ _ input _ _ hKey (Machine.runs_constantWord input (natWord a.val)))
      (Machine.runs_equalNat i.val a.val)
    simp only [Fin.val_inj] at ht
    exact Machine.runs_chooseQuery _ _ _ ht
      (fun he => by simpa only [of_decide_eq_true he] using hBranch)
      (fun he => ih ((List.mem_cons.mp h).resolve_left (of_decide_eq_false he)))

/-- Dispatch using a natural number bounded by a parameter fixed when the machine is built. -/
noncomputable def Machine.finiteDispatch {n : ℕ} (key : Machine) (branch : Fin n → Machine) : Machine :=
  dispatchOn key branch (List.finRange n)

theorem Machine.runs_finiteDispatch {n : ℕ} (key : Machine) (branch : Fin n → Machine)
    {input output : Word} (i : Fin n) (hKey : key.runs input (natWord i.val)) (hBranch : (branch i).runs input output) :
    (Machine.finiteDispatch key branch).runs input output :=
  runs_dispatchOn key branch hKey hBranch _ (List.mem_finRange i)

end BoundedWeights
