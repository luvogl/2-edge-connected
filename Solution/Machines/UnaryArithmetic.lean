module

public import Solution.Machines.IndexedBatches
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms

/-! Generate repeated words and products of unary counters. -/

public section
set_option autoImplicit false

namespace BoundedWeights

noncomputable def Machine.repeatWord : Machine := Machine.indexedBatch Machine.takeFramePayload

theorem Machine.runs_repeatWord (n : ℕ) (w : Word) :
    Machine.repeatWord.runs (frameWord (List.replicate n true) w) (List.replicate n w).flatten := by
  have h := Machine.runs_indexedBatch Machine.takeFramePayload n w (fun _ => w)
    (fun i => Machine.runs_takeFramePayload (List.replicate i.val true) w)
  have hConst : List.ofFn (fun _ : Fin n => w) = List.replicate n w := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  rwa [hConst] at h

lemma flatMap_replicate_length (w : Word) (p : ℕ) (b : Bool) :
    w.flatMap (fun _ => List.replicate p b) = List.replicate (w.length*p) b := by
  induction w with
  | nil => simp
  | cons c w ih =>
    simp only [List.flatMap_cons,ih,List.replicate_append_replicate,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm]

lemma flatten_replicate_bits (m n : ℕ) (b : Bool) :
    (List.replicate m (List.replicate n b)).flatten = List.replicate (m*n) b := by
  simpa only [List.flatMap_replicate,List.length_replicate] using flatMap_replicate_length (List.replicate m true) n b

theorem Machine.runs_multiplyUnary (m n : ℕ) :
    Machine.repeatWord.runs (frameWord (List.replicate m true) (List.replicate n true)) (List.replicate (m*n) true) := by
  rw [← flatten_replicate_bits]
  exact Machine.runs_repeatWord m _

noncomputable def Machine.unaryLengthAffine (p q : ℕ) : Machine :=
  Machine.mapWord (fun _ => List.replicate p true) (List.replicate q true)

theorem Machine.runs_unaryLengthAffine (p q : ℕ) (w : Word) :
    (Machine.unaryLengthAffine p q).runs w (List.replicate (w.length*p+q) true) := by
  simpa only [Machine.unaryLengthAffine,flatMap_replicate_length,List.replicate_append_replicate] using
    Machine.runs_mapWord (fun _ => List.replicate p true) (List.replicate q true) w

end BoundedWeights
