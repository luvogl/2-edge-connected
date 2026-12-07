module

public import Solution.Optimization.RationalArithmetic
public import Solution.Machines.QueryFields
public import Solution.Optimization.MaskedSum
import Solution.Machines.RationalComparison
import Solution.Machines.Composition
import Solution.Machines.UnaryLookups

/-! Typed word queries for the shared rational encoding. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights.WordQuery

variable {A : Type} {input : A → Word} {p q : A → ℚ}

def addRat (a : WordQuery input (fun x => ratWord (p x))) (b : WordQuery input (fun x => ratWord (q x))) :
    WordQuery input (fun x => ratWord (p x + q x)) :=
  (a.pair b).mapOutput Machine.addRat fun x => Machine.runs_addRat (p x) (q x)

def subRat (a : WordQuery input (fun x => ratWord (p x))) (b : WordQuery input (fun x => ratWord (q x))) :
    WordQuery input (fun x => ratWord (p x - q x)) :=
  (a.pair b).mapOutput Machine.subtractRat fun x => Machine.runs_subtractRat (p x) (q x)

def mulRat (a : WordQuery input (fun x => ratWord (p x))) (b : WordQuery input (fun x => ratWord (q x))) :
    WordQuery input (fun x => ratWord (p x * q x)) :=
  (a.pair b).mapOutput Machine.multiplyRat fun x => Machine.runs_multiplyRat (p x) (q x)

def lessRat (a : WordQuery input (fun x => ratWord (p x))) (b : WordQuery input (fun x => ratWord (q x))) :
    WordQuery input (fun x => [decide (p x < q x)]) :=
  (a.append b).mapOutput Machine.lessRat fun x => Machine.runs_lessRat (p x) (q x)

def ratNaturals {n : A → ℕ} (a : WordQuery input (fun x => natWord (n x))) :
    WordQuery input (fun x => ratWord (n x : ℚ)) :=
  ((WordQuery.const input [false]).append (a.append (WordQuery.const input (natWord 1)))).castOutput fun x => by
    simp [ratWord,Rat.num_natCast,Rat.den_natCast]

def ratAt {n : A → ℕ} {i : (a : A) → Fin (n a)} {values : (a : A) → Fin (n a) → ℚ}
    (idx : WordQuery input (fun a => List.replicate (i a).val true))
    (table : WordQuery input (fun a => (List.ofFn (values a)).flatMap ratWord)) :
    WordQuery input (fun a => ratWord (values a (i a))) :=
  (idx.pair table).mapOutput Machine.ratWordAt fun a => by
    have h := Machine.runs_ratWordAt (List.ofFn (values a)) [] (i a).val (by simp)
    simpa only [List.append_nil,List.getElem_ofFn,Fin.eta] using h

def sumOn {n : A → ℕ} {S : (a : A) → Finset (Fin (n a))} {p : (a : A) → Fin (n a) → ℚ}
    (mask : WordQuery input (fun a => setWord (S a))) (values : WordQuery input (fun a => vectorWord (p a))) :
    WordQuery input (fun a => ratWord (∑ i ∈ S a, p a i)) :=
  (mask.pair values).mapOutput Machine.maskedSum fun a => Machine.runs_maskedSum (S a) (p a)

set_option maxHeartbeats 900000 in
def maskRatVector {n : A → ℕ} {S : (a : A) → Finset (Fin (n a))} {p : (a : A) → Fin (n a) → ℚ}
    (width : WordQuery input (fun a => List.replicate (n a) true))
    (mask : WordQuery input (fun a => setWord (S a))) (values : WordQuery input (fun a => vectorWord (p a))) :
    WordQuery input (fun a => vectorWord (fun i => if i ∈ S a then p a i else 0)) :=
  let dataWord (a : A) := frameWord (setWord (S a)) (vectorWord (p a))
  let job (x : (a : A) × Fin (n a)) := frameWord (List.replicate x.2.val true) (dataWord x.1)
  let fields := WordQuery.id job
  let term := ((fields.left.maskBit fields.right.left).choose (fields.left.ratAt fields.right.right)
    (WordQuery.const job (ratWord 0))).castOutput (right := fun x => ratWord (if x.2 ∈ S x.1 then p x.1 x.2 else 0))
      fun x => by by_cases h : x.2 ∈ S x.1 <;> simp [h]
  let batch := width.pair (mask.pair values)
  ⟨batch.machine.compose (Machine.indexedBatch term.machine),fun a => by
    have h := Machine.runs_indexedBatch term.machine (n a) (dataWord a)
      (fun i => ratWord (if i ∈ S a then p a i else 0)) (fun i => term.runs ⟨a,i⟩)
    have hOut : (List.ofFn fun i : Fin (n a) => ratWord (if i ∈ S a then p a i else 0)).flatten =
        vectorWord (fun i => if i ∈ S a then p a i else 0) := by
      simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]
    rw [hOut] at h
    exact Machine.runs_compose _ _ _ _ _ (batch.runs a) h⟩

def vectorDot {n : A → ℕ} {p q : (a : A) → Fin (n a) → ℚ}
    (width : WordQuery input (fun a => List.replicate (n a) true))
    (left : WordQuery input (fun a => vectorWord (p a))) (right : WordQuery input (fun a => vectorWord (q a))) :
    WordQuery input (fun a => ratWord (∑ i, p a i * q a i)) :=
  (width.pair (left.pair right)).mapOutput Machine.dotRat fun a => by
    simpa only [vectorWord,lpDot_ofFn] using Machine.runs_dotRat (p a) (q a)

end BoundedWeights.WordQuery
