module

public import Solution.Machines.QueryFields
import Solution.Machines.BinaryDivision
import Solution.Machines.BinaryFields
import Solution.Machines.BinaryValues
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.GraphHeader
import Solution.Machines.MaskRanks
import Solution.Machines.WordTransforms

/-! Typed natural-number operations used by the path decomposition. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.WordQuery

variable {A : Type} {input : A → Word}

def unaryCountMask {n : A → ℕ} {mask : (a : A) → Finset (Fin (n a))}
    (q : WordQuery input (fun a => setWord (mask a))) : WordQuery input (fun a => List.replicate (mask a).card true) :=
  let count := q.mapOutput Machine.unaryMaskCount fun a => by
    simpa only [setWord_countP] using Machine.runs_unaryMaskCount (setWord (mask a))
  count.mapOutput Machine.takeUnaryPrefix fun a => by
    simpa only [List.singleton_append] using Machine.runs_takeUnaryPrefix (mask a).card []

def unaryAdd {m n : A → ℕ}
    (a : WordQuery input (fun x => List.replicate (m x) true))
    (b : WordQuery input (fun x => List.replicate (n x) true)) :
    WordQuery input (fun x => List.replicate (m x+n x) true) :=
  (a.append b).castOutput fun _ => List.replicate_append_replicate

def unaryPred {n : A → ℕ} (q : WordQuery input (fun a => List.replicate (n a) true)) :
    WordQuery input (fun a => List.replicate (n a-1) true) :=
  let safe := q.append (WordQuery.const input [false,false])
  safe.mapOutput (Machine.dropBit.compose Machine.takeUnaryPrefix) fun a => by
    cases h : n a with
    | zero =>
      simpa only [h,List.replicate_zero,List.nil_append,Nat.zero_sub] using
        Machine.runs_compose _ _ _ _ _ (Machine.runs_dropBit false [false]) (Machine.runs_takeUnaryPrefix 0 [])
    | succ k =>
      simpa only [h,Nat.succ_sub_one,List.replicate_succ,List.cons_append,List.singleton_append] using
        Machine.runs_compose _ _ _ _ _ (Machine.runs_dropBit true (List.replicate k true ++ [false,false]))
          (Machine.runs_takeUnaryPrefix k [false])

private def natDigits {f : A → ℕ} (q : WordQuery input (fun a => natWord (f a))) :
    WordQuery input (fun a => Computability.encodeNat (f a)) :=
  q.mapOutput Machine.dropUnaryPrefix fun a => by
    simpa only [natWord,List.singleton_append,List.append_assoc] using
      Machine.runs_dropUnaryPrefix (Computability.encodeNat (f a)).length (Computability.encodeNat (f a))

def dividesConst {f : A → ℕ} (q : WordQuery input (fun a => natWord (f a))) (t : ℕ) (ht : 0 < t) :
    WordQuery input (fun a => [decide (f a % t = 0)]) :=
  let div := (q.natDigits.pair (WordQuery.const input (Computability.encodeNat t))).mapOutput Machine.divideBinary
    fun a => by
      have h := Machine.runs_divideBinary (Computability.encodeNat (f a)) (Computability.encodeNat t)
        (by rwa [binaryValue_encode])
      simpa only [binaryValue_encode] using h
  let width := div.right.mapOutput (Machine.mapWord (fun _ => [true]) []) fun a => by
    simpa only [← List.map_eq_flatMap,List.map_const',List.append_nil] using
      Machine.runs_mapWord (fun _ => [true]) [] (Computability.encodeNat (f a % t))
  let positive := width.mapOutput Machine.anyBit fun a =>
    Machine.runs_anyBit (List.replicate (Computability.encodeNat (f a % t)).length true)
  positive.notBit.castOutput fun a => by
    cases f a % t with
    | zero => rfl
    | succ k =>
      have hn : Computability.encodeNat (k+1) ≠ [] := by
        intro h'
        have hp := binaryValue_encode (k+1)
        rw [h'] at hp
        simp only [binaryValue] at hp
        omega
      obtain ⟨b,bs,hList⟩ := List.exists_cons_of_ne_nil hn
      simp only [hList,List.length_cons,List.replicate_succ,List.any_cons,
        id_eq,Bool.true_or,Bool.not_true,Nat.succ_ne_zero,decide_false]

def minNat {p r : A → ℕ}
    (q : WordQuery input (fun a => natWord (p a))) (s : WordQuery input (fun a => natWord (r a))) :
    WordQuery input (fun a => natWord (min (p a) (r a))) :=
  ((q.compareNat s).choose q s).castOutput fun a => by
    by_cases h : p a < r a
    · simp only [decide_eq_true h,ite_true,min_eq_left h.le]
    · simp only [decide_eq_false h,Bool.false_eq_true,ite_false,min_eq_right (le_of_not_gt h)]

end BoundedWeights.WordQuery
