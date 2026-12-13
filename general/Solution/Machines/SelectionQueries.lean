module

public import Solution.Graph.ShoreMaskEncoding
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.Conditional
import Solution.Machines.Composition
import Solution.Machines.GraphHeader
import Solution.Machines.CountedWords
import Solution.Machines.IndexedChoice
import Solution.Machines.MaskRanks
import Mathlib.Tactic

/-! Read the first passing record with a default, reverse a bounded unary index, and list the labels of a mask. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.WordQuery

variable {T : Type} {input dataWord : T → Word} {n : T → ℕ}

def firstOr {p : (x : T) → Fin (n x) → Bool} {v : (x : T) → Fin (n x) → Word} {fallback : T → Word}
    (q : WordQuery input (fun x => frameWord (List.replicate (n x) true) (dataWord x)))
    (test : WordQuery (fun x : (a : T) × Fin (n a) => frameWord (List.replicate x.2.val true) (dataWord x.1)) (fun x => [p x.1 x.2]))
    (row : WordQuery (fun x : (a : T) × Fin (n a) => frameWord (List.replicate x.2.val true) (dataWord x.1)) (fun x => v x.1 x.2))
    (empty : WordQuery input fallback) : WordQuery input
    (fun x => ((List.finRange (n x)).find? (p x)).elim (fallback x) (v x)) := by
  let existsTest := q.checkExists (p := fun x j => p x j = true) (test.castOutput (fun x => by simp))
  refine ⟨existsTest.machine.chooseQuery (q.machine.compose (Machine.indexedFirst test.machine row.machine)) empty.machine,fun x => ?_⟩
  apply Machine.runs_chooseQuery _ _ _ (existsTest.runs x)
  · intro yes
    cases he : (List.finRange (n x)).find? (p x) with
    | none =>
      obtain ⟨j,hj⟩ := of_decide_eq_true yes
      exact (List.find?_eq_none.mp he j (List.mem_finRange j) hj).elim
    | some j =>
      exact Machine.runs_compose _ _ _ _ _ (q.runs x)
        (Machine.runs_indexedFirst test.machine row.machine _ _ (p x) (v x) j (fun k => test.runs ⟨x,k⟩) (fun k _ => row.runs ⟨x,k⟩) he)
  · intro no
    have he : (List.finRange (n x)).find? (p x) = none := List.find?_eq_none.mpr
      (fun j _ hj => of_decide_eq_false no ⟨j,hj⟩)
    rw [he]
    exact empty.runs x

def reverseTicks {v : (x : T) → Fin (n x)} (q : WordQuery input (fun x => List.replicate (n x) true))
    (idx : WordQuery input (fun x => List.replicate (v x).val true)) : WordQuery input (fun x => List.replicate (v x).rev.val true) :=
  (idx.nextTicks.pair q).mapOutput Machine.dropCountedPrefix fun x => by
    have he : List.replicate ((v x).val+1) true ++ List.replicate (v x).rev.val true = List.replicate (n x) true := by
      rw [List.replicate_append_replicate,Fin.val_rev,Nat.add_sub_of_le (Nat.succ_le_of_lt (v x).isLt)]
    simpa only [List.length_replicate,he] using
      Machine.runs_dropCountedPrefix (List.replicate ((v x).val+1) true) (List.replicate (v x).rev.val true)

def maskTicks {S : (x : T) → Finset (Fin (n x))} (q : WordQuery input (fun x => setWord (S x))) :
    WordQuery input (fun x => List.replicate (S x).card true) :=
  (q.mapOutput Machine.unaryMaskCount (fun x => by simpa only [setWord_countP] using Machine.runs_unaryMaskCount (setWord (S x)))).mapOutput
    Machine.takeUnaryPrefix (fun x => by simpa only [List.append_nil] using Machine.runs_takeUnaryPrefix (S x).card [])

private def maskIndexWord (n : ℕ) (S : Finset (Fin n)) (v : Fin n) : Word := frameWord (List.replicate v.val true) (setWord S)

private def emitMaskIndex : WordQuery (fun z : (a : (n : ℕ) × Finset (Fin n)) × Fin a.1 => maskIndexWord z.1.1 z.1.2 z.2)
    (fun z => if z.2 ∈ z.1.2 then natWord z.2.val else []) :=
  let input (z : (a : (n : ℕ) × Finset (Fin n)) × Fin a.1) := maskIndexWord z.1.1 z.1.2 z.2
  let raw := WordQuery.id input
  ((raw.left.maskBit (i := fun z => z.2) raw.right).choose raw.left.natValue (WordQuery.const input [])).castOutput
    (fun z => by simp only [decide_eq_true_eq])

def maskCoords {S : (x : T) → Finset (Fin (n x))} (q : WordQuery input (fun x => setWord (S x))) :
    WordQuery input (fun x => ((S x).sort (· ≤ ·)).flatMap fun i => natWord i.val) :=
  let idx := emitMaskIndex.reindex (fun z : (x : T) × Fin (n x) => ⟨⟨n z.1,S z.1⟩,z.2⟩)
  ((q.maskWidth.pair q).indexed (dataWord := fun x => setWord (S x))
    (entry := fun x j => if j ∈ S x then natWord j.val else []) idx).castOutput fun x => by
      have h := congrArg List.flatten (flatten_selected_finRange (S x) (fun j => natWord j.val))
      conv at h => rhs; rw [List.flatten_eq_flatMap,List.flatMap_map]
      simp only [_root_.id_eq] at h
      rw [← h]
      simp only [_root_.id_eq,List.flatten_flatten,List.map_ofFn,Function.comp_def]
      congr 1
      apply congrArg List.ofFn
      funext j
      by_cases hj : j ∈ S x <;> simp [hj]

end WeightedECSS.WordQuery
