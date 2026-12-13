module

public import Solution.Machines.QueryFields
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FrameOperations
import Solution.Machines.TrimSuffix
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordTransforms
import Solution.Terminal.Records
import Mathlib.Tactic

/-! Separate a length-prefixed list of records of known positive width from the following fields. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

def Machine.frameFixedWidthList : Machine :=
  let raw := Machine.takeFramePayload
  let width := Machine.keepFrameContext
  let count := raw.compose Machine.listCount
  let size := (count.pairOutput width).compose Machine.repeatWord
  let payload := raw.compose Machine.dropNatWord
  let rest := (size.pairOutput payload).compose Machine.dropCountedPrefix
  ((rest.pairOutput raw).compose Machine.trimSuffix).pairOutput rest

theorem listWord_id (xs : List Word) : listWord id xs = natWord xs.length ++ xs.flatten := by
  rw [listWord,List.flatten_eq_flatMap]

theorem fixed_width_list_length (xs : List Word) (n : ℕ) (h : ∀ x ∈ xs, x.length = n) :
    xs.flatten.length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),Nat.add_mul,one_mul,Nat.add_comm]

theorem Machine.runs_frameFixedWidthList (n : ℕ) (hn : 0 < n) (xs : List Word) (rest : Word)
    (h : ∀ x ∈ xs, x.length = n) :
    Machine.frameFixedWidthList.runs (frameWord (List.replicate n true) (listWord id xs ++ rest))
      (frameWord (listWord id xs) rest) := by
  let width := List.replicate n true
  let raw := listWord id xs ++ rest
  let w := frameWord width raw
  have hL := fixed_width_list_length xs n h
  have hCount : xs.length ≤ (xs.flatten ++ rest).length := by
    rw [List.length_append,hL]
    exact (Nat.le_mul_of_pos_right _ hn).trans (Nat.le_add_right _ _)
  have hr := Machine.runs_takeFramePayload width raw
  have hw := Machine.runs_keepFrameContext width raw
  have hN := Machine.runs_listCount xs.length (xs.flatten ++ rest) hCount
  have hB := Machine.runs_dropNatWord xs.length (xs.flatten ++ rest)
  rw [← List.append_assoc,← listWord_id] at hN hB
  have hc := Machine.runs_compose _ _ _ _ _ hr hN
  have hp := Machine.runs_compose _ _ _ _ _ hr hB
  have hm := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hc hw)
    (Machine.runs_multiplyUnary xs.length n)
  have hd := Machine.runs_dropCountedPrefix xs.flatten rest
  rw [hL] at hd
  have hRest := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hm hp) hd
  have hFront := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hRest hr)
    (Machine.runs_trimSuffix rest (listWord id xs) rest rfl)
  exact Machine.runs_pairOutput _ _ w _ _ hFront hRest

end WeightedECSS
