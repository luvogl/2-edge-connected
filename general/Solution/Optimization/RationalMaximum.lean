module

public import Solution.Optimization.RationalQueries
import Solution.Machines.Composition
import Solution.Machines.WordFolds

/-! Select the largest rational from an initial value and a framed list. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

private def maxPairWord (x : ℚ × ℚ) : Word := frameWord (ratWord x.1) (ratWord x.2)

private def maxPair : WordQuery maxPairWord (fun x => ratWord (max x.1 x.2)) :=
  let raw := WordQuery.id maxPairWord
  ((raw.left.lessRat raw.right).choose raw.right raw.left).castOutput fun a => by
    by_cases h : a.1 < a.2
    · simp [h,max_eq_right h.le]
    · simp [h,max_eq_left (le_of_not_gt h)]

private theorem maxRat_trace (xs : List ℚ) (a : ℚ) :
    InputBoundedWordFold maxPair.machine (ratWord a) (xs.map ratWord) (ratWord (xs.foldl max a)) := by
  induction xs generalizing a with
  | nil => exact .nil _
  | cons x xs ih =>
    refine .cons (maxPair.runs (a,x)) ?_ (ih (max a x))
    by_cases h : a ≤ x
    · rw [max_eq_right h]
      exact Nat.le_add_left _ _
    · rw [max_eq_left (le_of_not_ge h)]
      exact Nat.le_add_right _ _

def Machine.maximumRat : Machine := Machine.foldWords maxPair.machine

theorem Machine.runs_maximumRat (xs : List ℚ) (a : ℚ) :
    Machine.maximumRat.runs (frameWord (ratWord a) (wordBatch (xs.map ratWord))) (ratWord (xs.foldl max a)) :=
  Machine.runs_foldWords_inputBounded _ _ _ _ (maxRat_trace xs a)

theorem foldMax_spec (xs : List ℚ) (a : ℚ) :
    xs.foldl max a ∈ a :: xs ∧ ∀ x ∈ a :: xs, x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    let v := max a b
    change xs.foldl max v ∈ a :: b :: xs ∧ _
    obtain ⟨hm,hmax⟩ := ih v
    have hV := hmax v List.mem_cons_self
    refine ⟨?_,?_⟩
    · rcases List.mem_cons.mp hm with hm | hm
      · rw [hm]
        rcases le_total a b with h | h
        · exact List.mem_cons_of_mem _ (max_eq_right h ▸ List.mem_cons_self)
        · exact max_eq_left h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with h | h | h
      · rw [h]
        exact (le_max_left a b).trans hV
      · rw [h]
        exact (le_max_right a b).trans hV
      · exact hmax x (List.mem_cons_of_mem _ h)

end WeightedECSS
