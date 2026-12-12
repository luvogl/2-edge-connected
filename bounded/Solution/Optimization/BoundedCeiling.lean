module

public import Solution.Optimization.RationalQueries
import Solution.Machines.Composition
import Solution.Machines.IndexedChoice
import Solution.Machines.UnaryBounds
import Mathlib.Algebra.Order.Floor.Semiring

/-! Compute a nonnegative rational's ceiling by a unary-bounded search. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

private def compareIndexInput (x : ℚ × ℕ) : Word := frameWord (List.replicate x.2 true) (ratWord x.1)

private def indexAtLeast : WordQuery compareIndexInput (fun x => [decide (x.1 ≤ (x.2 : ℚ))]) :=
  let f := WordQuery.id compareIndexInput
  (f.left.natValue.ratNaturals.lessRat f.right).notBit.castOutput fun x => by congr 1

def Machine.boundedCeilRat : Machine :=
  (Machine.indexedFirst indexAtLeast.machine (Machine.keepFrameContext.compose Machine.unaryToNat))

theorem Machine.runs_boundedCeilRat (q : ℚ) (bound : ℕ) (h : q ≤ bound) :
    Machine.boundedCeilRat.runs (frameWord (List.replicate (bound+1) true) (ratWord q)) (natWord ⌈q⌉₊) := by
  have hc := Nat.ceil_le.mpr h
  let i : Fin (bound+1) := ⟨⌈q⌉₊,by omega⟩
  let p (j : Fin (bound+1)) := decide (q ≤ (j.val : ℚ))
  have hFind : (List.finRange (bound+1)).find? p = some i := by
    rw [← List.ofFn_id]
    apply (List.find?_ofFn_eq_some_of_injective (f := id) (i := i) Function.injective_id).mpr
    refine ⟨decide_eq_true (Nat.le_ceil q),fun j hj => ?_⟩
    simp only [id_eq,p,decide_eq_true_eq]
    exact fun h => (not_le_of_gt hj) (Nat.ceil_le.mpr h)
  exact Machine.runs_indexedFirst _ _ _ _ p (fun j => natWord j.val) i
    (fun j => indexAtLeast.runs (q,j.val))
    (fun j _ => Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (List.replicate j.val true) (ratWord q))
      (Machine.runs_unaryToNat j.val)) hFind

end BoundedWeights
