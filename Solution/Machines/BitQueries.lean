module

public import Model
public import Solution.Machines.BoundedIndices
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryEquality

/-! Combine bit-valued queries on the same input. -/

public section
set_option autoImplicit false

namespace BoundedWeights

noncomputable def Machine.andQuery (a b : Machine) : Machine := (a.concatOutput b).compose Machine.allBits

theorem Machine.runs_andQuery (a b : Machine) {input : Word} {x y : Bool}
    (ha : a.runs input [x]) (hb : b.runs input [y]) :
    (a.andQuery b).runs input [x && y] := by
  have h := Machine.runs_concatOutput a b input [x] [y] ha hb
  simpa [Machine.andQuery] using Machine.runs_compose _ _ _ _ _ h (Machine.runs_allBits ([x] ++ [y]))

noncomputable def Machine.orQuery (a b : Machine) : Machine := (a.concatOutput b).compose Machine.anyBit

theorem Machine.runs_orQuery (a b : Machine) {input : Word} {x y : Bool}
    (ha : a.runs input [x]) (hb : b.runs input [y]) :
    (a.orQuery b).runs input [x || y] := by
  have h := Machine.runs_concatOutput a b input [x] [y] ha hb
  simpa [Machine.orQuery] using Machine.runs_compose _ _ _ _ _ h (Machine.runs_anyBit ([x] ++ [y]))

noncomputable def Machine.equalUnaryQuery (a b : Machine) : Machine :=
  (a.concatOutput b).compose Machine.equalUnaryFields

theorem Machine.runs_equalUnaryQuery (a b : Machine) {input : Word} {i j : ℕ}
    (ha : a.runs input (unaryIndexWord i)) (hb : b.runs input (unaryIndexWord j)) :
    (a.equalUnaryQuery b).runs input [decide (i = j)] := by
  have h := Machine.runs_concatOutput a b input (unaryIndexWord i) (unaryIndexWord j) ha hb
  have he := Machine.runs_equalUnaryFields i j []
  rw [List.append_nil] at he
  exact Machine.runs_compose _ _ _ _ _ h he

/-- Apply a binary Boolean function to the results of two queries. -/
noncomputable def Machine.combineBits (f : Bool → Bool → Bool) (a b : Machine) : Machine :=
  (a.concatOutput b).compose (Machine.foldBits (fun s : Option Bool => fun x => some (s.elim x (fun y => f y x)))
    (fun s => s.getD false) none)

theorem Machine.runs_combineBits (f : Bool → Bool → Bool) (a b : Machine) {input : Word} {x y : Bool}
    (ha : a.runs input [x]) (hb : b.runs input [y]) : (Machine.combineBits f a b).runs input [f x y] := by
  let step (s : Option Bool) (b : Bool) := some (s.elim b (fun a => f a b))
  have hp := Machine.runs_concatOutput a b input [x] [y] ha hb
  have h := Machine.runs_foldBits step (fun s => s.getD false) none ([x] ++ [y])
  change (Machine.foldBits step (fun s => s.getD false) none).runs ([x] ++ [y]) [f x y] at h
  exact Machine.runs_compose _ _ _ _ _ hp h

noncomputable def Machine.negateBit (m : Machine) : Machine :=
  m.compose (Machine.foldBits (fun _ b => !b) id false)

theorem Machine.runs_negateBit (m : Machine) {input : Word} {b : Bool} (h : m.runs input [b]) :
    (m.negateBit).runs input [!b] :=
  Machine.runs_compose _ _ _ _ _ h (Machine.runs_foldBits (fun _ x => !x) id false [b])

end BoundedWeights
