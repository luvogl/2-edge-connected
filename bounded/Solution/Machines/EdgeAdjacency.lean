module

public import Solution.Machines.EdgeEndpoints
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.GraphHeader

/-! Test whether a marked edge has the two queried endpoint labels. -/

public section
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def skipEndpoints : Machine :=
  Machine.dropUnaryPrefix.compose Machine.dropUnaryPrefix

private noncomputable def secondField : Machine :=
  Machine.dropUnaryPrefix.compose Machine.takeUnaryField

private noncomputable def skipEdge : Machine := skipEndpoints.compose Machine.dropBit

private noncomputable def compareEndpoints : Machine :=
  let first := Machine.takeUnaryField
  let i := skipEdge.compose first
  let j := skipEdge.compose secondField
  let aligned := (first.equalUnaryQuery i).andQuery (secondField.equalUnaryQuery j)
  let flipped := (first.equalUnaryQuery j).andQuery (secondField.equalUnaryQuery i)
  (skipEndpoints.compose Machine.firstBit).andQuery (aligned.orQuery flipped)

noncomputable def Machine.edgeAdjacencyBit : Machine :=
  Machine.decodeEdgeEndpoints.compose compareEndpoints

theorem Machine.runs_edgeAdjacencyBit (u v i j : ℕ) (active : Bool) (padding : Word)
    (hu : u ≤ padding.length) (hv : v ≤ padding.length) :
    Machine.edgeAdjacencyBit.runs
      (frameWord (unaryIndexWord i ++ (unaryIndexWord j ++ padding)) (natWord u ++ natWord v ++ [active]))
      [active && ((decide (u = i) && decide (v = j)) || (decide (u = j) && decide (v = i)))] := by
  let query := unaryIndexWord i ++ (unaryIndexWord j ++ padding)
  let suffix := active :: query
  let input := unaryIndexWord u ++ (unaryIndexWord v ++ suffix)
  have hl : padding.length ≤ query.length := by simp only [query,List.length_append]; omega
  have hDecode := Machine.runs_decodeEdgeEndpoints query u v active (hu.trans hl) (hv.trans hl)
  have drop (k : ℕ) (w : Word) : Machine.dropUnaryPrefix.runs (unaryIndexWord k ++ w) w := by
    simpa only [unaryIndexWord,List.append_assoc,List.singleton_append] using Machine.runs_dropUnaryPrefix k w
  have h₀ := drop u (unaryIndexWord v ++ suffix)
  have h₁ := drop v suffix
  have hStart : skipEndpoints.runs input suffix := Machine.runs_compose _ _ _ _ _ h₀ h₁
  have hSkip : skipEdge.runs input query := Machine.runs_compose _ _ _ _ _ hStart (Machine.runs_dropBit active query)
  have hMark := Machine.runs_compose _ _ _ _ _ hStart (Machine.runs_firstBit active query)
  have hA := Machine.runs_takeUnaryField u (unaryIndexWord v ++ suffix)
  have hB : secondField.runs input (unaryIndexWord v) :=
    Machine.runs_compose _ _ _ _ _ h₀ (Machine.runs_takeUnaryField v suffix)
  have hI := Machine.runs_compose _ _ _ _ _ hSkip (Machine.runs_takeUnaryField i (unaryIndexWord j ++ padding))
  have hJ' : secondField.runs query (unaryIndexWord j) :=
    Machine.runs_compose _ _ _ _ _ (drop i (unaryIndexWord j ++ padding)) (Machine.runs_takeUnaryField j padding)
  have hJ := Machine.runs_compose _ _ _ _ _ hSkip hJ'
  have hAlign := Machine.runs_andQuery _ _ (Machine.runs_equalUnaryQuery _ _ hA hI) (Machine.runs_equalUnaryQuery _ _ hB hJ)
  have hFlip := Machine.runs_andQuery _ _ (Machine.runs_equalUnaryQuery _ _ hA hJ) (Machine.runs_equalUnaryQuery _ _ hB hI)
  exact Machine.runs_compose _ _ _ _ _ hDecode (Machine.runs_andQuery _ _ hMark (Machine.runs_orQuery _ _ hAlign hFlip))

end BoundedWeights
