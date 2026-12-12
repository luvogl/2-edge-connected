module

public import Solution.Machines.BinaryComparison
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations

/-! Compare length-prefixed binary natural numbers. -/

public section
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def compareNatFields : Machine :=
  (Machine.keepFrameContext.compose Machine.keepFrameContext).pairOutput
    (Machine.takeFramePayload.compose Machine.keepFrameContext)

private lemma runs_compareNatFields (a b : ℕ) :
    compareNatFields.runs (frameWord (natWord a) (natWord b))
      (frameWord (Computability.encodeNat a) (Computability.encodeNat b)) := by
  have h (n : ℕ) : Machine.keepFrameContext.runs (natWord n) (Computability.encodeNat n) := by
    simpa only [natWord,frameWord,List.append_nil,List.append_assoc,List.singleton_append] using
      Machine.runs_keepFrameContext (Computability.encodeNat n) []
  exact Machine.runs_pairOutput _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (natWord a) (natWord b)) (h a))
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (natWord a) (natWord b)) (h b))

noncomputable def Machine.lessNat : Machine :=
  compareNatFields.compose Machine.lessBinary

theorem Machine.runs_lessNat (a b : ℕ) :
    Machine.lessNat.runs (frameWord (natWord a) (natWord b)) [decide (a < b)] := by
  have h := Machine.runs_lessBinary (Computability.encodeNat a) (Computability.encodeNat b)
  rw [binaryValue_encode,binaryValue_encode] at h
  exact Machine.runs_compose _ _ _ _ _ (runs_compareNatFields a b) h

noncomputable def Machine.equalNat : Machine :=
  (Machine.lessNat.orQuery (Machine.swapFrame.compose Machine.lessNat)).negateBit

theorem Machine.runs_equalNat (a b : ℕ) :
    Machine.equalNat.runs (frameWord (natWord a) (natWord b)) [decide (a = b)] := by
  have h := Machine.runs_negateBit _ (Machine.runs_orQuery _ _ (Machine.runs_lessNat a b)
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_swapFrame (natWord a) (natWord b)) (Machine.runs_lessNat b a)))
  have he : (!(decide (a < b) || decide (b < a))) = decide (a = b) := by
    rw [← Bool.decide_or,← decide_not]
    apply decide_eq_decide.mpr
    omega
  rwa [he] at h

end BoundedWeights
