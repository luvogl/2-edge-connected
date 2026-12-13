module

public import Solution.Rounding.CheapTree
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.WordTransforms

/-! The three answers to the single-guide repricing procedure. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

@[expose] def RepriceAnswer (M : Machine) (h : ℚ) (G : Graph) (g : Guide G) (input : Word) : Prop :=
  (∃ H, M.runs input (false :: setWord H) ∧ G.feasible H ∧
    (G.price H : ℝ) ≤ (2-(epsilon h : ℝ))*G.z (realPoint g)) ∨
  (∃ w, M.runs input (true :: false :: w) ∧ G.thinViolation h (realPoint g) w) ∨
  ∃ d, M.runs input (true :: true :: guideWord d) ∧ G.admissible d ∧
    (1-(h : ℝ))*G.z (realPoint g) < G.mst d ∧ G.dot d (realPoint g) ≤ (1+2*(h : ℝ))*G.z (realPoint g)

theorem RepriceAnswer.transport {M N : Machine} {h : ℚ} {G : Graph} {g : Guide G} {input target : Word}
    (hRun : ∀ w, M.runs input w → N.runs target w) (a : RepriceAnswer M h G g input) :
    RepriceAnswer N h G g target := by
  rcases a with ⟨H,hM,hF,hC⟩ | ⟨w,hM,hW⟩ | ⟨d,hM,hd,hm,hc⟩
  · exact Or.inl ⟨H,hRun _ hM,hF,hC⟩
  · exact Or.inr (Or.inl ⟨w,hRun _ hM,hW⟩)
  · exact Or.inr (Or.inr ⟨d,hRun _ hM,hd,hm,hc⟩)

def Machine.repriceTag : Machine :=
  Machine.firstBit.chooseQuery ((Machine.constantWord [true,false]).concatOutput Machine.dropBit) Machine.identityWord

theorem Machine.runs_repriceTag_false (w : Word) : Machine.repriceTag.runs (false :: w) (false :: w) :=
  Machine.runs_chooseQuery _ _ _ (Machine.runs_firstBit false w) (by simp)
    (fun _ => Machine.runs_identityWord (false :: w))

theorem Machine.runs_repriceTag_true (w : Word) : Machine.repriceTag.runs (true :: w) (true :: false :: w) :=
  Machine.runs_chooseQuery _ _ _ (Machine.runs_firstBit true w)
    (fun _ => Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_constantWord (true :: w) [true,false])
      (Machine.runs_dropBit true w)) (by simp)

end WeightedECSS
