module

public import Solution.Rounding.OracleCuts
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms

/-! Run the budget, box, and cut checks in order. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights.OracleInput

private noncomputable def continueWhenClear (next : Machine) : Machine :=
  let result := Machine.keepFrameContext
  let test := result.compose Machine.firstBit
  test.chooseQuery result (Machine.takeFramePayload.compose next)

private theorem runs_continueWhenClear_found (next : Machine) (reply input : Word) :
    (continueWhenClear next).runs (frameWord (true :: reply) input) (true :: reply) := by
  have hr := Machine.runs_keepFrameContext (true :: reply) input
  have ht := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_firstBit true reply)
  exact Machine.runs_chooseQuery _ _ _ ht (fun _ => hr) (by simp)

private theorem runs_continueWhenClear_next (next : Machine) (input res : Word) (h : next.runs input res) :
    (continueWhenClear next).runs (frameWord [false] input) res := by
  have ht := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext [false] input) (Machine.runs_firstBit false [])
  exact Machine.runs_chooseQuery _ _ _ ht (by simp)
    (fun _ => Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload [false] input) h)

private noncomputable def cutAfterBoxes : Machine :=
  (boxSearch.pairOutput Machine.identityWord).compose (continueWhenClear cutSearch)

private theorem runs_cutAfterBoxes (a : OracleInput) (K : ℚ) (hn : 0 < a.G.n) :
    (a.G.cutFeasible (realPoint a.guide) ∧ cutAfterBoxes.runs a.word [false]) ∨
    ∃ reply : a.G.Reply, reply.correct a.G K (realPoint a.guide) a.budget ∧
      cutAfterBoxes.runs a.word (true :: reply.word a.G) := by
  rcases a.runs_boxSearch K with ⟨hBox,hBoxRun⟩ | ⟨r,hr,hRun⟩
  · have hStart := Machine.runs_pairOutput _ _ a.word _ _ hBoxRun (Machine.runs_identityWord a.word)
    rcases runs_cutSearch ⟨a,hBox,hn⟩ K with ⟨hCut,hRun⟩ | ⟨r,hr,hRun⟩
    · exact Or.inl ⟨hCut,Machine.runs_compose _ _ _ _ _ hStart (runs_continueWhenClear_next _ _ _ hRun)⟩
    · exact Or.inr ⟨r,hr,Machine.runs_compose _ _ _ _ _ hStart (runs_continueWhenClear_next _ _ _ hRun)⟩
  · have hStart := Machine.runs_pairOutput _ _ a.word _ _ hRun (Machine.runs_identityWord a.word)
    exact Or.inr ⟨r,hr,Machine.runs_compose _ _ _ _ _ hStart (runs_continueWhenClear_found _ _ _)⟩

noncomputable def precheck : Machine :=
  budgetViolation.machine.chooseQuery (Machine.constantWord (true :: natWord 3)) cutAfterBoxes

theorem runs_precheck (a : OracleInput) (K : ℚ) (hn : 0 < a.G.n) :
    ((a.budget : ℝ) ≥ a.G.z (realPoint a.guide) ∧ a.G.cutFeasible (realPoint a.guide) ∧ precheck.runs a.word [false]) ∨
    ∃ reply : a.G.Reply, reply.correct a.G K (realPoint a.guide) a.budget ∧
      precheck.runs a.word (true :: reply.word a.G) := by
  have ht := budgetViolation.runs a
  by_cases hb : a.budget < a.spend
  · have hr : (a.budget : ℝ) < a.G.z (realPoint a.guide) := a.spend_eq ▸ (by exact_mod_cast hb)
    refine Or.inr ⟨.budget,hr,?_⟩
    exact Machine.runs_chooseQuery _ _ _ ht (fun _ => Machine.runs_constantWord _ _)
      (fun h => (of_decide_eq_false h hb).elim)
  · have hCmp : a.spend ≤ a.budget := le_of_not_gt hb
    have hz : a.G.z (realPoint a.guide) ≤ (a.budget : ℝ) := a.spend_eq ▸ (by exact_mod_cast hCmp)
    rcases runs_cutAfterBoxes a K hn with ⟨hc,hr⟩ | ⟨r,hCorrect,hr⟩
    · exact Or.inl ⟨hz,hc,Machine.runs_chooseQuery _ _ _ ht (fun h => (hb (of_decide_eq_true h)).elim) (fun _ => hr)⟩
    · exact Or.inr ⟨r,hCorrect,Machine.runs_chooseQuery _ _ _ ht (fun h => (hb (of_decide_eq_true h)).elim) (fun _ => hr)⟩

end BoundedWeights.OracleInput
