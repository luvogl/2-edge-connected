module

public import Solution.Paths.LayerMatchingLaw
import Solution.Paths.LayeredOutcomes

/-! The same computed list at each state works under every admissible state law. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

/-- lem:path-forest. The conditional list is computed from the state alone.
The same lists work under every admissible law. -/
theorem layered_path_forest (K : ℚ) (_hK : 1 ≤ K) : ∃ M : Machine,
    ∀ (G : Graph) (g : Guide G), let x := realPoint g
    G.pathContext K x → ∃ L : G.levelState (layers K) → Mix (Outcome G),
      (∀ s, distribution (L s) ∧ M.runs (graphWord G ++ guideWord g ++ G.stateWord s)
          (mixWord G.outcomeWord (L s)) ∧
        ∀ o ∈ L s, G.matching s x o.1.1 ∧ G.trimmed o.1.1 o.1.2 ∧ G.pathOutcome (G.free ∪ o.1.2)) ∧
      ∀ w, G.admissible w →
        expect w (fun s => mean (L s) (fun o => G.price o.2)) ≤ G.z x ∧
        expect w (fun s => mean (L s) (fun o => (G.components (G.free ∪ o.2)).card)) ≤ G.pathBound K x := by
  classical
  refine ⟨Machine.layeredPathForest K,?_⟩
  intro G g
  dsimp only
  intro hx
  choose xs hLaw hRun using Machine.runs_layeredPathForest G K g hx
  let L := fun s => G.layeredOutcomeList (xs s)
  have hs (s : G.levelState (layers K)) := G.layeredOutcomeList_spec K g hx s (xs s) (hLaw s)
  exact ⟨L,fun s => ⟨(hs s).1,hRun s,(hs s).2.1⟩,
    layered_outcome_bounds G K g hx L (fun s => (hs s).2.2.1) (fun s => (hs s).2.2.2)⟩

end BoundedWeights
