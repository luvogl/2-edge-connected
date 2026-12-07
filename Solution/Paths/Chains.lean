module

public import Model
import Solution.Paths.ChainCover
import Solution.Paths.ChainLinks
import Solution.Paths.LayerStates
import Solution.Paths.ResidualLocality

/-! Chain covers, their retained links, and robust connectivity of nonlocal links. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

open Graph

/-- lem:chains -/
theorem chains (G : Graph) (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    (P : Edges G) (hp : G.pathOutcome P) :
    (∃ C, G.chainCover P C (layers K)) ∧
    ∀ C, G.chainCover P C (layers K) → (∃ B, G.chainLinks P C B) ∧
      ∀ Y B, G.sparse P (G.exterior P) Y → G.chainLinks P C B →
        let A := P ∪ Y ∪ B
        ∀ e ∈ G.links, ¬ G.localLink C e → G.robust A (G.ends e).1 (G.ends e).2 := by
  have hl := layers_at_least_three hx.1.1
  have hloop := hx.1.2.2.1.2.1
  have hf := hx.1.2.2.2.1
  refine ⟨exists_chain_cover G K x hx hp (show 0 < layers K by omega),?_⟩
  intro C hC
  refine ⟨exists_chain_links G hp.2.2 hC,?_⟩
  intro Y B hY hB A e he hn
  exact robust_of_nonlocal G hp.1 hf hloop hC hY hB he hn

end BoundedWeights
