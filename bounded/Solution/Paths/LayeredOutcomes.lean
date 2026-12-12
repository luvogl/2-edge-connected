module

public import Model
import Solution.Paths.Overload
import Solution.Paths.StateOutcomes
import Solution.Paths.TerminalLinks
import Solution.Paths.Unbiased
import Solution.Probability.Expectation

/-! The same state-wise outcome lists satisfy the price and component bounds under every admissible law. -/

public section
noncomputable section
open Finset hiding expect
set_option autoImplicit false

namespace BoundedWeights

open Graph

theorem layered_outcome_bounds (G : Graph) (K : ℚ) (g : Guide G) (hx : G.pathContext K (realPoint g))
    (L : G.levelState (layers K) → Mix (Outcome G))
    (hPrice : ∀ s, mean (L s) (fun o => G.price o.2) ≤
      ∑ a : Arc G, G.c a.1 * G.y s (realPoint g) a)
    (hCount : ∀ s, mean (L s) (fun o => (G.components (G.free ∪ o.2)).card) ≤
      G.k + G.k/(layers K:ℝ) - (∑ a : Arc G, G.y s (realPoint g) a) + G.overload s (realPoint g)) :
    ∀ w, G.admissible w →
      expect w (fun s => mean (L s) (fun o => G.price o.2)) ≤ G.z (realPoint g) ∧
      expect w (fun s => mean (L s) (fun o => (G.components (G.free ∪ o.2)).card)) ≤
        G.pathBound K (realPoint g) := by
  classical
  let x := realPoint g
  let l := layers K
  intro w hw
  have hU := unbiased G K x hx w hw
  have hO := overload_bound G K x hx w hw
  have hT := (terminal_links G K x hx).2.2.1
  constructor
  · calc
      _ ≤ expect w (fun s => ∑ a : Arc G, G.c a.1 * G.y s x a) :=
        expect_mono w hw.1 fun d _ => hPrice d.1
      _ ≤ G.spend x G.terminalLinks := hU.2.2.2.1
      _ ≤ _ := hU.2.2.2.2
  · calc
      _ ≤ expect w (fun s => G.k + G.k/(l:ℝ) - (∑ a : Arc G, G.y s x a) + G.overload s x) :=
        expect_mono w hw.1 fun d _ => hCount d.1
      _ = G.k + G.k/(l:ℝ) - (∑ e ∈ G.terminalLinks, x e) + expect w (fun s => G.overload s x) := by
        rw [expect_add,expect_sub,expect_const w hw.2.1,hU.2.2.1]
      _ ≤ _ := by
        unfold pathBound
        change _ ≤ G.k/(l:ℝ) + 3*G.slack x + G.internalPrice x +
          12*Real.sqrt (G.k*(l:ℝ)*G.delta x*G.z x)
        linarith

theorem exists_layered_path_outcomes (G : Graph) (K : ℚ) (g : Guide G) (hx : G.pathContext K (realPoint g)) :
    ∃ L : G.levelState (layers K) → Mix (Outcome G),
      (∀ s, distribution (L s) ∧
        ∀ o ∈ L s, G.matching s (realPoint g) o.1.1 ∧ G.trimmed o.1.1 o.1.2 ∧
          G.pathOutcome (G.free ∪ o.1.2)) ∧
      ∀ w, G.admissible w →
        expect w (fun s => mean (L s) (fun o => G.price o.2)) ≤ G.z (realPoint g) ∧
        expect w (fun s => mean (L s) (fun o => (G.components (G.free ∪ o.2)).card)) ≤
          G.pathBound K (realPoint g) := by
  classical
  let x := realPoint g
  let l := layers K
  choose L hL using fun s : G.levelState l => exists_state_outcomes G K g hx s
  refine ⟨L,fun s => ⟨(hL s).1,(hL s).2.1⟩,?_⟩
  exact layered_outcome_bounds G K g hx L (fun s => (hL s).2.2.1) (fun s => (hL s).2.2.2)

end BoundedWeights
