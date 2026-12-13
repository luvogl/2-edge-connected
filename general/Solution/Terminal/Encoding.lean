module

public import Solution.Terminal.WireBounds
import Solution.Terminal.Generators

/-! A ready history yields a terminal index whose cuts and coefficient
certificates are fixed on the original labels. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS
open Graph

/-- Ready prefixes and the terminal rows they index have polynomial length.
Each demand has half-integral multipliers and each row has quarter-integral
multipliers before its right-hand side is rounded. -/
theorem terminal_encoding : ∃ bound : Polynomial ℕ, ∀ (G : Graph) (a : Climb G)
    (t : Trace G) (i : ℕ), a.ready t i →
    (a.traceWord t i).length ≤ bound.eval (graphWord G).length ∧
    ∀ C, a.large i C → (∃ T, a.terminalAt t i C T) ∧
      ∀ T, a.terminalAt t i C T →
        G.terminalOK T ∧ G.certified T ∧
        (a.traceWord t i ++ G.terminalWord T).length ≤ bound.eval (graphWord G).length ∧
        ∀ U J, G.rowIndex T U J → G.quarter T U J ∧
          (G.terminalWord T ++ familyWord U ++ setWord J).length ≤
            bound.eval (graphWord G).length := by
  refine ⟨Climb.terminalWireBound,fun G a t i hr => ?_⟩
  obtain ⟨htrace,hwire⟩ := a.ready_wire_lengths hr
  refine ⟨htrace,fun C hc => ⟨a.exists_terminalAt hr C,fun T ht => ?_⟩⟩
  have hok := a.terminalAt_terminalOK ht
  have hcert := a.terminalAt_certified hr hc ht
  obtain ⟨hterm,hrow⟩ := hwire C T ht
  exact ⟨hok,hcert,hterm,fun U J hi => ⟨G.quarter_of_certified hok hcert hi,hrow U J hi⟩⟩

end WeightedECSS
