module

public import Solution.Ascending.GridPhaseSelection
public import Solution.Ascending.GridTrimming
import Solution.Machines.Composition
import Mathlib.Tactic

/-! Choose the exact minimum phase, trim its unused bands, and use the
same upper-price estimate for grids at arbitrary phases. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS
open Graph

/-- The selected grid has small excess, and the merger weight for any
phase is at most the grid ratio times the fractional guide objective. -/
theorem grid_choice :
    (∃ M : Machine, ∀ (G : Graph) (g d : Guide G), G.context (realPoint g) → G.admissible d →
      ∃ p : Grid, G.grid d p ∧ M.runs (graphWord G ++ guideWord g ++ guideWord d) p.word ∧
        G.excessD d p (realPoint g) ≤ 10^41 * (G.dot d (realPoint g) - G.mst d)) ∧
    ∀ (G : Graph) (x : Point G) (d : Guide G) (p : Grid),
      G.context x → G.admissible d → G.bands d p → G.gridWeight d p ≤ qGrid * G.dot d x := by
  refine ⟨⟨Machine.readGridData.compose (Machine.gridBestPhase.compose Machine.trimGrid),?_⟩,
    fun G x d p hx hd hb => G.gridWeight_le hx hd hb⟩
  intro G g d hx hd
  obtain ⟨b,hb,hselect,hbound⟩ := Machine.runs_gridBestPhase G g d hx hd
  obtain ⟨p,hp,hgrid,htrim,lo,hlo,htop⟩ := Machine.runs_trimGrid G g d hx hd hb
  refine ⟨p,hgrid,Machine.runs_compose _ _ _ _ _ (Machine.runs_readGridData G g d)
    (Machine.runs_compose _ _ _ _ _ hselect htrim),?_⟩
  exact (G.grid_excess_le_phaseExcess hx hgrid.1 hlo (fun i hi => by rw [hp]; exact htop i hi)).trans
    (by simpa only [hp] using hbound)

end WeightedECSS
