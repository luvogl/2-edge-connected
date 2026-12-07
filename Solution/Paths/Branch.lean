module

public import Model
import Solution.Paths.BranchCost
import Solution.Paths.Chains
import Solution.Paths.ResidualCompletion
import Solution.Paths.SparseLinks

/-! Assemble the stages of the path branch. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

/-- lem:path-branch -/
theorem path_branch (G : Graph) (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    (w : List (Edges G × ℝ)) (hw : (∀ a ∈ w, 0 ≤ a.2 ∧ G.pathOutcome (G.free ∪ a.1) ∧ a.1 ⊆ G.terminalLinks) ∧
      (w.map Prod.snd).sum = 1) (hc : expect w (fun A => G.price A) ≤ G.z x)
    (hp : expect w (fun A => (G.components (G.free ∪ A)).card) ≤ G.pathBound K x) :
    ∃ H : Edges G → Edges G, (∀ a ∈ w, G.completesPath K (G.free ∪ a.1) (H a.1) ∧ G.purchase (H a.1)) ∧
      expect w (fun A => G.price (H A)) ≤ G.rho K x * G.z x ∧ G.rho K x < 130/100 ∧
      ∀ z₀ : ℝ, 0 < z₀ → G.z x ≤ (1+2*gamma K)*z₀ → expect w (fun A => G.price (H A)) < 1301/1000*z₀ := by
  apply path_branch_from_completion G K x hx w hw hc hp
  · intro P hp
    obtain ⟨Y,_,hY⟩ := exists_sparse_links G P (G.exterior P) hp.2.2 Subset.rfl
    have hh := chains G K x hx P hp
    obtain ⟨C,hC⟩ := hh.1
    obtain ⟨B,hB⟩ := (hh.2 C hC).1
    exact ⟨C,Y,B,hC,hY,hB⟩
  · intro P A hp hA
    let r : V G := ⟨0, (by decide : 0 < 2).trans_le hx.1.2.1⟩
    obtain ⟨C,Y,B,hC,hY,hB,rfl⟩ := hA
    exact exists_residual_completion G hx.1.2.2.2.2 r
      (hp.1.trans (subset_union_left.trans subset_union_left))

end BoundedWeights
