module

public import Model
import Solution.Graph.DegreeAccounting
import Solution.Packing.CompletedRuns
import Solution.Packing.InitialReference
import Solution.Rounding.RelativeGreedy

/-! Assemble the packing branch from initial reference families. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

open Graph

section

variable (G : Graph) (K : ℚ) (x : Point G) (hx : G.context K x)
    (r : V G) (w : Mix (Pair G)) (hw : G.packing x r w) (Q : Pair G → Edges G)
include hx hw

/-- cor:packing-branch -/
theorem packing_branch (hc : ∀ d ∈ w, G.connects d.1 (Q d.1)) :
    let R := mean w fun D => G.price (Q D)
    let J := mean w fun D => G.spend x (Q D)
    let bound := R + phi ((G.z x-J)/(1-eta K)) (2*G.z x-R)
    ((∃ d ∈ w, ∃ U W n, G.initial d.1 (Q d.1) r U ∧
        Greedy G K x (G.free ∪ Q d.1) U n (.inl W) ∧ ¬ G.thinRow K x (G.free ∪ Q d.1) W) ∨
      ∃ H, G.completedRuns K x r w Q H) ∧
    ∀ H, G.completedRuns K x r w Q H → G.bestBound w Q H bound := by
  classical
  refine ⟨?_, fun H hH => completedRuns_best_bound G K x hx r w hw Q H hc hH⟩
  by_cases hbad : ∃ d ∈ w, ∃ U W n, G.initial d.1 (Q d.1) r U ∧
      Greedy G K x (G.free ∪ Q d.1) U n (.inl W) ∧ ¬ G.thinRow K x (G.free ∪ Q d.1) W
  · exact Or.inl hbad
  have hbuy (d : Pair G) (hd : ∃ p : ℚ, (d,p) ∈ w) :
      ∃ H U n, G.initial d (Q d) r U ∧ Greedy G K x (G.free ∪ Q d) U n (.inr H) := by
    obtain ⟨p,hp⟩ := hd
    obtain ⟨U,hU⟩ := exists_initial_reference G hx.2.1 (hw.2.1 (d,p) hp) (hc (d,p) hp)
    have hgreedy := relative_greedy G K x hx r d (Q d) U (hw.2.1 (d,p) hp) (hc (d,p) hp) hU
    obtain ⟨n,out,hout⟩ := hgreedy.1
    rcases out with W | H
    · exact (hbad ⟨(d,p),hp,U,W,n,hU,hout,(hgreedy.2 n _ hout).2.2⟩).elim
    · exact ⟨H,U,n,hU,hout⟩
  let H (d : Pair G) : Edges G :=
    if hd : ∃ p : ℚ, (d,p) ∈ w then (hbuy d hd).choose else ∅
  refine Or.inr ⟨H, ?_⟩
  intro d hd
  have hd' : ∃ p : ℚ, (d.1,p) ∈ w := ⟨d.2,hd⟩
  simpa only [H, dite_eq_left hd'] using (hbuy d.1 hd').choose_spec

end

end BoundedWeights
