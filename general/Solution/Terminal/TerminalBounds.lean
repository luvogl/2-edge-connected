module

public import Solution.Terminal.PaddedMixture
import Mathlib.Tactic

/-! The two losses from trimming and approximate matching sum to the terminal budget. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable {G : Graph} (T : G.Terminal) (hT : G.terminalOK T) (x : Guide G)

private theorem ordinary_guide_bounds (hx : G.ordinary (realPoint x)) (e : E G) :
    x e ∈ Set.Icc (0:ℚ) 1 := by
  have hh : (x e : ℝ) ≤ 1 := (hx.1.1 e).2
  exact ⟨(Rat.cast_nonneg (K := ℝ)).mp (hx.1.1 e).1,by exact_mod_cast hh⟩

private theorem terminal_gadget_trim_bounds (hx : G.ordinary (realPoint x)) (e : E G) :
    G.trimmedTerminal T x e ∈ Set.Icc (0:ℚ) 1 :=
  ⟨(G.trimmedTerminal_bounds T x (fun e => (ordinary_guide_bounds x hx e).1) e).1,
    (G.trimmedTerminal_bounds T x (fun e => (ordinary_guide_bounds x hx e).1) e).2.trans
      (ordinary_guide_bounds x hx e).2⟩

private theorem terminal_gadget_trim_outside (e : E G) (he : e ∉ T.labels) :
    G.trimmedTerminal T x e = 0 := by simp [trimmedTerminal,he]

private theorem terminal_padded_point_nonneg (hx : G.ordinary (realPoint x)) :
    ∀ e, 0 ≤ paddedGadgetPoint T hT (G.trimmedTerminal T x) e := by
  intro e
  unfold paddedGadgetPoint
  dsimp only
  split
  · exact sub_nonneg.mpr (terminal_gadget_trim_bounds T x hx _).2
  · split
    · split
      · exact div_nonneg (terminal_gadget_trim_bounds T x hx _).1 (Nat.cast_nonneg _)
      · exact le_rfl
    · exact le_rfl

private theorem terminal_padded_point_degree (hx : G.ordinary (realPoint x)) (v : V (paddedGadget T hT)) :
    (paddedGadget T hT).matchMass (paddedGadgetPoint T hT (G.trimmedTerminal T x)) ((paddedGadget T hT).cut univ {v}) ≤ 1 :=
  padded_vertex_degree T hT _ (terminal_gadget_trim_outside T x)
    (fun _ hv => G.trimmedTerminal_degree T x (fun e => (ordinary_guide_bounds x hx e).1) hv) v

private theorem terminal_padded_error_nonneg (hx : G.ordinary (realPoint x)) :
    ∀ v, 0 ≤ paddedError T hT x (fun u => terminalPenaltyValue (T.penalty u) x) v :=
  paddedError_nonneg T hT x _ (fun e => (ordinary_guide_bounds x hx e).1)
    (fun u hu => terminalPenaltyValue_nonneg T hT x hx ⟨u,hu⟩)

private theorem terminal_padded_test_nonneg (hx : G.ordinary (realPoint x)) :
    ∀ v, 0 ≤ paddedTestError T hT x (fun u => terminalPenaltyValue (T.penalty u) x) v := by
  intro v
  apply add_nonneg (terminal_padded_error_nonneg T hT x hx v)
  split <;> norm_num

private theorem terminal_padded_mass_budget (hx : G.ordinary (realPoint x)) :
    let Q := paddedGadget T hT
    let P := ∑ v ∈ T.blocks, max 0 (G.mass (realPoint x) (G.cut T.labels v) - T.demand v)
    let R := ∑ v ∈ T.blocks, G.evalPenalty (T.penalty v) (realPoint x)
    G.mass (realPoint x) T.labels - R - 5*P/2 + G.m ≤
      Q.mass (realPoint (paddedGadgetPoint T hT (G.trimmedTerminal T x))) univ -
        (∑ z : V Q, (paddedError T hT x (fun u => terminalPenaltyValue (T.penalty u) x) z : ℝ))/2 := by
  let y := G.trimmedTerminal T x
  let r (v : Shore G) := terminalPenaltyValue (T.penalty v) x
  let Q := paddedGadget T hT
  let P := ∑ v ∈ T.blocks, max 0 (G.mass (realPoint x) (G.cut T.labels v) - T.demand v)
  let R := ∑ v ∈ T.blocks, G.evalPenalty (T.penalty v) (realPoint x)
  change G.mass (realPoint x) T.labels - R - 5*P/2 + G.m ≤
    Q.mass (realPoint (paddedGadgetPoint T hT y)) univ - (∑ z : V Q, (paddedError T hT x r z : ℝ))/2
  have hMass := congrArg (fun q : ℚ => (q : ℝ)) (padded_total_mass T hT y (terminal_gadget_trim_outside T x))
  simp only [Graph.matchMass_cast,Rat.cast_add,Rat.cast_natCast] at hMass
  have hP : ((∑ v ∈ T.blocks, G.terminalOverload T x v : ℚ) : ℝ) = P := by
    simp only [P,Rat.cast_sum,terminalOverload,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_natCast,terminalDegree,
      Graph.matchMass_cast]
  have hR : ((∑ v ∈ T.blocks, r v : ℚ) : ℝ) = R := by
    simp only [R,r,Rat.cast_sum,terminalPenaltyValue_cast]
  have hLoss := congrArg (fun q : ℚ => (q : ℝ)) (G.terminalLoss_total T x hT)
  simp only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sub,Graph.matchMass_cast] at hLoss
  have hu : paddedActiveShore T hT (univ : Shore Q) = univ := by ext v; simp
  have hError := padded_error_preimage T hT x r (univ : Shore Q)
  rw [hu,gadget_total_error T x r hT,sum_add_distrib,sum_add_distrib,← mul_sum] at hError
  have hError' := congrArg (fun q : ℚ => (q : ℝ)) hError
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] at hError'
  rw [hR,hP,hLoss,Rat.cast_sum] at hError'
  have hTrim := (Rat.cast_le (K := ℝ)).mpr (G.trimmedTerminal_mass T x (fun e => (ordinary_guide_bounds x hx e).1))
  simp only [Rat.cast_sub,Graph.matchMass_cast,hP] at hTrim
  linarith only [hTrim,hMass,hError']

end WeightedECSS.Graph
