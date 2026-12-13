module

public import Solution.Relaxation.IntegralPoints
import Solution.Graph.CutSums
import Mathlib.Tactic

/-! Terminal demands imply the rounded odd row on every integral purchase. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS
open Graph

private theorem penalty_integer (G : Graph) (P : Penalty G) (H : Edges G) :
    ∃ n : ℤ, G.evalPenalty P (G.incidence H) = n := by
  classical
  let c : E G → ℤ := fun e => if e ∈ H then 1 else 0
  let s : Shore G → ℤ := fun S => ((G.cut H S).card : ℤ) - 2
  have hc : ∀ e, (c e : ℝ) = G.incidence H e := by
    intro e
    by_cases he : e ∈ H <;> simp [c, incidence, he]
  have hs : ∀ S, (s S : ℝ) = G.mass (G.incidence H) (G.cut univ S) - 2 := by
    intro S
    simp [s, mass_cut_incidence]
  refine ⟨(P.coords.map c).sum + (P.cuts.map s).sum, ?_⟩
  unfold evalPenalty
  push_cast
  simp only [List.map_map, Function.comp_def, hc, hs]

private theorem terminal_lhs_integer (G : Graph) (T : Terminal G) (U : Finset (Shore G))
    (J H : Edges G) :
    ∃ n : ℤ, G.terminalLhs T U J (G.incidence H) = n := by
  classical
  choose p hp using fun v : Shore G => penalty_integer G (T.penalty v) H
  refine ⟨((G.internal T.labels (U.biUnion id) ∩ H).card : ℤ) +
    (((G.cut T.labels (U.biUnion id) \ J) ∩ H).card : ℤ) + ∑ v ∈ U, p v, ?_⟩
  unfold terminalLhs
  rw [mass_incidence, mass_incidence]
  push_cast
  simp only [hp]

/-- Summing the demands bounds twice the unrounded left-hand side.
Integrality and the row's parity strengthen the bound by one. -/
theorem terminal_rows (G : Graph) (T : Terminal G) (ht : G.terminalOK T)
    (hd : ∀ O, G.integral O → ∀ v ∈ T.blocks, G.demandHolds T v (G.incidence O))
    (U : Finset (Shore G)) (J : Edges G) (hi : G.rowIndex T U J) (H : Edges G)
    (hf : G.integral H) :
    let y := G.incidence H
    ((∑ v ∈ U, (T.demand v : ℝ)) - J.card + 1)/2 ≤
      G.mass y (G.internal T.labels (U.biUnion id)) +
        G.mass y (G.cut T.labels (U.biUnion id) \ J) + ∑ v ∈ U, G.evalPenalty (T.penalty v) y := by
  classical
  let y := G.incidence H
  change _ ≤ G.terminalLhs T U J y
  obtain ⟨hU,hJ,hodd⟩ := hi
  have hdemands :
      (∑ v ∈ U, (T.demand v : ℝ)) ≤
        (∑ v ∈ U, G.mass y (G.cut T.labels v)) + ∑ v ∈ U, G.evalPenalty (T.penalty v) y := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v hv
    have hh := hd H hf v (hU hv)
    change 0 ≤ G.mass y (G.cut T.labels v) + G.evalPenalty (T.penalty v) y - T.demand v at hh
    linarith
  rw [G.sum_cut_blocks T.blocks T.labels ht.2.1 ht.2.2 U hU y] at hdemands
  have hsplit : G.mass y (G.cut T.labels (U.biUnion id) \ J) + G.mass y J =
      G.mass y (G.cut T.labels (U.biUnion id)) := sum_sdiff hJ
  have hJcap : G.mass y J ≤ (J.card : ℝ) := by
    change G.mass (G.incidence H) J ≤ _
    rw [mass_incidence]
    exact_mod_cast card_le_card (inter_subset_left : J ∩ H ⊆ J)
  have hcut : 0 ≤ G.mass y (G.cut T.labels (U.biUnion id) \ J) :=
    G.mass_nonneg (fun e => ((G.ordinary_incidence hf).1.1 e).1) _
  have hpen : 0 ≤ ∑ v ∈ U, G.evalPenalty (T.penalty v) y := by
    apply sum_nonneg
    intro v hv
    unfold evalPenalty
    apply add_nonneg
    · exact List.sum_nonneg fun r hr => by
        obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
        exact ((G.ordinary_incidence hf).1.1 e).1
    · exact List.sum_nonneg fun r hr => by
        obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hr
        exact sub_nonneg.mpr ((G.ordinary_incidence hf).1.2 S ((ht.1 v (hU hv)).2.2 S hS))
  obtain ⟨m, hm⟩ := terminal_lhs_integer G T U J H
  have hunrounded : (∑ v ∈ U, (T.demand v : ℝ)) - J.card ≤ 2 * (m : ℝ) := by
    have h := hm
    change G.terminalLhs T U J y = m at h
    unfold terminalLhs at h
    linarith
  have hcast : ((∑ v ∈ U, T.demand v : ℕ) : ℝ) = ∑ v ∈ U, (T.demand v : ℝ) := by
    norm_cast
  rw [← hcast] at hunrounded ⊢
  change G.terminalLhs T U J y = m at hm
  rw [hm]
  have hint : ((∑ v ∈ U, T.demand v : ℕ) : ℤ) - (J.card : ℤ) ≤ 2 * m := by
    exact_mod_cast hunrounded
  obtain ⟨p,hp⟩ := hodd
  have hround : ((∑ v ∈ U, T.demand v : ℕ) : ℤ) - (J.card : ℤ) + 1 ≤ 2 * m := by
    omega
  have hreal : ((∑ v ∈ U, T.demand v : ℕ) : ℝ) - (J.card : ℝ) + 1 ≤ 2 * (m : ℝ) := by
    exact_mod_cast hround
  linarith

end WeightedECSS
