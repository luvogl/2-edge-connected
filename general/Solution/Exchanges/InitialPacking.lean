module

public import Solution.Packing.MinimumPacking
public import Solution.Exchanges.PackingPrices
public import Solution.Exchanges.TerminalBounds
import Solution.Flow.EnteringArcs
import Solution.Graph.Connectivity
import Solution.Optimization.Mean
import Mathlib.Tactic

/-! The minimum packing either buys a cheap subgraph or starts the local search. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

theorem projection_price_le (D : Arcs G) : (G.price (G.proj D) : ℝ) ≤ G.arcPrice D := by
  rw [price,arcPrice,Rat.cast_sum]
  exact sum_image_le_of_nonneg fun e _ => by exact_mod_cast G.nonneg e

private theorem projection_cut_bound (D : Arcs G) (S : Shore G) :
    (enteringArcs G D S).card ≤ (G.cut (G.proj D) S).card := by
  let q (e : E G) : ℚ := if e ∈ G.proj D then 1 else 0
  have he : directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) (fun a => q a.1) S =
      ((G.cut (G.proj D) S).card : ℚ) := by
    rw [directedCutValue_of_edge_caps G,← sum_filter]
    have h : (G.cut univ S).filter (· ∈ G.proj D) = G.cut (G.proj D) S := by
      ext e
      simp only [mem_filter,G.mem_cut_iff,mem_univ,true_and]
      tauto
    simp [← h]
  have hLe : (((enteringArcs G D S).card : ℕ) : ℚ) ≤ ((G.cut (G.proj D) S).card : ℚ) := by
    rw [← directedCutValue_incidence G,← he]
    unfold directedCutValue
    apply sum_le_sum
    intro a _
    by_cases h : a ∈ D
    · have hp : a.1 ∈ G.proj D := mem_image_of_mem _ h
      simp [q,h,hp]
    · simp only [h,ite_false]
      split
      · unfold q
        split <;> norm_num
      · rfl
  exact_mod_cast hLe

theorem packing_projection_feasible {r : V G} {D : Arcs G} (hD : G.packing r D) : G.feasible (G.proj D) := by
  intro S hS
  by_cases hr : r ∈ S
  · have he : G.cut (G.proj D) Sᶜ = G.cut (G.proj D) S := by
      ext e
      simp only [G.mem_cut_iff,mem_compl]
      tauto
    rw [← he]
    have hs : Sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hS.2 ((Finset.compl_eq_empty_iff S).mp h)
    exact (G.packing_incoming_card r D hD Sᶜ hs
      (by simp [hr])).trans (G.projection_cut_bound D Sᶜ)
  · exact (G.packing_incoming_card r D hD S hS.1 hr).trans (G.projection_cut_bound D S)

theorem minimumPacking_cost_le {x : Point G} {r : V G} {w : Mix (Arcs G)} {D : Arcs G}
    (hw : G.dominated x r w) (hm : ∀ Y, G.packing r Y → G.arcPrice D ≤ G.arcPrice Y) :
    G.arcPrice D ≤ 2*G.z x := by
  have h := mean_mono_support w (fun a ha => hw.1.1 a ha)
    (f := fun _ => G.arcPrice D) (g := G.arcPrice) (fun a ha => hm _ (hw.2.1 a ha))
  rw [mean_const,hw.1.2,Rat.cast_one,one_mul] at h
  exact h.trans (G.mean_arcPrice_le hw)

theorem packing_potential_nonneg {h : ℚ} (hh : 0 ≤ h) {r : V G} {D : Arcs G} (hD : G.packing r D) :
    0 ≤ G.potential h D := by
  have hn : (0 : ℝ) ≤ nu h := by unfold nu smallA; push_cast; positivity
  have hm : 0 ≤ G.packingMST D := by
    rw [G.packingMST_integral D r.pos (G.packing_proj_joined hD)]
    exact G.priceIntegral_nonneg fun _ _ => Nat.cast_nonneg _
  have hc : 0 ≤ G.arcPrice D := sum_nonneg fun a _ => by exact_mod_cast G.nonneg a.1
  exact add_nonneg hc (mul_nonneg hn hm)

theorem initial_potential_le {h : ℚ} (hh : 0 ≤ h) {x : Point G} {r : V G} {w : Mix (Arcs G)} {D : Arcs G}
    (hD : G.packing r D) (hw : G.dominated x r w) (hm : ∀ Y, G.packing r Y → G.arcPrice D ≤ G.arcPrice Y) :
    G.potential h D ≤ (2+(nu h : ℝ))*G.z x := by
  have hc := G.minimumPacking_cost_le hw hm
  have ht := G.packingMST_le_half_arcPrice hD
  have hv : (0 : ℝ) ≤ nu h := by unfold nu smallA; push_cast; positivity
  have hu : G.packingMST D ≤ G.z x := by linarith
  have he := mul_le_mul_of_nonneg_left hu hv
  unfold potential
  linarith only [hc,he]

end WeightedECSS.Graph
