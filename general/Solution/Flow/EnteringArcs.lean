module

public import Model
public import Solution.Flow.TightCuts
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The labelled arcs entering a shore and the submodularity of their count. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

open Graph
variable (G : Graph)

@[expose] def enteringArcs (D : Arcs G) (U : Shore G) : Arcs G :=
  D.filter fun a => (G.arcEnds a).1 ∉ U ∧ (G.arcEnds a).2 ∈ U

lemma mem_enteringArcs (D : Arcs G) (U : Shore G) (a : Arc G) :
    a ∈ enteringArcs G D U ↔
      a ∈ D ∧ (G.arcEnds a).1 ∉ U ∧ (G.arcEnds a).2 ∈ U := mem_filter

lemma directedCutValue_eq_sum_entering {𝕜 : Type*} [Field 𝕜] (x : Arc G → 𝕜) (U : Shore G) :
    directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) x U =
      ∑ a ∈ enteringArcs G univ U, x a := by
  rw [directedCutValue,enteringArcs,sum_filter]

lemma directedCutValue_of_edge_caps {𝕜 : Type*} [Field 𝕜] (q : E G → 𝕜) (S : Shore G) :
    directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2)
        (fun a => q a.1) S = ∑ e ∈ G.cut univ S, q e := by
  classical
  unfold directedCutValue cut
  rw [Fintype.sum_prod_type, sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases hu : (G.ends e).1 ∈ S <;> by_cases hv : (G.ends e).2 ∈ S <;>
    simp [arcEnds, hu, hv]

lemma directedCutValue_incidence (D : Arcs G) (U : Shore G) :
    directedCutValue (𝕜 := ℚ) (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2)
      (fun a => if a ∈ D then 1 else 0) U = (enteringArcs G D U).card := by
  classical
  rw [directedCutValue_eq_sum_entering G, ← sum_filter]
  have hset : (enteringArcs G univ U).filter (· ∈ D) = enteringArcs G D U := by
    ext a
    simp only [mem_filter,mem_enteringArcs,mem_univ,true_and]
    tauto
  simp [hset]

lemma enteringArcs_card_submodular (D : Arcs G) (U W : Shore G) :
    (enteringArcs G D (U ∩ W)).card + (enteringArcs G D (U ∪ W)).card ≤
      (enteringArcs G D U).card + (enteringArcs G D W).card := by
  classical
  let x (a : Arc G) : ℚ := if a ∈ D then 1 else 0
  let f := directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) x
  have hf (U : Shore G) : f U = (enteringArcs G D U).card := directedCutValue_incidence G D U
  have h := directedCutValue_uncross_difference (fun a => (G.arcEnds a).1)
    (fun a => (G.arcEnds a).2) x U W
  change f U + f W - (f (U ∩ W) + f (U ∪ W)) = _ at h
  have hn : 0 ≤ f U + f W - (f (U ∩ W) + f (U ∪ W)) := by
    rw [h]
    apply sum_nonneg
    intro a _
    by_cases ha : a ∈ D <;> by_cases hb : betweenShoreDifferences U W (G.arcEnds a).1 (G.arcEnds a).2 <;>
      simp [x,ha,hb]
  simp only [hf] at hn
  exact_mod_cast (sub_nonneg.mp hn)

end WeightedECSS
