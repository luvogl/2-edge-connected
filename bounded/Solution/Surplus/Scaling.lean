module

public import Model
import Solution.Surplus.TreeBackups

/-! Scale positive costs to minimum one and return the same labels in the original units. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def scaleCosts (G : Graph) (a : ℚ) (ha : 0 ≤ a) : Graph :=
  { G with c := fun e => a * G.c e, nonneg := fun e => mul_nonneg ha (G.nonneg e) }

lemma price_scaleCosts (G : Graph) (a : ℚ) (ha : 0 ≤ a) (A : Edges G) :
    (scaleCosts G a ha).price A = a * G.price A := by
  change (∑ e ∈ A, a*G.c e) = a * ∑ e ∈ A, G.c e
  rw [mul_sum]

lemma min_cost_attained (G : Graph) (hm : (univ : Edges G).Nonempty) :
    ∃ e, G.c e = G.minCost := by
  rw [Graph.minCost,dite_eq_left hm]
  obtain ⟨e,_,he⟩ := mem_image.mp (min'_mem (univ.image G.c) (hm.image G.c))
  exact ⟨e,he⟩

lemma minCost_scaleCosts (G : Graph) (a : ℚ) (ha : 0 ≤ a) (hG : (univ : Edges G).Nonempty) :
    (scaleCosts G a ha).minCost = a*G.minCost := by
  let N := scaleCosts G a ha
  obtain ⟨e,he⟩ := min_cost_attained G hG
  obtain ⟨f,hf⟩ := min_cost_attained N hG
  have hup : N.minCost ≤ a*G.c e := minCost_le N e
  have hlo : a*G.minCost ≤ a*G.c f := mul_le_mul_of_nonneg_left (minCost_le G f) ha
  exact hup.trans_eq (congrArg (a * ·) he) |>.antisymm (hlo.trans_eq hf)

lemma surplus_scaleCosts (G : Graph) (a : ℚ) (ha : 0 ≤ a) (hm : (univ : Edges G).Nonempty)
    (e : E G) : (scaleCosts G a ha).surplus.c e = a * G.surplus.c e := by
  let N := scaleCosts G a ha
  have hs := minCost_scaleCosts G a ha hm
  have hg : G.minCost ≤ G.c e := minCost_le G e
  have hn : N.minCost ≤ N.c e := minCost_le N e
  change max 0 (N.c e-N.minCost) = a*max 0 (G.c e-G.minCost)
  rw [max_eq_right (sub_nonneg.mpr hn),max_eq_right (sub_nonneg.mpr hg)]
  change a*G.c e-N.minCost = _
  rw [hs,mul_sub]

end BoundedWeights
