module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Relaxation.IntegralPoints

/-! Approximate cut and thin-feasible points from above by rational guides. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

private lemma exists_coordinate_guide (x : ℝ) (hx : x ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, x ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ (q : ℝ) ≤ x+ε := by
  rcases hx.eq_or_lt with rfl | h
  · exact ⟨1,by norm_num,by norm_num,by norm_num; linarith⟩
  · obtain ⟨q,hq,hmin⟩ := exists_rat_btwn (lt_min h (by linarith : x < x+ε))
    exact ⟨q,hq.le,(lt_min_iff.mp hmin).1.le,(lt_min_iff.mp hmin).2.le⟩

lemma exists_rational_guide_above (K : ℚ) (x : Point G) (hx : G.cutFeasible x) (ht : G.thinFeasible K x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Guide G, G.cutFeasible (realPoint g) ∧ G.thinFeasible K (realPoint g) ∧
      G.z (realPoint g) ≤ G.z x + ε := by
  classical
  let p := (G.price G.links : ℝ)
  have hp : 0 ≤ p := by
    change (0 : ℝ) ≤ (G.price G.links : ℝ)
    exact_mod_cast (sum_nonneg fun e _ => G.nonneg e : 0 ≤ G.price G.links)
  let δ := ε/(1+p)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hcap := (cutFeasible_iff_capacity G x).mp hx
  choose q hq using fun e : G.links => exists_coordinate_guide (x e) (hcap.1 e e.property).2 hδ
  let g : Guide G := fun e => if he : e ∈ G.links then q ⟨e,he⟩ else 0
  have hg (e : E G) (he : e ∈ G.links) :
      x e ≤ realPoint g e ∧ realPoint g e ≤ 1 ∧ realPoint g e ≤ x e+δ := by
    simpa only [realPoint,g,dite_eq_left he] using hq ⟨e,he⟩
  refine ⟨g,?_,?_,?_⟩
  · apply (cutFeasible_iff_capacity G (realPoint g)).mpr
    refine ⟨fun e he => ⟨(hcap.1 e he).1.trans (hg e he).1,(hg e he).2.1⟩,fun S hS => ?_⟩
    exact (hcap.2 S hS).trans (add_le_add le_rfl
      (sum_le_sum fun e he => (hg e ((mem_cut_iff G _ _ e).mp he).1).1))
  · intro T hT r U hU
    refine (ht T hT r U hU).trans (sum_le_sum fun e he => ?_)
    exact mul_le_mul_of_nonneg_left (hg e (mem_sdiff.mp he).1).1 (by exact_mod_cast G.nonneg e)
  · have hz : G.z (realPoint g) ≤ G.z x + δ*p := by
      calc
        _ ≤ ∑ e ∈ G.links, (G.c e:ℝ)*(x e+δ) :=
          sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hg e he).2.2 (by exact_mod_cast G.nonneg e)
        _ = _ := by simp [z,spend,p,price,mul_add, sum_add_distrib, ← sum_mul,mul_comm δ]
    have he : δ*(1+p) = ε := div_mul_cancel₀ _ (by linarith)
    apply hz.trans
    linarith

end BoundedWeights.Graph
