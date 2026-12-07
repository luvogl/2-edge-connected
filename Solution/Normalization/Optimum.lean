module

public import Model
import Solution.Normalization.Cuts
import Solution.Normalization.Projection
import Solution.Relaxation.IntegralPoints

/-! The reductions preserve the integral optimum up to the recorded scale. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

lemma opt_attained (h : G.feasible univ) : ∃ A, G.feasible A ∧ (G.price A : ℝ) = G.opt := by
  classical
  let opts := (univ : Edges G).powerset.filter G.feasible
  have huniv : univ ∈ opts := mem_filter.mpr ⟨mem_powerset_self _, h⟩
  obtain ⟨A, hA, hmin⟩ := exists_min_image opts G.price ⟨univ, huniv⟩
  have hf := (mem_filter.mp hA).2
  have hleast : IsLeast {v : ℝ | ∃ H, G.feasible H ∧ v = (G.price H : ℝ)} (G.price A : ℝ) := by
    refine ⟨⟨A, hf, rfl⟩, ?_⟩
    intro v hv
    obtain ⟨H, hH, rfl⟩ := hv
    have hmem : H ∈ opts := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hH⟩
    exact_mod_cast hmin H hmem
  exact ⟨A, hf, hleast.csInf_eq.symm⟩

lemma opt_le_price {A : Edges G} (hA : G.feasible A) : G.opt ≤ G.price A := by
  unfold opt
  have ha : (G.price A : ℝ) ∈ {v : ℝ | ∃ H, G.feasible H ∧ v = (G.price H : ℝ)} := ⟨A, hA, rfl⟩
  apply csInf_le _ ha
  refine ⟨0, ?_⟩
  intro x hx
  obtain ⟨B, _, rfl⟩ := hx
  exact_mod_cast (sum_nonneg (s := B) fun e _ => G.nonneg e)

lemma opt_purchase_attained (h : G.feasible univ) : ∃ A, G.purchase A ∧ (G.price A : ℝ) = G.opt := by
  obtain ⟨B, hf, hprice⟩ := opt_attained G h
  have hcov : B ⊆ G.free ∪ (B ∩ G.links) := by
    intro e he
    by_cases hF : e ∈ G.free
    · exact mem_union_left _ hF
    · exact mem_union_right _ (mem_inter.mpr ⟨he, mem_sdiff.mpr ⟨mem_univ _, hF⟩⟩)
  have hp := feasible_mono G hcov hf
  have hle : (G.price (B ∩ G.links) : ℝ) ≤ G.price B := by
    exact_mod_cast (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun e _ _ => G.nonneg e))
  have hge := opt_le_price G hp
  rw [price_union_free G] at hge
  exact ⟨B ∩ G.links, ⟨inter_subset_right, hp⟩, le_antisymm (hle.trans_eq hprice) hge⟩

namespace Reduction

variable {G N : Graph} (R : Reduction G N)

lemma opt_eq_scaled (hr : R.valid G) (hG : G.feasible univ) : N.opt = (R.scale : ℝ) * G.opt := by
  have hscale : (0 : ℝ) ≤ R.scale := by exact_mod_cast hr.2.2.1.le
  obtain ⟨A, ha, heq⟩ := opt_attained G hG
  obtain ⟨P, hp, hprice⟩ := feasible_project R hr ha
  have hup := opt_le_price N hp.2
  rw [price_union_free N] at hup
  have hcast : (N.price P : ℝ) ≤ (R.scale : ℝ) * G.price A := by exact_mod_cast hprice
  have hN := feasible_mono N (subset_univ _) hp.2
  obtain ⟨Q, hQ, hopt⟩ := opt_purchase_attained N hN
  have hlo : (R.scale : ℝ) * G.opt ≤ (N.price Q : ℝ) := by
    have heq' : (R.scale : ℝ) * (G.price (R.liftEdges G Q) : ℝ) = N.price Q := by
      exact_mod_cast price_lift R hr Q
    exact (mul_le_mul_of_nonneg_left (opt_le_price G (feasible_lift R hr hQ)) hscale).trans_eq heq'
  exact le_antisymm (hup.trans (hcast.trans_eq (congrArg ((R.scale : ℝ)*·) heq))) (hlo.trans_eq hopt)

end Reduction
end BoundedWeights.Graph
