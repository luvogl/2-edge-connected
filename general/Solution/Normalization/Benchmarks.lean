module

public import Solution.Normalization.Cuts
import Solution.Relaxation.ClosedSets
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic

/-! The quotient and lift preserve both the integral optimum and the
minimum of the ordinary cut relaxation. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem opt_attained (h : G.feasible univ) : ∃ A, G.feasible A ∧ (G.price A : ℝ) = G.opt := by
  let opts := (univ : Edges G).powerset.filter G.feasible
  have huniv : univ ∈ opts := mem_filter.mpr ⟨mem_powerset_self _, h⟩
  obtain ⟨A, hA, hmin⟩ := exists_min_image opts G.price ⟨univ, huniv⟩
  have hf := (mem_filter.mp hA).2
  have hleast : IsLeast {v : ℝ | ∃ H, G.feasible H ∧ v = (G.price H : ℝ)} (G.price A : ℝ) := by
    refine ⟨⟨A, hf, rfl⟩, ?_⟩
    rintro _ ⟨H,hH,rfl⟩
    have hmem : H ∈ opts := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hH⟩
    exact_mod_cast hmin H hmem
  exact ⟨A,hf,hleast.csInf_eq.symm⟩

theorem opt_le_price {A : Edges G} (hA : G.feasible A) : G.opt ≤ G.price A := by
  unfold opt
  have ha : (G.price A : ℝ) ∈ {v : ℝ | ∃ H, G.feasible H ∧ v = (G.price H : ℝ)} :=
    ⟨A,hA,rfl⟩
  apply csInf_le _ ha
  refine ⟨0,?_⟩
  rintro _ ⟨B,_,rfl⟩
  exact_mod_cast (sum_nonneg (s := B) fun e _ => G.nonneg e)

theorem ordinary_minimum (hG : G.feasible univ) :
    IsLeast {v : ℝ | ∃ x, G.ordinary x ∧ v = G.z x} G.z₀ :=
  G.objective_minimum G.ordinary G.isClosed_ordinary (fun _ hx => hx.1)
    ⟨G.incidence univ,G.ordinary_incidence ⟨hG,subset_univ _⟩⟩

namespace Reduction

variable {G N : Graph} (R : Reduction G N)

theorem feasible_univ (hr : R.valid G) (hG : G.feasible univ) : N.feasible univ := by
  have h := R.feasible_project hr hG
  simpa [project] using h

theorem opt_eq (hr : R.valid G) (hG : G.feasible univ) : N.opt = G.opt := by
  obtain ⟨A,hA,hoptA⟩ := G.opt_attained hG
  obtain ⟨B,hB,hoptB⟩ := N.opt_attained (R.feasible_univ hr hG)
  apply le_antisymm
  · rw [← hoptA]
    apply (N.opt_le_price (R.feasible_project hr hA)).trans
    rw [R.price_image hr]
    exact_mod_cast (sum_le_sum_of_subset_of_nonneg
      (show (R.project A).image R.edge ⊆ A by
        intro e he
        obtain ⟨i,hi,rfl⟩ := mem_image.mp he
        exact (mem_filter.mp hi).2) (fun e _ _ => G.nonneg e))
  · rw [← hoptB, ← R.price_lift hr]
    exact G.opt_le_price (R.feasible_lift hr hB)

@[expose] def projectPoint (x : Point G) : Point N := fun i => x (R.edge i)

theorem z_projectPoint_le (hr : R.valid G) {x : Point G} (hx : G.ordinary x) :
    N.z (R.projectPoint x) ≤ G.z x := by
  unfold z spend
  have hc : (∑ e : E N, (N.c e : ℝ) * R.projectPoint x e) =
      ∑ e ∈ (univ : Edges N).image R.edge, (G.c e : ℝ) * x e := by
    rw [sum_image hr.2.1.injective.injOn]
    exact sum_congr rfl fun e _ => by rw [(hr.2.2.2.2.1 e).2.2]; rfl
  rw [hc]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun e _ _ => mul_nonneg (by exact_mod_cast G.nonneg e) (hx.1.1 e).1)

theorem ordinary_projectPoint (hr : R.valid G) {x : Point G} (hx : G.ordinary x) :
    N.ordinary (R.projectPoint x) := by
  refine ⟨⟨fun i => hx.1.1 (R.edge i),?_⟩,?_⟩
  · intro S hS
    have h := hx.1.2 _ (R.pullback_proper hr hS)
    have he : R.project (univ : Edges G) = univ := by simp [project]
    rw [← R.cut_project hr univ S,he] at h
    simpa only [mass,sum_image hr.2.1.injective.injOn,projectPoint] using h
  · intro e he
    exact hx.2 (R.edge e) ((R.free_iff_free hr e).mp he)

@[expose] def liftPoint (x : Point N) : Point G := fun e =>
  if h : e ∈ (univ : Edges N).image R.edge then
    x (Classical.choose (mem_image.mp h))
  else if e ∈ G.free then 1 else 0

theorem liftPoint_at_edge (hr : R.valid G) (x : Point N) (e : E N) :
    R.liftPoint x (R.edge e) = x e := by
  have he : R.edge e ∈ (univ : Edges N).image R.edge := mem_image_of_mem _ (mem_univ _)
  rw [liftPoint,dite_eq_left he]
  exact congrArg x (hr.2.1.injective (Classical.choose_spec (mem_image.mp he)).2)

theorem z_liftPoint (hr : R.valid G) (x : Point N) : G.z (R.liftPoint x) = N.z x := by
  unfold z spend
  let A := (univ : Edges N).image R.edge
  have hs : (∑ e, (G.c e : ℝ) * R.liftPoint x e) =
      ∑ e ∈ A, (G.c e : ℝ) * R.liftPoint x e := by
    symm
    apply sum_subset (subset_univ A)
    intro e _ he
    change e ∉ (univ : Edges N).image R.edge at he
    rw [liftPoint,dite_eq_right he]
    split
    · rename_i hf
      rw [(G.mem_free_iff e).mp hf]
      simp
    · simp
  rw [hs,sum_image hr.2.1.injective.injOn]
  exact sum_congr rfl fun e _ => by rw [R.liftPoint_at_edge hr,(hr.2.2.2.2.1 e).2.2]

theorem ordinary_liftPoint (hr : R.valid G) {x : Point N} (hx : N.ordinary x) :
    G.ordinary (R.liftPoint x) := by
  let y := R.liftPoint x
  have hbox (e : E G) : y e ∈ Set.Icc (0:ℝ) 1 := by
    change R.liftPoint x e ∈ Set.Icc (0:ℝ) 1
    by_cases h : e ∈ (univ : Edges N).image R.edge
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      rw [R.liftPoint_at_edge hr]
      exact hx.1.1 i
    · rw [liftPoint,dite_eq_right h]
      split <;> simp
  have hfree (e : E G) (he : e ∈ G.free) : y e = 1 := by
    change R.liftPoint x e = 1
    by_cases h : e ∈ (univ : Edges N).image R.edge
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      rw [R.liftPoint_at_edge hr]
      exact hx.2 i ((R.free_iff_free hr i).mpr he)
    · rw [liftPoint,dite_eq_right h,ite_eq_left he]
  refine ⟨⟨hbox,?_⟩,hfree⟩
  intro U hU
  by_cases hsmall : 2 ≤ (G.cut G.free U).card
  · have hs : G.mass y (G.cut G.free U) = ((G.cut G.free U).card : ℝ) := by
      calc
        _ = ∑ _ ∈ G.cut G.free U, (1 : ℝ) :=
          sum_congr rfl fun e he => hfree e ((mem_cut_iff G _ _ _).mp he).1
        _ = _ := by simp
    have hb := sum_le_sum_of_subset_of_nonneg (cut_mono G (subset_univ G.free) U) (fun e _ _ => (hbox e).1)
    change G.mass y (G.cut G.free U) ≤ G.mass y (G.cut univ U) at hb
    rw [hs] at hb
    exact (by exact_mod_cast hsmall : (2 : ℝ) ≤ (G.cut G.free U).card).trans hb
  · let S := U.image R.vertex
    have hS : R.pullback S = U := R.pullback_image_of_small_cut hr U hsmall
    have hSn : N.proper S := by
      obtain ⟨u,hu⟩ := hU.1
      refine ⟨⟨R.vertex u, mem_image_of_mem _ hu⟩, fun h => hU.2 ?_⟩
      apply eq_univ_of_forall
      intro w
      exact hS ▸ (R.mem_pullback).mpr (h.symm ▸ mem_univ (R.vertex w))
    have h := hx.1.2 S hSn
    have he : R.project (univ : Edges G) = univ := by simp [project]
    change 2 ≤ G.mass y (G.cut univ U)
    rw [← hS,← R.cut_project hr univ S,he,mass,sum_image hr.2.1.injective.injOn]
    simpa only [y,R.liftPoint_at_edge hr,mass] using h

theorem z₀_eq (hr : R.valid G) (hG : G.feasible univ) : N.z₀ = G.z₀ := by
  have hN := N.ordinary_minimum (R.feasible_univ hr hG)
  have hM := G.ordinary_minimum hG
  obtain ⟨x,hx,hxz⟩ := hM.1
  obtain ⟨y,hy,hyz⟩ := hN.1
  have hproj := hN.2 ⟨R.projectPoint x,R.ordinary_projectPoint hr hx,rfl⟩
  have hlift := hM.2 ⟨R.liftPoint y,R.ordinary_liftPoint hr hy,rfl⟩
  rw [R.z_liftPoint hr, ← hyz] at hlift
  exact le_antisymm (hproj.trans ((R.z_projectPoint_le hr hx).trans_eq hxz.symm)) hlift

end Reduction
end WeightedECSS.Graph
