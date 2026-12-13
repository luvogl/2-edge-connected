module

public import Solution.Normalization.Benchmarks
import Solution.Optimization.SpanningTree
import Solution.Optimization.PriceIntegral
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic

/-! No component rank changes when the robust free components are
contracted at a nonnegative price threshold. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS.Graph.Reduction

variable {G N : Graph} (R : Reduction G N)

theorem joined_project_iff (hr : R.valid G) {A : Edges G} (hA : G.free ⊆ A) (u v : V G) :
    N.joined (R.project A) (R.vertex u) (R.vertex v) ↔ G.joined A u v := by
  classical
  rw [joined_iff,joined_iff]
  constructor
  · intro hn S hs
    let T := S.image R.vertex
    have hS : R.pullback T = S := by
      apply R.pullback_image_of_small_cut hr
      have h := cut_mono G hA S
      rw [hs] at h
      rw [subset_empty.mp h,card_empty]
      decide
    have hc : N.cut (R.project A) T = ∅ := by
      rw [← card_eq_zero,← card_image_of_injective (N.cut (R.project A) T) hr.2.1.injective,
        R.cut_project hr,hS,hs,card_empty]
    rw [← hS, R.mem_pullback, R.mem_pullback]
    exact hn T hc
  · intro hg S hs
    have hc : G.cut A (R.pullback S) = ∅ := by
      rw [← R.cut_project hr,hs,image_empty]
    simpa only [R.mem_pullback] using hg (R.pullback S) hc

private theorem component_image (hr : R.valid G) {A : Edges G} (hA : G.free ⊆ A) (u : V G) :
    (G.component A u).image R.vertex = N.component (R.project A) (R.vertex u) := by
  classical
  ext v
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact (mem_component_iff N _ _ _).mpr
      ((R.joined_project_iff hr hA u w).mpr ((mem_component_iff G _ _ _).mp hw))
  · intro h
    obtain ⟨w,rfl⟩ := hr.1 v
    exact mem_image.mpr ⟨w,(mem_component_iff G _ _ _).mpr
      ((R.joined_project_iff hr hA u w).mp ((mem_component_iff N _ _ _).mp h)),rfl⟩

theorem components_card_project (hr : R.valid G) {A : Edges G} (hA : G.free ⊆ A) :
    (N.components (R.project A)).card = (G.components A).card := by
  classical
  have he : N.components (R.project A) = (G.components A).image (fun C => C.image R.vertex) := by
    ext C
    constructor
    · intro h
      obtain ⟨u,rfl⟩ := (mem_components_iff N _ _).mp h
      obtain ⟨v,rfl⟩ := hr.1 u
      rw [← R.component_image hr hA]
      exact mem_image_of_mem _ ((mem_components_iff G A _).mpr ⟨v,rfl⟩)
    · intro h
      obtain ⟨D,hD,rfl⟩ := mem_image.mp h
      obtain ⟨v,rfl⟩ := (mem_components_iff G A _).mp hD
      rw [R.component_image hr hA]
      exact (mem_components_iff N _ _).mpr ⟨R.vertex v,rfl⟩
  rw [he]
  apply card_image_of_injOn
  intro C hC D hD h
  obtain ⟨u,rfl⟩ := (mem_components_iff G A _).mp hC
  obtain ⟨v,rfl⟩ := (mem_components_iff G A _).mp hD
  change (G.component A u).image R.vertex = (G.component A v).image R.vertex at h
  rw [R.component_image hr hA, R.component_image hr hA] at h
  exact (component_eq_iff G A _ _).mpr ((R.joined_project_iff hr hA _ _).mp
    ((component_eq_iff N _ _ _).mp h))

theorem components_card_price (hr : R.valid G) {w : ℝ} (hw : 0 ≤ w) :
    (N.components (univ.filter fun e => (N.c e : ℝ) ≤ w)).card =
    (G.components (univ.filter fun e => (G.c e : ℝ) ≤ w)).card := by
  let A := (univ : Edges G).filter fun e => (G.c e : ℝ) ≤ w
  have hfree : G.free ⊆ A := by
    intro e he
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [(G.mem_free_iff e).mp he,Rat.cast_zero]
    exact hw
  have he : R.project A = (univ : Edges N).filter (fun e => (N.c e : ℝ) ≤ w) := by
    ext e
    simp [project,A,(hr.2.2.2.2.1 e).2.2]
  rw [← he, R.components_card_project hr hfree]

private theorem mst_eq_mass (G : Graph) {T : Edges G} (hT : G.tree T)
    (hmin : ∀ S, G.tree S → G.mass (fun e => (G.c e : ℝ)) T ≤ G.mass (fun e => (G.c e : ℝ)) S) :
    G.mst G.c = G.mass (fun e => (G.c e : ℝ)) T := by
  apply IsLeast.csInf_eq
  refine ⟨⟨T,hT,?_⟩,?_⟩
  · simp [cost,mass,Rat.cast_sum]
  · rintro _ ⟨S,hS,rfl⟩
    simpa only [cost,Rat.cast_sum,mass] using hmin S hS

theorem mst_eq (hr : R.valid G) (hn : 1 ≤ G.n) (hG : G.feasible univ) :
    N.mst N.c = G.mst G.c := by
  have hu : 0 < G.n := by omega
  have hv : 0 < N.n := (R.vertex ⟨0,hu⟩).isLt |> fun h => by omega
  let d : Point G := fun e => G.c e
  let e : Point N := fun i => N.c i
  have hGn : ∀ f, 0 ≤ d f := fun f => by change 0 ≤ (G.c f : ℝ); exact_mod_cast G.nonneg f
  have hNn : ∀ f, 0 ≤ e f := fun f => by change 0 ≤ (N.c f : ℝ); exact_mod_cast N.nonneg f
  have hGboxed := (G.ordinary_incidence ⟨hG,subset_univ _⟩).1
  have hNboxed := (N.ordinary_incidence ⟨R.feasible_univ hr hG,subset_univ _⟩).1
  obtain ⟨T,_,hT,hOpt,hTail⟩ := G.exists_minimum_price_tree univ d hGn hu (G.joined_univ_of_boxed hGboxed)
  obtain ⟨S,_,hS,hOpt',hTail'⟩ := N.exists_minimum_price_tree univ e hNn hv (N.joined_univ_of_boxed hNboxed)
  have heG : G.mst G.c = G.mass d T := mst_eq_mass G hT (fun U hU => hOpt U (subset_univ _) hU)
  have heN : N.mst N.c = N.mass e S := mst_eq_mass N hS (fun U hU => hOpt' U (subset_univ _) hU)
  have hs : ∀ f ∈ S, e f ∈ G.priceSteps := by
    intro f _
    change (N.c f : ℝ) ∈ G.priceSteps
    rw [(hr.2.2.2.2.1 f).2.2]
    exact mem_image_of_mem _ (mem_univ _)
  rw [heG,heN,
    G.mass_priceIntegral d T G.priceSteps G.priceSteps_nonneg (fun f _ => mem_image_of_mem _ (mem_univ f)),
    N.mass_priceIntegral e S G.priceSteps G.priceSteps_nonneg hs]
  apply sum_congr rfl
  intro w _
  rw [hTail,hTail']
  have h := R.components_card_price hr (PriceIntegral.lo_le_previous G.priceSteps 0 w)
  dsimp only [d,e] at *
  rw [h]

end WeightedECSS.Graph.Reduction
