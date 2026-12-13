module

public import Solution.Graph.Connectivity
import Mathlib.Tactic.Ring

/-! Cut mass across a collection of disjoint vertex blocks. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

/-- Each label joins distinct blocks. Its incidence is counted twice inside
the union of selected blocks and once on the boundary. -/
theorem sum_cut_blocks (G : Graph) (blocks : Finset (Shore G)) (A : Edges G)
    (hdis : ∀ v ∈ blocks, ∀ w ∈ blocks, v ≠ w → Disjoint v w)
    (hends : ∀ e ∈ A, ∃ v ∈ blocks, ∃ w ∈ blocks, v ≠ w ∧
      (G.ends e).1 ∈ v ∧ (G.ends e).2 ∈ w)
    (U : Finset (Shore G)) (hU : U ⊆ blocks) (x : Point G) :
    (∑ v ∈ U, G.mass x (G.cut A v)) =
      2 * G.mass x (G.internal A (U.biUnion id)) +
        G.mass x (G.cut A (U.biUnion id)) := by
  classical
  simp only [mass, cut, internal, sum_filter, mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  obtain ⟨A,hA,B,hB,hAB,h₁,h₂⟩ := hends e he
  have ha (v : Shore G) (hv : v ∈ U) : ((G.ends e).1 ∈ v ↔ v = A) := by
    refine ⟨?_, fun h => h ▸ h₁⟩
    intro hm
    by_contra hne
    exact (disjoint_left.mp (hdis v (hU hv) A hA hne)) hm h₁
  have hb (v : Shore G) (hv : v ∈ U) : ((G.ends e).2 ∈ v ↔ v = B) := by
    refine ⟨?_, fun h => h ▸ h₂⟩
    intro hm
    by_contra hne
    exact (disjoint_left.mp (hdis v (hU hv) B hB hne)) hm h₂
  have hx₁ : (G.ends e).1 ∈ U.biUnion id ↔ A ∈ U := by
    simp only [mem_biUnion, id_eq]
    exact ⟨fun ⟨v,hv,hm⟩ => (ha v hv).mp hm ▸ hv, fun h => ⟨A,h,h₁⟩⟩
  have hx₂ : (G.ends e).2 ∈ U.biUnion id ↔ B ∈ U := by
    simp only [mem_biUnion, id_eq]
    exact ⟨fun ⟨v,hv,hm⟩ => (hb v hv).mp hm ▸ hv, fun h => ⟨B,h,h₂⟩⟩
  have hcounts : (∑ v ∈ U, if ¬ ((G.ends e).1 ∈ v ↔ (G.ends e).2 ∈ v) then x e else 0) =
      (∑ v ∈ U, if v = A then x e else 0) + (∑ v ∈ U, if v = B then x e else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    simp only [ha v hv,hb v hv]
    by_cases hva : v = A <;> by_cases hvb : v = B
    · exact (hAB (hva.symm.trans hvb)).elim
    all_goals simp [hva,hvb,hAB,hAB.symm]
  simp only [hcounts, sum_ite_eq', hx₁, hx₂]
  by_cases hAu : A ∈ U <;> by_cases hBu : B ∈ U <;> simp [hAu,hBu,two_mul]

theorem components_disjoint (G : Graph) (A : Edges G) :
    ∀ C ∈ G.components A, ∀ D ∈ G.components A, C ≠ D → Disjoint C D := by
  intro C hC D hD hne
  obtain ⟨u,rfl⟩ := (mem_components_iff G A C).mp hC
  obtain ⟨v,rfl⟩ := (mem_components_iff G A D).mp hD
  apply disjoint_left.mpr
  intro w hu hv
  exact hne ((component_eq_iff G A u v).mpr
    (joined_trans G ((mem_component_iff G A u w).mp hu)
      (joined_symm G ((mem_component_iff G A v w).mp hv))))

theorem components_biUnion (G : Graph) (A : Edges G) :
    (G.components A).biUnion id = univ := by
  classical
  apply eq_univ_of_forall
  intro v
  exact mem_biUnion.mpr ⟨G.component A v, (mem_components_iff G _ _).mpr ⟨v,rfl⟩,
    (mem_component_iff G _ _ _).mpr (joined_refl G A v)⟩

theorem components_nonempty (G : Graph) (A : Edges G) {C : Shore G}
    (hC : C ∈ G.components A) : C.Nonempty := by
  obtain ⟨v,rfl⟩ := (mem_components_iff G _ _).mp hC
  exact ⟨v,(mem_component_iff G _ _ _).mpr (joined_refl G A v)⟩

/-- Labels joining different components of the installed edge set. -/
def crossingLabels (G : Graph) (A : Edges G) : Edges G :=
  univ.filter fun e => ¬ G.joined A (G.ends e).1 (G.ends e).2

@[simp] theorem mem_crossingLabels (G : Graph) (A : Edges G) (e : E G) :
    e ∈ G.crossingLabels A ↔ ¬ G.joined A (G.ends e).1 (G.ends e).2 := by
  simp [crossingLabels]

theorem crossingLabels_ends (G : Graph) (A : Edges G) :
    ∀ e ∈ G.crossingLabels A, ∃ v ∈ G.components A, ∃ w ∈ G.components A, v ≠ w ∧
      (G.ends e).1 ∈ v ∧ (G.ends e).2 ∈ w := by
  intro e he
  let v := (G.ends e).1
  let w := (G.ends e).2
  exact ⟨G.component A v, (mem_components_iff G _ _).mpr ⟨v,rfl⟩,
    G.component A w, (mem_components_iff G _ _).mpr ⟨w,rfl⟩,
    fun h => (mem_filter.mp he).2 ((component_eq_iff G _ _ _).mp h),
    (mem_component_iff G _ _ _).mpr (joined_refl G A v),
    (mem_component_iff G _ _ _).mpr (joined_refl G A w)⟩

theorem cut_crossingLabels (G : Graph) (A : Edges G) (B : Finset (Shore G))
    (hB : B ⊆ G.components A) :
    G.cut (G.crossingLabels A) (B.biUnion id) = G.cut univ (B.biUnion id) := by
  classical
  refine Subset.antisymm (cut_mono G (subset_univ _) _) ?_
  intro e he
  refine (mem_cut_iff G _ _ _).mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
    (mem_cut_iff G _ _ _).mp he |>.2⟩
  intro hjoin
  apply ((mem_cut_iff G _ _ _).mp he).2
  simp only [mem_biUnion, id_eq]
  have hs (C : Shore G) (hC : C ∈ B) :
      ((G.ends e).1 ∈ C ↔ (G.ends e).2 ∈ C) := by
    obtain ⟨v,rfl⟩ := (mem_components_iff G _ _).mp (hB hC)
    simp only [mem_component_iff]
    exact ⟨fun h => joined_trans G h hjoin, fun h => joined_trans G h (joined_symm G hjoin)⟩
  exact ⟨fun ⟨C,hC,h⟩ => ⟨C,hC,(hs C hC).mp h⟩, fun ⟨C,hC,h⟩ => ⟨C,hC,(hs C hC).mpr h⟩⟩

theorem cut_crossingLabels_component (G : Graph) (A : Edges G) (C : Shore G)
    (hC : C ∈ G.components A) :
    G.cut (G.crossingLabels A) C = G.cut univ C := by
  simpa only [singleton_biUnion, id_eq] using
    G.cut_crossingLabels A {C} (singleton_subset_iff.mpr hC)

end WeightedECSS.Graph
