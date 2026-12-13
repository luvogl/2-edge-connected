module

public import Solution.Banks.ComponentQuotient
public import Solution.Graph.ShoreGraph
import Solution.Graph.Connectivity
import Solution.Graph.RobustConnectivity
import Mathlib.Tactic

/-! Contract a set of labels into its connected components and retain all physical edge indices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def componentRoots (B : Edges G) : Shore G := univ.image (G.componentRoot B)

theorem componentRoot_mem_roots (B : Edges G) (v : V G) : G.componentRoot B v ∈ G.componentRoots B :=
  mem_image.mpr ⟨v,mem_univ _,rfl⟩

theorem componentRoots_pos (B : Edges G) (hG : 0 < G.n) : 0 < (G.componentRoots B).card :=
  card_pos.mpr ⟨_,G.componentRoot_mem_roots B ⟨0,hG⟩⟩

@[reducible, expose] def denseComponents (B : Edges G) (hG : 0 < G.n) : Graph :=
  (G.componentGraph B).shoreGraph (G.componentRoots B) (G.componentRoots_pos B hG)

@[expose] def denseComponent (B : Edges G) (hG : 0 < G.n) (v : V G) : V (G.denseComponents B hG) :=
  G.shoreIndex (G.componentRoots B) (G.componentRoots_pos B hG) (G.componentRoot B v)

theorem denseComponent_eq_iff (B : Edges G) (hG : 0 < G.n) (u v : V G) :
    G.denseComponent B hG u = G.denseComponent B hG v ↔ G.joined B u v := by
  rw [← G.componentRoot_eq_iff B]
  constructor
  · intro h
    simpa only [denseComponent,G.shoreVertex_shoreIndex _ _ (G.componentRoot_mem_roots B _)] using
      congrArg (G.shoreVertex (G.componentRoots B)) h
  · intro h
    simp only [denseComponent,h]

theorem denseComponent_surjective (B : Edges G) (hG : 0 < G.n) : Function.Surjective (G.denseComponent B hG) := by
  intro u
  obtain ⟨v,_,hv⟩ := mem_image.mp (G.shoreVertex_mem (G.componentRoots B) u)
  exact ⟨v,by rw [denseComponent,hv,G.shoreIndex_shoreVertex]⟩

@[expose] def denseLift (B : Edges G) (hG : 0 < G.n) (S : Shore (G.denseComponents B hG)) : Shore G :=
  univ.filter fun v => G.denseComponent B hG v ∈ S

theorem mem_denseLift_iff (B : Edges G) (hG : 0 < G.n) (S : Shore (G.denseComponents B hG)) (v : V G) :
    v ∈ G.denseLift B hG S ↔ G.denseComponent B hG v ∈ S := by simp [denseLift]

theorem denseLift_cut (B : Edges G) (hG : 0 < G.n) (A : Edges G) (S : Shore (G.denseComponents B hG)) :
    (G.denseComponents B hG).cut A S = G.cut A (G.denseLift B hG S) := by
  ext e
  simp only [mem_cut_iff,mem_denseLift_iff]
  rfl

theorem denseLift_flat (B : Edges G) (hG : 0 < G.n) (S : Shore (G.denseComponents B hG)) :
    G.cut B (G.denseLift B hG S) = ∅ := by
  apply (G.cut_eq_empty_iff _ _).mpr
  intro f hf
  rw [mem_denseLift_iff,mem_denseLift_iff,(G.denseComponent_eq_iff B hG _ _).mpr (G.joined_of_mem hf)]

theorem denseLift_image (B : Edges G) (hG : 0 < G.n) (S : Shore G) (hS : G.cut B S = ∅) :
    G.denseLift B hG (S.image (G.denseComponent B hG)) = S := by
  ext v
  rw [mem_denseLift_iff,mem_image]
  refine ⟨fun ⟨u,hu,huv⟩ => ?_,fun hv => ⟨v,hv,rfl⟩⟩
  exact ((G.joined_iff _ _ _).mp ((G.denseComponent_eq_iff B hG _ _).mp huv) S hS).mp hu

theorem denseLift_proper (B : Edges G) (hG : 0 < G.n) {S : Shore (G.denseComponents B hG)}
    (hS : (G.denseComponents B hG).proper S) : G.proper (G.denseLift B hG S) := by
  obtain ⟨u,hu⟩ := hS.1
  obtain ⟨v,hv⟩ := G.denseComponent_surjective B hG u
  refine ⟨⟨v,(G.mem_denseLift_iff B hG S v).mpr (hv.symm ▸ hu)⟩,fun h => hS.2 ?_⟩
  apply eq_univ_of_forall
  intro w
  obtain ⟨z,hz⟩ := G.denseComponent_surjective B hG w
  exact hz ▸ (G.mem_denseLift_iff B hG S z).mp (h.symm ▸ mem_univ z)

theorem denseComponents_joined (B : Edges G) (hG : 0 < G.n) (A : Edges G) (u v : V G) :
    (G.denseComponents B hG).joined A (G.denseComponent B hG u) (G.denseComponent B hG v) ↔
      G.joined (B ∪ A) u v := by
  constructor
  · intro h S hs
    by_cases hB : G.cut B S = ∅
    · have he := G.denseLift_image B hG S hB
      have hsep : (G.denseComponents B hG).separates (S.image (G.denseComponent B hG))
          (G.denseComponent B hG u) (G.denseComponent B hG v) := by
        simpa only [separates,← G.mem_denseLift_iff,he] using hs
      have hc := h _ hsep
      rw [G.denseLift_cut,he] at hc
      simpa only [G.cut_union,hB,empty_union] using hc
    · exact (nonempty_iff_ne_empty.mpr hB).mono (G.cut_mono subset_union_left S)
  · intro h S hs
    have hsep : G.separates (G.denseLift B hG S) u v := by
      simpa only [separates,G.mem_denseLift_iff] using hs
    have hc := h _ hsep
    rw [G.cut_union,G.denseLift_flat,empty_union] at hc
    simpa only [G.denseLift_cut] using hc

theorem denseComponents_boxed (B : Edges G) (hG : 0 < G.n) (x : Point G) (hx : G.boxed x) :
    (G.denseComponents B hG).boxed x := by
  refine ⟨hx.1,fun S hS => ?_⟩
  rw [mass,G.denseLift_cut]
  exact hx.2 _ (G.denseLift_proper B hG hS)

theorem denseLift_component (B : Edges G) (hG : 0 < G.n) (A : Edges G) (u : V G) :
    G.denseLift B hG ((G.denseComponents B hG).component A (G.denseComponent B hG u)) =
      G.component (B ∪ A) u := by
  ext v
  rw [mem_denseLift_iff,mem_component_iff,mem_component_iff,G.denseComponents_joined]

theorem denseComponent_image_lift (B : Edges G) (hG : 0 < G.n) (S : Shore (G.denseComponents B hG)) :
    (G.denseLift B hG S).image (G.denseComponent B hG) = S := by
  ext u
  rw [mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (G.mem_denseLift_iff B hG S v).mp hv
  · intro hu
    obtain ⟨v,rfl⟩ := G.denseComponent_surjective B hG u
    exact ⟨v,(G.mem_denseLift_iff B hG S v).mpr hu,rfl⟩

theorem denseComponents_component (B : Edges G) (hG : 0 < G.n) (A : Edges G) (u : V G) :
    (G.denseComponents B hG).component A (G.denseComponent B hG u) =
      (G.component (B ∪ A) u).image (G.denseComponent B hG) := by
  rw [← G.denseLift_component B hG A u,G.denseComponent_image_lift]

theorem denseComponents_components (B : Edges G) (hG : 0 < G.n) (A : Edges G) :
    (G.denseComponents B hG).components A = (G.components (B ∪ A)).image (fun S => S.image (G.denseComponent B hG)) := by
  ext S
  constructor
  · intro hS
    obtain ⟨u,rfl⟩ := ((G.denseComponents B hG).mem_components_iff _ _).mp hS
    obtain ⟨v,rfl⟩ := G.denseComponent_surjective B hG u
    exact mem_image.mpr ⟨_,(G.mem_components_iff _ _).mpr ⟨v,rfl⟩,(G.denseComponents_component B hG A v).symm⟩
  · intro hS
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
    obtain ⟨v,rfl⟩ := (G.mem_components_iff _ _).mp hT
    rw [← G.denseComponents_component B hG A v]
    exact ((G.denseComponents B hG).mem_components_iff _ _).mpr ⟨_,rfl⟩

theorem denseComponent_image_injOn (B : Edges G) (hG : 0 < G.n) (A : Edges G) :
    Set.InjOn (fun S : Shore G => S.image (G.denseComponent B hG)) ↑(G.components (B ∪ A)) := by
  intro S hs T ht he
  obtain ⟨u,rfl⟩ := (G.mem_components_iff _ _).mp hs
  obtain ⟨v,rfl⟩ := (G.mem_components_iff _ _).mp ht
  simpa only [← G.denseComponents_component B hG A,G.denseLift_component] using
    congrArg (G.denseLift B hG) he

theorem denseComponents_forest_iff (B : Edges G) (hG : 0 < G.n) (A : Edges G) :
    (G.denseComponents B hG).forest A ↔ ∀ e ∈ A, ¬ G.joined (B ∪ A.erase e) (G.ends e).1 (G.ends e).2 := by
  simp only [forest,bridge]
  constructor <;> intro H e he
  · exact fun h => (H e he).2 ((G.denseComponents_joined B hG _ _ _).mpr h)
  · exact ⟨he,fun h => H e he ((G.denseComponents_joined B hG _ _ _).mp h)⟩

theorem denseLift_singleton (B : Edges G) (hG : 0 < G.n) (u : V G) :
    G.denseLift B hG {G.denseComponent B hG u} = G.component B u := by
  ext v
  rw [mem_denseLift_iff,mem_singleton,G.denseComponent_eq_iff,mem_component_iff]
  exact ⟨fun h => G.joined_symm h,fun h => G.joined_symm h⟩

theorem denseComponents_degree (B : Edges G) (hG : 0 < G.n) (A : Edges G) (u : V G) :
    (G.denseComponents B hG).degree A (G.denseComponent B hG u) = (G.cut A (G.component B u)).card := by
  rw [degree,G.denseLift_cut,G.denseLift_singleton]

end WeightedECSS.Graph
