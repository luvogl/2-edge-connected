module

public import Solution.Exchanges.Scans
public import Solution.Exchanges.ScanIntervals
import Mathlib.Tactic

/-! Active scan labels merge distinct low-price components. A restricted
family can only spend the components it touches. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem components_card_add_of_bridges (A F : Edges G)
    (h : ∀ e ∈ F, ¬ G.joined (A ∪ F.erase e) (G.ends e).1 (G.ends e).2) :
    (G.components (A ∪ F)).card + F.card = (G.components A).card := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert e F he ih =>
    have he' := h e (mem_insert_self _ _)
    rw [erase_insert he] at he'
    have h' (f : E G) (hf : f ∈ F) :=
      h f (mem_insert_of_mem hf)
    have hF (f : E G) (hf : f ∈ F) :
        ¬ G.joined (A ∪ F.erase f) (G.ends f).1 (G.ends f).2 := by
      apply mt (joined_mono G ?_) (h' f hf)
      exact union_subset_union Subset.rfl (fun x hx =>
        mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_insert_of_mem (mem_erase.mp hx).2⟩)
    have hrec := ih hF
    have hc := G.components_insert_card (A ∪ F) e he'
    rw [union_insert,card_insert_of_notMem he]
    omega

theorem active_subset_card {D : Arcs G} {A R F : Edges G} {U : E G → ℝ}
    (hs : G.scan D A U R) (t : ℝ) (hF : F ⊆ G.active U R t) :
    (G.components (G.proj (G.cheapArcs D t) ∪ F)).card + F.card = (G.priceParts D t).card := by
  apply G.components_card_add_of_bridges
  intro e he
  apply mt (joined_mono G ?_) ((scan_invariants G D A U R hs).2 t e (hF he))
  exact union_subset_union Subset.rfl (fun x hx =>
    mem_erase.mpr ⟨(mem_erase.mp hx).1, hF (mem_erase.mp hx).2⟩)

theorem components_remain {A F : Edges G} {C : Shore G} (hC : C ∈ G.components A)
    (hF : G.cut F C = ∅) : C ∈ G.components (A ∪ F) := by
  obtain ⟨v,rfl⟩ := (mem_components_iff G _ _).mp hC
  refine (mem_components_iff G _ _).mpr ⟨v,?_⟩
  ext u
  simp only [mem_component_iff]
  refine ⟨fun h => ?_,fun h => joined_mono G subset_union_left h⟩
  have he : G.cut (A ∪ F) (G.component A v) = ∅ := by
    rw [G.cut_union,G.cut_component,hF]
    simp
  apply (mem_component_iff G _ _ _).mp
  exact ((joined_iff G _ _ _).mp h _ he).mp ((mem_component_iff G _ _ _).mpr (joined_refl G _ _))

theorem active_subset_card_le {D : Arcs G} {A R F : Edges G} {U : E G → ℝ}
    (hs : G.scan D A U R) (t : ℝ) (hF : F ⊆ G.active U R t) (I : Finset (Shore G))
    (hI : I ⊆ G.priceParts D t)
    (hcut : ∀ C ∈ G.priceParts D t \ I, G.cut F C = ∅) : F.card ≤ I.card := by
  have h := G.active_subset_card hs t hF
  have hc : G.priceParts D t \ I ⊆ G.components (G.proj (G.cheapArcs D t) ∪ F) := by
    intro C hC
    exact G.components_remain (mem_sdiff.mp hC).1 (hcut C hC)
  have he := card_sdiff_add_card_eq_card hI
  have hh := card_le_card hc
  omega

end Graph
end WeightedECSS
