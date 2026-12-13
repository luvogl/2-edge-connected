module

public import Solution.Graph.RobustContraction
public import Solution.Banks.ComponentCandidates
import Solution.Graph.Connectivity
import Solution.Graph.RobustConnectivity
import Mathlib.Tactic

/-! Collapse robust classes while retaining the old bridges between them. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def protectedPart (A : Edges G) : Edges G :=
  A.filter fun e => G.protectedLabel A e

theorem mem_protectedPart (A : Edges G) (e : E G) :
    e ∈ G.protectedPart A ↔ e ∈ A ∧ G.protectedLabel A e := mem_filter

theorem protectedPart_joined (A : Edges G) (u v : V G) :
    G.joined (G.protectedPart A) u v ↔ G.robust A u v := by
  have h : G.protectedPart A = A.filter (fun e => ¬ G.bridge A e) := by
    ext e
    simp only [protectedPart,mem_filter]
    exact and_congr_right (fun he => G.robust_ends_iff_not_bridge he)
  rw [h,G.joined_nonbridges_iff_robust]

theorem quotient_preimage_flat_classes (A : Edges G) (S : Shore G)
    (hFlat : ∀ u v, G.robust A u v → (u ∈ S ↔ v ∈ S)) :
    G.quotientPreimage A (S.image (G.collapsedVertex A)) = S := by
  ext u
  rw [G.mem_quotientPreimage,mem_image]
  constructor
  · rintro ⟨v,hv,he⟩
    exact (hFlat v u ((G.collapsedVertex_eq_iff _ _ _).mp he)).mp hv
  · exact fun h => ⟨u,h,rfl⟩

theorem protectedPart_flat (A : Edges G) (S : Shore (G.collapsedGraph A)) :
    G.cut (G.protectedPart A) (G.quotientPreimage A S) = ∅ := by
  apply (G.cut_eq_empty_iff _ _).mpr
  intro e he
  have hEq := (G.collapsedVertex_eq_iff _ _ _).mpr (mem_filter.mp he).2
  simp only [G.mem_quotientPreimage,hEq]

theorem collapsedGraph_joined (A W : Edges G) (u v : V G) :
    (G.collapsedGraph A).joined W (G.collapsedVertex A u) (G.collapsedVertex A v) ↔
      G.joined (G.protectedPart A ∪ W) u v := by
  let Q := G.collapsedGraph A
  constructor
  · intro h
    apply (G.joined_iff _ _ _).mpr
    intro S hS
    have hZ : G.cut (G.protectedPart A) S = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun e he => notMem_empty e (hS ▸ G.cut_mono subset_union_left S he))
    have hW : G.cut W S = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun e he => notMem_empty e (hS ▸ G.cut_mono subset_union_right S he))
    have he := G.quotient_preimage_flat_classes A S (fun u v hr =>
      (G.joined_iff _ _ _).mp ((G.protectedPart_joined _ _ _).mpr hr) S hZ)
    let T := S.image (G.collapsedVertex A)
    have hCut : Q.cut W T = ∅ := by rw [G.quotient_cut,he,hW]
    have hEq := (Q.joined_iff _ _ _).mp h T hCut
    rw [← G.mem_quotientPreimage,← G.mem_quotientPreimage,he] at hEq
    exact hEq
  · intro h
    apply (Q.joined_iff _ _ _).mpr
    intro S hS
    have hZ := G.protectedPart_flat A S
    have hW : G.cut W (G.quotientPreimage A S) = ∅ := (G.quotient_cut _ _ _).symm.trans hS
    have hEq := (G.joined_iff _ _ _).mp h (G.quotientPreimage A S) (by rw [G.cut_union,hZ,hW,empty_union])
    simpa only [G.mem_quotientPreimage] using hEq

theorem collapsedGraph_robust_lift (A W : Edges G) {u v : V G}
    (h : (G.collapsedGraph A).robust W (G.collapsedVertex A u) (G.collapsedVertex A v)) :
    G.robust (A ∪ W) u v := by
  intro S hs
  by_cases hA : 2 ≤ (G.cut A S).card
  · exact hA.trans (card_le_card (G.cut_mono subset_union_left S))
  · have hFlat (x y : V G) (hr : G.robust A x y) : x ∈ S ↔ y ∈ S := by
      by_contra hn
      exact hA (G.robust_crossing_cut hr hn)
    have he := G.quotient_preimage_flat_classes A S hFlat
    let T := S.image (G.collapsedVertex A)
    change G.quotientPreimage A T = S at he
    have hS : (G.collapsedGraph A).separates T (G.collapsedVertex A u) (G.collapsedVertex A v) := by
      simpa only [separates,← G.mem_quotientPreimage,he] using hs
    have hC := h T hS
    rw [G.quotient_cut,he] at hC
    exact hC.trans (card_le_card (G.cut_mono subset_union_right S))

theorem collapsedGraph_components_card (A W : Edges G) :
    ((G.collapsedGraph A).components W).card = (G.components (G.protectedPart A ∪ W)).card := by
  let Q := G.collapsedGraph A
  let pre := G.quotientPreimage A
  have hInj : Function.Injective pre := by
    intro S T h
    ext x
    obtain ⟨v,rfl⟩ := G.collapsedVertex_surjective A x
    exact (G.mem_quotientPreimage _ _ _).symm.trans
      ((Iff.of_eq (congrArg (fun S : Shore G => v ∈ S) h)).trans (G.mem_quotientPreimage _ _ _))
  have he (v : V G) : pre (Q.component W (G.collapsedVertex A v)) =
      G.component (G.protectedPart A ∪ W) v := by
    ext u
    rw [G.mem_quotientPreimage,Q.mem_component_iff,G.mem_component_iff,G.collapsedGraph_joined]
  have hAll : (Q.components W).image pre = G.components (G.protectedPart A ∪ W) := by
    ext S
    constructor
    · rintro h
      obtain ⟨T,hT,rfl⟩ := mem_image.mp h
      obtain ⟨x,rfl⟩ := (Q.mem_components_iff _ _).mp hT
      obtain ⟨v,rfl⟩ := G.collapsedVertex_surjective A x
      exact (G.mem_components_iff _ _).mpr ⟨v,(he v).symm⟩
    · rintro h
      obtain ⟨v,rfl⟩ := (G.mem_components_iff _ _).mp h
      exact mem_image.mpr ⟨_,(Q.mem_components_iff _ _).mpr ⟨_,rfl⟩,he v⟩
  rw [← hAll,card_image_of_injective _ hInj]

theorem collapsedGraph_unprotected_paths (A F : Edges G) (hFA : F ⊆ A) (hDeg : ∀ v, G.degree F v ≤ 2)
    (hSingleton : ∀ e ∈ F, ¬ G.protectedLabel A e →
      ∀ u, (u = (G.ends e).1 ∨ u = (G.ends e).2) → ∀ v, G.robust A u v → u = v) :
    (G.collapsedGraph A).paths (F.filter fun e => ¬ G.protectedLabel A e) := by
  let Q := G.collapsedGraph A
  let W := F.filter fun e => ¬ G.protectedLabel A e
  have hNo (e : E G) (he : e ∈ W) : ¬ G.protectedLabel A e := (mem_filter.mp he).2
  refine ⟨fun e he => ⟨he,?_⟩,fun v => ?_⟩
  · intro hj
    have h := (G.collapsedGraph_joined A (W.erase e) (G.ends e).1 (G.ends e).2).mp hj
    have hc : G.protectedPart A ∪ W.erase e ⊆ A.erase e := by
      apply union_subset
      · intro f hf
        obtain ⟨hfA,hfP⟩ := mem_filter.mp hf
        exact mem_erase.mpr ⟨fun h => hNo e he (h ▸ hfP),hfA⟩
      · exact fun f hf => mem_erase.mpr ⟨(mem_erase.mp hf).1,hFA (mem_filter.mp (mem_of_mem_erase hf)).1⟩
    have hb : G.bridge A e := (not_congr (G.robust_ends_iff_not_bridge (hFA (mem_filter.mp he).1))).mp (hNo e he)
      |> Classical.not_not.mp
    exact hb.2 (G.joined_mono hc h)
  · change Q.degree W v ≤ 2
    by_cases hCut : (Q.cut W {v}).Nonempty
    · obtain ⟨e,he⟩ := hCut
      obtain ⟨he,hCross⟩ := (Q.mem_cut_iff _ _ _).mp he
      simp only [mem_singleton] at hCross
      obtain ⟨u,hU,hV⟩ : ∃ u : V G, (u = (G.ends e).1 ∨ u = (G.ends e).2) ∧ G.collapsedVertex A u = v := by
        by_cases hl : G.collapsedVertex A (G.ends e).1 = v
        · exact ⟨_,Or.inl rfl,hl⟩
        · have hr : G.collapsedVertex A (G.ends e).2 = v := by
            by_contra hn
            exact hCross (iff_of_false hl hn)
          exact ⟨_,Or.inr rfl,hr⟩
      have hPre : G.quotientPreimage A {v} = {u} := by
        ext w
        rw [G.mem_quotientPreimage,mem_singleton,mem_singleton,← hV]
        exact ⟨fun h => (hSingleton e (mem_filter.mp he).1 (hNo e he) u hU w
          ((G.collapsedVertex_eq_iff _ _ _).mp h.symm)).symm,
          fun h => congrArg (G.collapsedVertex A) h⟩
      rw [degree,G.quotient_cut,hPre]
      exact (card_le_card (G.cut_mono (filter_subset _ _) _)).trans (hDeg u)
    · rw [degree,not_nonempty_iff_eq_empty.mp hCut,card_empty]
      omega

end WeightedECSS.Graph
