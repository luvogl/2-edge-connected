module

public import Solution.Ascending.CrossingTransfer
import Solution.Graph.ComponentEdges
import Mathlib.Tactic

/-! Outside the child split by a sole purchase, every crossing label is
still pending at the start of that child's band. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem cut_of_subset_of_singleton {A B : Edges G} {S : Shore G} {f : E G}
    (hAB : A ⊆ B) (hB : G.cut B S = {f}) (hf : f ∈ A) : G.cut A S = {f} := by
  apply Subset.antisymm ((G.cut_mono hAB S).trans_eq hB)
  exact singleton_subset_iff.mpr ((G.mem_cut_iff A S f).mpr
    ⟨hf,((G.mem_cut_iff B S f).mp (hB ▸ mem_singleton_self f)).2⟩)

theorem internal_of_connected_crossing {A : Edges G} {S C : Shore G} {u v : V G} {f : E G}
    (hC : C ∈ G.components A) (hu : u ∈ C) (hv : v ∈ C)
    (hsep : ¬ (u ∈ S ↔ v ∈ S)) (hcut : G.cut A S = {f}) : f ∈ G.internal A C := by
  have hj := G.joined_componentEdges_of_mem hC hu hv
  have hne : G.cut (G.componentEdges A C) S ≠ ∅ :=
    fun he => hsep ((G.joined_iff _ _ _).mp hj S he)
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨hE,hcross⟩ := (G.mem_cut_iff _ _ _).mp he
  obtain ⟨heA,he₁⟩ := G.mem_componentEdges.mp hE
  have he₂ : (G.ends e).2 ∈ C := by
    obtain ⟨w,rfl⟩ := (G.mem_components_iff _ _).mp hC
    exact (G.mem_component_iff _ _ _).mpr
      (G.joined_trans ((G.mem_component_iff _ _ _).mp he₁) (G.joined_of_mem heA))
  have hef : e = f := mem_singleton.mp (hcut ▸ (G.mem_cut_iff _ _ _).mpr ⟨heA,hcross⟩)
  exact hef ▸ mem_filter.mpr ⟨heA,he₁,he₂⟩

namespace Climb

variable {G : Graph} (a : Climb G)

theorem cross_processed_uses_component {i : ℕ} {A : Edges G} (hp : a.prefixOK i A)
    {S : Shore G} {f e : E G} (hcut : G.cut A S = {f})
    (he : e ∈ G.cut univ S) (heold : e ∉ a.rest i) :
    ∃ C ∈ G.components A, f ∈ G.internal A C ∧
      (G.ends e).1 ∈ C ∧ (G.ends e).2 ∈ C := by
  let W := (univ : Edges G) \ a.rest i
  let C := G.component W (G.ends e).1
  have hC₀ : C ∈ a.parts i := (G.mem_components_iff _ _).mpr ⟨_,rfl⟩
  have hC : C ∈ G.components A := hp.2.2.symm ▸ hC₀
  have he₁ : (G.ends e).1 ∈ C := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have he₂ : (G.ends e).2 ∈ C := (G.mem_component_iff _ _ _).mpr
    (G.joined_of_mem (mem_sdiff.mpr ⟨mem_univ _,heold⟩ : e ∈ W))
  exact ⟨C,hC,G.internal_of_connected_crossing hC he₁ he₂ ((G.mem_cut_iff _ _ _).mp he).2 hcut,he₁,he₂⟩

theorem cut_away_pending {i : ℕ} {A : Edges G} (hp : a.prefixOK i A)
    {S v : Shore G} {f : E G} (hcut : G.cut A S = {f})
    (hv : v ∈ a.parts i) (hf : f ∈ G.internal A v) :
    G.away (G.cut univ S) v ⊆ G.cut (a.rest i) S := by
  intro e he
  have hecut := (mem_filter.mp he).1
  refine (G.mem_cut_iff _ _ _).mpr ⟨?_,((G.mem_cut_iff _ _ _).mp hecut).2⟩
  by_contra hn
  obtain ⟨C,hC,hfC,he₁,_⟩ := a.cross_processed_uses_component hp hcut hecut hn
  have hCv : C = v := by
    by_contra hne
    exact disjoint_left.mp (G.components_disjoint A C hC v (hp.2.2.symm ▸ hv) hne)
      (mem_filter.mp hfC).2.1 (mem_filter.mp hf).2.1
  exact (mem_filter.mp he).2.1 (hCv ▸ he₁)

theorem cut_away_subset {t : Trace G} {i : ℕ} (ha : a.valid) (hp : a.prefixOK i (t.entry i))
    (hs : a.bandStep t i) {C S v : Shore G} (hC : C ∈ a.parts (i+1)) {f : E G}
    (hcut : G.cut (t.bought (i+1)) S = {f}) (hf : f ∈ G.internal (t.bought (i+1)) C)
    (hv : v ∈ a.kids i C) (hfA : f ∈ G.internal (t.entry i) v) :
    G.away (G.cut univ S) v ⊆
      G.cut (a.reserve (i+1) (t.bought (i+1)) ∪ a.rest (i+1)) S ∪ G.away (a.fresh t i C S) v := by
  have hold := G.cut_of_subset_of_singleton hs.1 hcut (mem_filter.mp hfA).1
  have hcarry := a.cut_carry_subset ha hp hs hC hcut hf (mem_filter.mp hfA).1
  intro e he
  have heR := a.cut_away_pending hp hold (mem_filter.mp hv).1 hfA he
  rcases mem_union.mp (hcarry (G.cut_mono subset_union_right S heR)) with h | h
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_filter.mpr ⟨h,(mem_filter.mp he).2⟩)

end Climb
end WeightedECSS.Graph
