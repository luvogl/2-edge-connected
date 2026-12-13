module

public import Solution.Graph.DegreeTwoComponents
public import Solution.Ascending.BankOrientation
import Solution.Graph.RobustConnectivity
import Solution.Graph.ForestPaths
import Mathlib.Tactic

/-! Buying opposite choices joins the two entire children into one bridgeless block. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem bank_instance_paths {F X R : Edges G} {C : Shore G} {U : Finset (Shore G)} {x : Point G}
    (h : G.bankInstance F X R C U x) {D : Shore G} (hD : D ∈ U) :
    G.paths (G.internal F D) := by
  have hd := h.2.2.2.2.2.2.2.2.1 hD
  have hcut : G.internal F D ⊆ F \ R := by
    intro e he
    obtain ⟨heF,hl,hr⟩ := mem_filter.mp he
    refine mem_sdiff.mpr ⟨heF,fun heR => ?_⟩
    have hh : e ∈ G.internal R D := mem_filter.mpr ⟨heR,hl,hr⟩
    rw [h.2.2.2.2.2.2.2.2.2.1 D hD] at hh
    exact notMem_empty _ hh
  refine ⟨G.forest_mono h.1 (hcut.trans sdiff_subset),fun v => ?_⟩
  by_cases hv : v ∈ D
  · have hC := (mem_filter.mp hd).2 hv
    exact (G.degree_mono hcut v).trans (h.2.2.2.2.2.2.2.1 v hC)
  · have hzero : G.cut (G.internal F D) {v} = ∅ := by
      apply G.cut_eq_empty_iff _ _ |>.mpr
      intro e he
      obtain ⟨_,hl,hr⟩ := mem_filter.mp he
      exact iff_of_false (fun h => hv (mem_singleton.mp h ▸ hl)) (fun h => hv (mem_singleton.mp h ▸ hr))
    simp [degree,hzero]

private theorem bank_join_internal {F : Edges G} {D W : Shore G} (hD : D ∈ G.components F)
    {A : Edges G} (hSub : G.internal F (D ∪ W) ⊆ A) {u v : V G} (hu : u ∈ D) (hv : v ∈ D) :
    G.joined A u v := by
  apply G.joined_mono _ (G.joined_componentEdges_of_mem hD hu hv)
  intro e he
  obtain ⟨heF,heL⟩ := G.mem_componentEdges.mp he
  exact hSub (mem_filter.mpr ⟨heF,mem_union_left _ heL,mem_union_left _ ((G.componentEnds hD heF).mp heL)⟩)

private theorem bank_join_two_children {F : Edges G} {D W : Shore G} (hD : D ∈ G.components F)
    (hW : W ∈ G.components F) {A : Edges G} (hSub : G.internal F (D ∪ W) ⊆ A)
    {e : E G} (he : e ∈ A)
    (heEnd : ((G.ends e).1 ∈ D ∧ (G.ends e).2 ∈ W) ∨ ((G.ends e).2 ∈ D ∧ (G.ends e).1 ∈ W)) :
    ∀ u ∈ D ∪ W, ∀ v ∈ D ∪ W, G.joined A u v := by
  have hDD : ∀ {u v : V G}, u ∈ D → v ∈ D → G.joined A u v :=
    G.bank_join_internal hD hSub
  have hWW : ∀ {u v : V G}, u ∈ W → v ∈ W → G.joined A u v := by
    apply G.bank_join_internal (W := D) hW
    simpa only [union_comm W D] using hSub
  have hDW : ∀ {u v : V G}, u ∈ D → v ∈ W → G.joined A u v := by
    intro u v hu hv
    rcases heEnd with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact G.joined_trans (hDD hu hl) (G.joined_trans (G.joined_of_mem he) (hWW hr hv))
    · exact G.joined_trans (hDD hu hl) (G.joined_trans (G.joined_symm (G.joined_of_mem he)) (hWW hr hv))
  intro u hu v hv
  rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
  · exact hDD hu hv
  · exact hDW hu hv
  · exact G.joined_symm (hDW hv hu)
  · exact hWW hu hv

theorem doubled_bank_robust {F : Edges G} {D W : Shore G} (hF : G.forest F)
    (hD : D ∈ G.components F) (hW : W ∈ G.components F) (hDW : D ≠ W)
    (hDp : G.paths (G.internal F D)) (hWp : G.paths (G.internal F W))
    {e f : E G} (he : e ∈ G.betweenParts D W) (hef : G.oppositeChoices F e f) :
    ∀ u ∈ D ∪ W, ∀ v ∈ D ∪ W, G.robust (F ∪ {e,f}) u v := by
  let A := G.internal F (D ∪ W) ∪ {e,f}
  have hdis := G.components_disjoint F D hD W hW hDW
  have heEnd := G.bank_ends hdis he
  have hfEnd := G.bank_ends hdis (show f ∈ G.betweenParts D W from
    mem_inter.mpr ⟨(hef.2.1 D hD).mp (mem_inter.mp he).1,(hef.2.1 W hW).mp (mem_inter.mp he).2⟩)
  have heF : e ∉ F := by
    intro hp
    have hh := G.componentEnds hD hp
    rcases heEnd with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact disjoint_left.mp hdis (hh.mp hl) hr
    · exact disjoint_left.mp hdis (hh.mpr hl) hr
  have hEnd (g : E G) (hg : g ∈ ({e,f} : Edges G)) :
      (G.ends g).1 ∈ D ∪ W ∧ (G.ends g).2 ∈ D ∪ W := by
    rcases mem_insert.mp hg with rfl | hg
    · rcases heEnd with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · exact ⟨mem_union_left _ hl,mem_union_right _ hr⟩
      · exact ⟨mem_union_right _ hr,mem_union_left _ hl⟩
    · obtain rfl := mem_singleton.mp hg
      rcases hfEnd with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · exact ⟨mem_union_left _ hl,mem_union_right _ hr⟩
      · exact ⟨mem_union_right _ hr,mem_union_left _ hl⟩
  have hSupported : A ⊆ G.internal univ (D ∪ W) := by
    intro g hg
    rcases mem_union.mp hg with hg | hg
    · exact filter_subset_filter _ (subset_univ _) hg
    · exact mem_filter.mpr ⟨mem_univ _,hEnd g hg⟩
  have hA : A ⊆ F ∪ {e,f} := union_subset_union (filter_subset _ _) (Subset.rfl)
  have heA : e ∈ A := mem_union_right _ (mem_insert_self _ _)
  have hCore : D ∪ W ∈ G.components A := by
    obtain ⟨r,hr⟩ := G.components_nonempty F hD
    refine (G.mem_components_iff _ _).mpr ⟨r,?_⟩
    ext v
    rw [G.mem_component_iff]
    refine ⟨fun h => ?_,fun hv => G.bank_join_two_children hD hW subset_union_left heA heEnd r (mem_union_left _ hr) v hv⟩
    have hCut : G.cut A (D ∪ W) = ∅ := (G.cut_eq_empty_iff _ _).mpr fun g hg =>
      iff_of_true (mem_filter.mp (hSupported hg)).2.1 (mem_filter.mp (hSupported hg)).2.2
    exact ((G.joined_iff _ _ _).mp h _ hCut).mp (mem_union_left _ hr)
  have hForest : ¬ G.forest (G.internal A (D ∪ W)) := by
    have hEq : G.internal A (D ∪ W) = A := filter_eq_self.mpr fun g hg => (mem_filter.mp (hSupported hg)).2
    rw [hEq]
    intro h
    apply (h e heA).2
    have hSub : G.internal F (D ∪ W) ⊆ A.erase e :=
      fun g hg => mem_erase.mpr ⟨fun h => heF (h ▸ (mem_filter.mp hg).1),mem_union_left _ hg⟩
    have hfA : f ∈ A.erase e := mem_erase.mpr ⟨hef.1.symm,mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))⟩
    exact G.bank_join_two_children hD hW hSub hfA hfEnd _ (hEnd e (mem_insert_self _ _)).1 _
      (hEnd e (mem_insert_self _ _)).2
  have hLoop (g : E G) (hg : g ∈ A) : (G.ends g).1 ≠ (G.ends g).2 := by
    rcases mem_union.mp hg with hg | hg
    · exact G.forest_ends_ne hF (mem_filter.mp hg).1
    · rcases mem_insert.mp hg with rfl | hg
      · rcases heEnd with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> intro heq
        · exact disjoint_left.mp hdis hl (heq.symm ▸ hr)
        · exact disjoint_left.mp hdis hl (heq ▸ hr)
      · obtain rfl := mem_singleton.mp hg
        rcases hfEnd with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> intro heq
        · exact disjoint_left.mp hdis hl (heq.symm ▸ hr)
        · exact disjoint_left.mp hdis hl (heq ▸ hr)
  have hDegree (v : V G) : G.degree A v ≤ 2 := by
    by_cases h : 0 < G.degree {e,f} v
    · exact (G.degree_mono hA v).trans (hef.2.2 _ h)
    · have hCut : G.cut {e,f} {v} = ∅ := card_eq_zero.mp (Nat.eq_zero_of_not_pos h)
      have hh : G.cut A {v} = G.cut (G.internal F (D ∪ W)) {v} := by
        have he : G.cut A {v} = G.cut (G.internal F (D ∪ W)) {v} ∪ G.cut {e,f} {v} := by
          dsimp only [A,cut]
          rw [filter_union]
        rw [he,hCut,union_empty]
      change (G.cut A {v}).card ≤ 2
      rw [hh]
      by_cases hv : v ∈ D ∪ W
      · have hRestrict (B : Shore G) (hB : B ∈ G.components F) (hu : v ∈ B) :
            G.cut (G.internal F (D ∪ W)) {v} ⊆ G.cut (G.internal F B) {v} := by
          intro g hg
          obtain ⟨hg',hS⟩ := (G.mem_cut_iff _ _ _).mp hg
          have hgF := (mem_filter.mp hg').1
          have hh := G.componentEnds hB hgF
          apply (G.mem_cut_iff _ _ _).mpr
          refine ⟨mem_filter.mpr ⟨hgF,?_,?_⟩,hS⟩
          · by_contra hn
            have hm := fun h => hn (hh.mpr h)
            exact hS (iff_of_false (fun h => hn (mem_singleton.mp h ▸ hu)) (fun h => hm (mem_singleton.mp h ▸ hu)))
          · by_contra hn
            have hm := fun h => hn (hh.mp h)
            exact hS (iff_of_false (fun h => hm (mem_singleton.mp h ▸ hu)) (fun h => hn (mem_singleton.mp h ▸ hu)))
        rcases mem_union.mp hv with hv | hv
        · exact (card_le_card (hRestrict D hD hv)).trans (hDp.2 _)
        · exact (card_le_card (hRestrict W hW hv)).trans (hWp.2 _)
      · have hEmpty : G.cut (G.internal F (D ∪ W)) {v} = ∅ := (G.cut_eq_empty_iff _ _).mpr fun g hg =>
          iff_of_false (fun h => hv (mem_singleton.mp h ▸ (mem_filter.mp hg).2.1))
            (fun h => hv (mem_singleton.mp h ▸ (mem_filter.mp hg).2.2))
        simp [hEmpty]
  have hRob := (G.degreeTwo_component hCore hDegree hLoop).resolve_left (fun h => hForest h.1)
  exact fun u hu v hv => G.robust_mono ((filter_subset _ _).trans hA) (hRob.2 u hu v hv)

end WeightedECSS.Graph
