module

public import Model
public import Solution.Graph.ComponentRefinement
import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Threshold components form a hierarchy. The children of a nonsingleton
component are the components immediately before its first price. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def priceLevels (d : Guide G) : Finset ℚ := insert 0 (univ.image d)
@[expose] def threshold (d : Guide G) (q : ℚ) : Edges G := univ.filter fun e => d e ≤ q
@[expose] def below (d : Guide G) (q : ℚ) : Edges G := univ.filter fun e => d e < q

theorem threshold_mono (d : Guide G) : Monotone (G.threshold d) := by
  intro q q' h e he
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.trans h⟩

theorem below_subset_threshold (d : Guide G) (q : ℚ) : G.below d q ⊆ G.threshold d q :=
  fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.le⟩

theorem threshold_subset_below (d : Guide G) {q q' : ℚ} (h : q < q') : G.threshold d q ⊆ G.below d q' :=
  fun _ he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.trans_lt h⟩

theorem singleton_cluster (d : Guide G) (u : V G) : ({u} : Shore G) ∈ G.clusters d :=
  mem_union_left _ (mem_image.mpr ⟨u,mem_univ _,rfl⟩)

theorem cluster_of_threshold {d : Guide G} {q : ℚ} {C : Shore G}
    (hq : q ∈ G.priceLevels d) (hC : C ∈ G.components (G.threshold d q)) : C ∈ G.clusters d :=
  mem_union_right _ (mem_biUnion.mpr ⟨q,hq,hC⟩)

theorem cluster_cases {d : Guide G} {C : Shore G} (hC : C ∈ G.clusters d) :
    (∃ u : V G, C = {u}) ∨ ∃ q ∈ G.priceLevels d, C ∈ G.components (G.threshold d q) := by
  rcases mem_union.mp hC with h | h
  · obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact Or.inl ⟨u,rfl⟩
  · exact Or.inr (mem_biUnion.mp h)

theorem cluster_nonempty {d : Guide G} {C : Shore G} (hC : C ∈ G.clusters d) : C.Nonempty := by
  rcases G.cluster_cases hC with ⟨u,rfl⟩ | ⟨q,_,h⟩
  · exact singleton_nonempty _
  · exact G.components_nonempty _ h

theorem clusters_laminar {d : Guide G} {C D : Shore G} (hC : C ∈ G.clusters d) (hD : D ∈ G.clusters d) :
    Disjoint C D ∨ C ⊆ D ∨ D ⊆ C := by
  by_cases hd : Disjoint C D
  · exact Or.inl hd
  · obtain ⟨u,hu,hv⟩ := not_disjoint_iff.mp hd
    rcases G.cluster_cases hC with ⟨v,rfl⟩ | ⟨q,_,h⟩
    · exact Or.inr (Or.inl (singleton_subset_iff.mpr ((mem_singleton.mp hu) ▸ hv)))
    · rcases G.cluster_cases hD with ⟨v,rfl⟩ | ⟨r,_,h'⟩
      · exact Or.inr (Or.inr (singleton_subset_iff.mpr ((mem_singleton.mp hv) ▸ hu)))
      · rcases le_total q r with hqr | hrq
        · exact Or.inr (Or.inl (by
            rw [← G.component_eq_of_mem h hu]
            exact G.component_subset_of_mem (G.threshold_mono d hqr) h' hv))
        · exact Or.inr (Or.inr (by
            rw [← G.component_eq_of_mem h' hv]
            exact G.component_subset_of_mem (G.threshold_mono d hrq) h hu))

theorem components_below_are_clusters {d : Guide G} {q : ℚ} {C : Shore G}
    (hC : C ∈ G.components (G.below d q)) : C ∈ G.clusters d := by
  let R := (G.priceLevels d).filter (· < q)
  by_cases hn : R.Nonempty
  · let r := R.max' hn
    have hr := mem_filter.mp (R.max'_mem hn)
    have he : G.below d q = G.threshold d r := by
      ext e
      simp only [below,threshold,mem_filter,mem_univ,true_and]
      constructor
      · intro h
        exact R.le_max' _ (mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem d (mem_univ e)),h⟩)
      · exact fun h => h.trans_lt hr.2
    exact G.cluster_of_threshold hr.1 (he ▸ hC)
  · have he : G.below d q = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      exact hn ⟨d e,mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem d (mem_univ e)),(mem_filter.mp he).2⟩⟩
    rw [he,G.mem_components_iff] at hC
    obtain ⟨u,rfl⟩ := hC
    have h : G.component ∅ u = {u} := by
      ext v
      rw [mem_singleton,G.mem_component_iff]
      refine ⟨fun h => ?_,fun h => h.symm ▸ G.joined_refl _ _⟩
      have h' := (G.joined_iff _ _ _).mp h ({u} : Shore G) (by simp [cut])
      exact mem_singleton.mp (h'.mp (mem_singleton_self u))
    rw [h]
    exact G.singleton_cluster d u

@[expose] def birthLevels (d : Guide G) (C : Shore G) : Finset ℚ :=
  (G.priceLevels d).filter (fun q => C ∈ G.components (G.threshold d q))

theorem birth_nonempty {d : Guide G} {C : Shore G}
    (hC : C ∈ G.clusters d) (hN : 1 < C.card) : (G.birthLevels d C).Nonempty := by
  rcases G.cluster_cases hC with ⟨u,rfl⟩ | ⟨q,hq,h⟩
  · simp at hN
  · exact ⟨q,mem_filter.mpr ⟨hq,h⟩⟩

@[expose] def birth (d : Guide G) (C : Shore G) (h : (G.birthLevels d C).Nonempty) : ℚ :=
  (G.birthLevels d C).min' h

theorem birth_mem {d : Guide G} {C : Shore G} (h : (G.birthLevels d C).Nonempty) :
    G.birth d C h ∈ G.priceLevels d ∧ C ∈ G.components (G.threshold d (G.birth d C h)) :=
  mem_filter.mp (Finset.min'_mem _ _)

theorem birth_le {d : Guide G} {C : Shore G} (h : (G.birthLevels d C).Nonempty)
    {q : ℚ} (hq : q ∈ G.priceLevels d) (hC : C ∈ G.components (G.threshold d q)) :
    G.birth d C h ≤ q := Finset.min'_le _ _ (mem_filter.mpr ⟨hq,hC⟩)

theorem clusterPrice_eq_birth {d : Guide G} {C : Shore G} (h : (G.birthLevels d C).Nonempty) (hN : 1 < C.card) :
    G.clusterPrice d C = (G.birth d C h : ℝ) := by
  rw [clusterPrice,ite_eq_right (not_le_of_gt hN)]
  apply IsLeast.csInf_eq
  refine ⟨⟨_,(G.birth_mem h).1,rfl,(G.birth_mem h).2⟩,?_⟩
  rintro _ ⟨t,ht,rfl,hc⟩
  exact_mod_cast G.birth_le h ht hc

theorem children_at_birth {d : Guide G} {C : Shore G} (h : (G.birthLevels d C).Nonempty)
    (hN : 1 < C.card) : G.children d C = G.subcomponents (G.below d (G.birth d C h)) C := by
  let q := G.birth d C h
  let A := G.below d q
  let P := G.threshold d q
  have hC : C ∈ G.components P := (G.birth_mem h).2
  have hProper {D : Shore G} (hD : D ∈ G.components A) (hs : D ⊆ C) : D ⊂ C := by
    apply lt_of_le_of_ne hs
    intro he
    have hOld : C ∈ G.components A := he ▸ hD
    let R := (G.priceLevels d).filter (· < q)
    by_cases hn : R.Nonempty
    · let r := R.max' hn
      have hr := mem_filter.mp (R.max'_mem hn)
      have he : A = G.threshold d r := by
        ext e
        simp only [A,below,threshold,mem_filter,mem_univ,true_and]
        exact ⟨fun h => R.le_max' _ (mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem d (mem_univ e)),h⟩),
          fun h => h.trans_lt hr.2⟩
      exact hr.2.not_ge (G.birth_le h hr.1 (he ▸ hOld))
    · have hEmpty : A = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        exact hn ⟨d e,mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem d (mem_univ e)),(mem_filter.mp he).2⟩⟩
      obtain ⟨u,hu⟩ := (G.mem_components_iff _ _).mp hOld
      have hCard : C ⊆ {u} := by
        intro v hv
        have hConn := (G.mem_component_iff _ _ _).mp (hu.symm ▸ hv)
        rw [hEmpty] at hConn
        exact ((G.joined_iff _ _ _).mp hConn _ (by simp [cut])).mp (mem_singleton_self u)
      have hLe := card_le_card hCard
      simp at hLe
      omega
  have hFits {D : Shore G} (hD : D ∈ G.clusters d) (hDC : D ⊂ C) :
      ∃ V ∈ G.subcomponents A C, D ⊆ V := by
    obtain ⟨u,hu⟩ := G.cluster_nonempty hD
    let V := G.component A u
    have hV : V ∈ G.subcomponents A C := mem_filter.mpr
      ⟨(G.mem_components_iff _ _).mpr ⟨u,rfl⟩,G.component_subset_of_mem (G.below_subset_threshold d q) hC (hDC.le hu)⟩
    refine ⟨V,hV,?_⟩
    rcases G.cluster_cases hD with ⟨v,rfl⟩ | ⟨r,hr,hD⟩
    · exact singleton_subset_iff.mpr ((mem_singleton.mp hu) ▸ (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _))
    · have hlt : r < q := by
        by_contra hn
        have hs := G.component_subset_of_mem (G.threshold_mono d (le_of_not_gt hn)) hD hu
        rw [G.component_eq_of_mem hC (hDC.le hu)] at hs
        exact hDC.not_ge hs
      rw [← G.component_eq_of_mem hD hu]
      intro v hv
      exact (G.mem_component_iff _ _ _).mpr
        (G.joined_mono (G.threshold_subset_below d hlt) ((G.mem_component_iff _ _ _).mp hv))
  ext D
  constructor
  · intro hm
    obtain ⟨hD,hDC,hMax⟩ := mem_filter.mp hm
    obtain ⟨V,hV,hDV⟩ := hFits hD hDC
    have hVc := G.components_below_are_clusters (mem_filter.mp hV).1
    by_cases he : D = V
    · exact he.symm ▸ hV
    · exact (hMax ⟨V,hVc,lt_of_le_of_ne hDV he,hProper (mem_filter.mp hV).1 (mem_filter.mp hV).2⟩).elim
  · intro hD
    obtain ⟨hDA,hDC⟩ := mem_filter.mp hD
    have hC' : D ∈ G.clusters d := G.components_below_are_clusters hDA
    refine mem_filter.mpr ⟨hC',hProper hDA hDC,?_⟩
    rintro ⟨V,hV,hDV,hVC⟩
    obtain ⟨W,hW,hVW⟩ := hFits hV hVC
    obtain ⟨u,hu⟩ := G.components_nonempty _ hDA
    have he := (G.component_eq_of_mem hDA hu).symm.trans
      (G.component_eq_of_mem (mem_filter.mp hW).1 (hVW (hDV.le hu)))
    exact hDV.not_ge (he.symm ▸ hVW)

end WeightedECSS.Graph
