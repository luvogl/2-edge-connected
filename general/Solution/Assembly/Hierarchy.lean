module

public import Solution.Graph.ClusterHierarchy
public import Solution.Frontier.PhysicalFrontier
public import Solution.Optimization.SpanningTree
import Solution.Graph.ComponentEdges
import Mathlib.Tactic

/-! The threshold hierarchy has a root and a unique parent for every
proper node. Its price increases satisfy the gap bound of the grid. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph) (d : Guide G)

lemma root_cluster (hn : 0 < G.n) (hConn : ∀ v w, G.joined univ v w) : univ ∈ G.clusters d := by
  let P := G.priceLevels d
  have hp : P.Nonempty := ⟨0,mem_insert_self _ _⟩
  let t := P.max' hp
  have hT : G.threshold d t = univ := by
    refine eq_univ_of_forall fun e => mem_filter.mpr ⟨mem_univ _,?_⟩
    exact P.le_max' _ (mem_insert_of_mem (mem_image_of_mem d (mem_univ e)))
  apply G.cluster_of_threshold (P.max'_mem hp)
  rw [hT,G.mem_components_iff]
  let r : V G := ⟨0,hn⟩
  exact ⟨r,eq_univ_of_forall fun v => (G.mem_component_iff _ _ _).mpr (hConn r v)⟩

lemma children_partition {C : Shore G} (hC : C ∈ G.clusters d) (hBig : 1 < C.card) :
    Frontier.Partition C (G.children d C) := by
  let h := G.birth_nonempty hC hBig
  let t := G.birth d C h
  let A := G.below d t
  let B := G.threshold d t
  have hab : A ⊆ B := G.below_subset_threshold d t
  have hb : C ∈ G.components B := (G.birth_mem h).2
  rw [G.children_at_birth h hBig]
  exact ⟨G.subcomponents_cover hab hb,
    fun U hU W hW hNe => G.components_disjoint _ U (mem_filter.mp hU).1 W (mem_filter.mp hW).1 hNe,
    fun _ hU => G.components_nonempty _ (mem_filter.mp hU).1⟩

lemma children_card_ge_two {C : Shore G} (hc : C ∈ G.clusters d) (hBig : 1 < C.card) :
    2 ≤ (G.children d C).card :=
  Frontier.at_least_two_members (G.children_partition d hc hBig) (G.cluster_nonempty hc)
    (fun U hU => (mem_filter.mp hU).2.1)

lemma singleton_no_children {C : Shore G} (hC : C.card ≤ 1) : G.children d C = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro U hU
  obtain ⟨hU,hS,_⟩ := mem_filter.mp hU
  have := (G.cluster_nonempty hU).card_pos
  have := card_lt_card hS
  omega

@[expose] def ancestors (C : Shore G) : Finset (Shore G) := (G.clusters d).filter (C ⊂ ·)

lemma parent_exists {C : Shore G} (hRoot : (univ : Shore G) ∈ G.clusters d)
    (hCl : C ∈ G.clusters d) (hC : C ⊂ univ) :
    ∃ P ∈ G.ancestors d C, ∀ D ∈ G.ancestors d C, P ⊆ D := by
  have hn : (G.ancestors d C).Nonempty := ⟨univ,mem_filter.mpr ⟨hRoot,hC⟩⟩
  obtain ⟨P,hP,hMin⟩ := (G.ancestors d C).exists_min_image Finset.card hn
  have hP' := mem_filter.mp hP
  refine ⟨P,hP,fun D hD => ?_⟩
  have hD' := mem_filter.mp hD
  rcases G.clusters_laminar hP'.1 hD'.1 with hDis | h | h
  · obtain ⟨v,hv⟩ := G.cluster_nonempty hCl
    exact (disjoint_left.mp hDis (hP'.2.le hv) (hD'.2.le hv)).elim
  · exact h
  · by_contra hh
    have hNe : D ≠ P := fun he => hh he.ge
    exact (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,hNe⟩)).not_ge (hMin D hD)

@[expose] def parent (C : Shore G) : Shore G :=
  if h : (G.ancestors d C).Nonempty then Classical.choose
    ((G.ancestors d C).exists_min_image Finset.card h) else ∅

lemma parent_child {C : Shore G} (hRoot : (univ : Shore G) ∈ G.clusters d)
    (hCl : C ∈ G.clusters d) (hC : C ⊂ univ) : C ∈ G.children d (G.parent d C) := by
  let A := G.ancestors d C
  have ha : A.Nonempty := ⟨univ,mem_filter.mpr ⟨hRoot,hC⟩⟩
  let P := Classical.choose (A.exists_min_image Finset.card ha)
  have he : G.parent d C = P := by unfold parent; rw [dite_eq_left ha]
  obtain ⟨hp,hMin⟩ := Classical.choose_spec (A.exists_min_image Finset.card ha)
  rw [he]
  refine mem_filter.mpr ⟨hCl,(mem_filter.mp hp).2,?_⟩
  rintro ⟨D,hD,hDC,hDP⟩
  exact (card_lt_card hDP).not_ge (hMin D (mem_filter.mpr ⟨hD,hDC⟩))

lemma parent_mem {C : Shore G} (hRoot : (univ : Shore G) ∈ G.clusters d) (hC : C ⊂ univ) :
    G.parent d C ∈ G.ancestors d C := by
  let A := G.ancestors d C
  have h : A.Nonempty := ⟨univ,mem_filter.mpr ⟨hRoot,hC⟩⟩
  unfold parent
  rw [dite_eq_left h]
  exact (Classical.choose_spec (A.exists_min_image Finset.card h)).1

lemma parent_of_child {C D : Shore G} (hC : C ∈ G.clusters d)
    (hR : (univ : Shore G) ∈ G.clusters d) (hD : D ∈ G.children d C) : G.parent d D = C := by
  obtain ⟨hCl,hS,hMax⟩ := mem_filter.mp hD
  have hP := G.parent_mem d hR (hS.trans_le (subset_univ _))
  have hAnc := mem_filter.mp hP
  rcases G.clusters_laminar hAnc.1 hC with hDis | hSub | hSub
  · obtain ⟨v,hv⟩ := G.cluster_nonempty hCl
    exact (disjoint_left.mp hDis (hAnc.2.le hv) (hS.le hv)).elim
  · by_contra hn
    exact hMax ⟨_,hAnc.1,hAnc.2,Finset.ssubset_iff_subset_ne.mpr ⟨hSub,hn⟩⟩
  · let A := G.ancestors d D
    have h : A.Nonempty := ⟨C,mem_filter.mpr ⟨hC,hS⟩⟩
    have he : G.parent d D = Classical.choose (A.exists_min_image Finset.card h) := by
      unfold parent
      rw [dite_eq_left h]
    have hLe := (Classical.choose_spec (A.exists_min_image Finset.card h)).2 C (mem_filter.mpr ⟨hC,hS⟩)
    rw [← he] at hLe
    exact (eq_of_subset_of_card_le hSub hLe).symm

lemma cluster_price_level {C : Shore G} (hc : C ∈ G.clusters d) :
    ∃ t ∈ G.priceLevels d, G.clusterPrice d C = (t : ℝ) := by
  by_cases hn : 1 < C.card
  · let h := G.birth_nonempty hc hn
    exact ⟨G.birth d C h,(G.birth_mem h).1,G.clusterPrice_eq_birth h hn⟩
  · exact ⟨0,mem_insert_self _ _,by simp [clusterPrice,Nat.le_of_not_gt hn]⟩

lemma cluster_price_nonneg (hd : ∀ e, 0 ≤ d e) {C : Shore G} (hC : C ∈ G.clusters d) :
    0 ≤ G.clusterPrice d C := by
  obtain ⟨t,ht,he⟩ := G.cluster_price_level d hC
  rw [he]
  have h : 0 ≤ t := by
    rcases mem_insert.mp ht with rfl | hm
    · exact le_rfl
    · obtain ⟨e,_,rfl⟩ := mem_image.mp hm
      exact hd e
  exact_mod_cast h

lemma cluster_birth_strict {C D : Shore G} (hc : C ∈ G.clusters d) (hd : D ∈ G.clusters d)
    (hC : 1 < C.card) (hS : C ⊂ D) : G.clusterPrice d C < G.clusterPrice d D := by
  have hD : 1 < D.card := hC.trans (card_lt_card hS)
  let hc' := G.birth_nonempty hc hC
  let hd' := G.birth_nonempty hd hD
  have hcB := (G.birth_mem hc').2
  have hdB := (G.birth_mem hd').2
  rw [G.clusterPrice_eq_birth hc' hC,G.clusterPrice_eq_birth hd' hD]
  apply Rat.cast_lt.mpr
  by_contra! h
  obtain ⟨v,hv⟩ := G.cluster_nonempty hc
  have hSubset := G.component_subset_of_mem (G.threshold_mono d h) hcB hv
  rw [G.component_eq_of_mem hdB (hS.le hv)] at hSubset
  exact hS.not_ge hSubset

lemma cluster_price_gap {C D : Shore G} {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2)
    (hPrice : G.spaced d q) (hc : C ∈ G.clusters d) (hd : D ∈ G.clusters d) (hS : C ⊂ D) :
    0 ≤ G.clusterPrice d D - G.clusterPrice d C ∧
      G.clusterPrice d D ≤ 2 * (G.clusterPrice d D - G.clusterPrice d C) / (q-1) := by
  have hP := G.cluster_price_nonneg d (fun e => (hPrice.1 e).1) hc
  have hQ := G.cluster_price_nonneg d (fun e => (hPrice.1 e).1) hd
  by_cases hz : G.clusterPrice d C = 0
  · rw [hz,sub_zero]
    refine ⟨hQ,(le_div_iff₀ (by linarith)).mpr ?_⟩
    nlinarith only [mul_nonneg hQ (show 0 ≤ 3-q by linarith)]
  · have hPos : 0 < G.clusterPrice d C := lt_of_le_of_ne hP (Ne.symm hz)
    have hBig : 1 < C.card := by
      by_contra! hn
      simp [clusterPrice,hn] at hz
    have hLt := G.cluster_birth_strict d hc hd hBig hS
    obtain ⟨p,hp,hEq⟩ := G.cluster_price_level d hc
    obtain ⟨r,hr,hEq'⟩ := G.cluster_price_level d hd
    have hp' : (0 : ℚ) < p := Rat.cast_pos.mp (hEq ▸ hPos)
    have hr' : p < r := Rat.cast_lt.mp (hEq ▸ hEq' ▸ hLt)
    obtain ⟨e,_,rfl⟩ := mem_image.mp ((mem_insert.mp hp).resolve_left hp'.ne')
    obtain ⟨f,_,rfl⟩ := mem_image.mp ((mem_insert.mp hr).resolve_left (hp'.trans hr').ne')
    have hGrid := hPrice.2 e f hp' hr'
    rw [← hEq,← hEq'] at hGrid
    refine ⟨sub_nonneg.mpr hLt.le,(le_div_iff₀ (by linarith)).mpr ?_⟩
    have hProd := mul_nonneg (show 0 ≤ 2-q by linarith) (sub_nonneg.mpr hLt.le)
    nlinarith only [hGrid,hProd]

end WeightedECSS.Graph
