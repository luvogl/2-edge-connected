module

public import Solution.Optimization.ExactLP.Exterior.Groups
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Exterior.Groups

/-! # Anchorless components and protected contraction -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

noncomputable section
open Classical

/-! ### Savings from a certified contraction and expansion -/

/-- The weighted quotient bound and expansion bound imply the saving for any
chosen family of free trees. -/
theorem contractionExpansion_saving (G : Instance) (x : Point G) (H : Finset (Shore G))
    (J A : Purchase G) (h : G.ContractionExpansion x H J A) :
    (∑ C ∈ H, (G.mass x (G.internal C) / 4 - 11 * G.mass x (G.cutLinks C) / 4 +
      (G.attachmentGroups x C).card)) ≤ 2 * G.cost x - A.card := by
  have hw := h.weightedCost
  have he := h.expansionCost
  simp only [sum_add_distrib, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum] at he ⊢
  linarith

private theorem oneLeafMass_empty (G : Instance) (x : Point G) (C : Shore G) :
    G.oneLeafMass x C ∅ = 0 := by
  unfold Instance.oneLeafMass Instance.mass
  apply sum_eq_zero
  intro e he
  obtain ⟨hc,hs⟩ := (mem_filter.mp he).2
  have h := card_le_card hs
  rw [hc, card_empty] at h
  omega

/-- Equation (6) follows once the expansion for the family with anchorless
components is supplied. -/
theorem concentrationEstimate_of_candidate (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (hk : 2 ≤ G.components.card)
    (A : Purchase G)
    (h : G.ConcentrationCandidate x
      (G.components.filter (fun C => (G.anchorlessComponents x C).Nonempty)) A) :
    G.Augments A ∧
      G.anchorlessOneMass x ≤ 4 * (2 * G.cost x - A.card) +
        18 * G.countedGroupCount x + 22 * G.blockExcess x := by
  let H := G.components.filter (fun C => (G.anchorlessComponents x C).Nonempty)
  obtain ⟨J,hJ⟩ := h
  refine ⟨hJ.augments, ?_⟩
  have hsub : H ⊆ G.components := filter_subset _ _
  have hW : G.anchorlessOneMass x ≤ ∑ C ∈ H, G.mass x (G.internal C) := by
    unfold Instance.anchorlessOneMass
    rw [← sum_subset hsub (f := fun C => G.oneLeafMass x C (G.anchorlessLeaves x C))]
    · apply sum_le_sum
      intro C _
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ => (base_boxes G x hx e).1)
    · intro C hC hn
      have he : G.anchorlessComponents x C = ∅ :=
        not_nonempty_iff_eq_empty.mp (fun hh => hn (mem_filter.mpr ⟨hC,hh⟩))
      rw [Instance.anchorlessLeaves, he, biUnion_empty, oneLeafMass_empty]
  obtain ⟨hm, _, htotal, _, _⟩ := exteriorGroupAccounting G x hx hk
  let excess (C : Shore G) := ∑ I ∈ G.attachmentGroups x C, (G.mass x I - 2)
  have hsumExcess : (∑ C ∈ H, excess C) ≤ 2 * G.blockExcess x := by
    refine (sum_le_sum_of_subset_of_nonneg hsub ?_).trans_eq htotal
    intro C hC _
    exact sum_nonneg (fun I hI => sub_nonneg.mpr (hm C hC I hI))
  have heq (C : Shore G) :
      excess C = G.mass x (G.cutLinks C) - 2 * (G.attachmentGroups x C).card := by
    simp only [excess, sum_sub_distrib, attachment_mass_sum G x hx, sum_const, nsmul_eq_mul]
    ring
  have hE : (∑ C ∈ H, G.mass x (G.cutLinks C)) ≤
      2 * (∑ C ∈ H, ((G.attachmentGroups x C).card : ℚ)) + 2 * G.blockExcess x := by
    simp only [heq, sum_sub_distrib, ← mul_sum] at hsumExcess
    linarith
  have hR : (∑ C ∈ H, ((G.attachmentGroups x C).card : ℚ)) ≤ G.countedGroupCount x := by
    unfold Instance.countedGroupCount
    rw [Nat.cast_sum]
    apply sum_le_sum_of_subset_of_nonneg
    · intro C hC
      have hh := mem_filter.mp hC
      exact mem_filter.mpr ⟨hh.1,Or.inr hh.2⟩
    · intro C _ _
      exact Nat.cast_nonneg _
  have hsave := contractionExpansion_saving G x H J A hJ
  simp only [sum_add_distrib, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum] at hsave
  linarith

/-! ### Decomposing the mass on anchorless leaves -/

private theorem leafPairConnected_union (G : Instance) (x : Point G) (A B : Shore G)
    (hA : G.leafPairConnected x A) (hB : G.leafPairConnected x B)
    (hAB : (A ∩ B).Nonempty) : G.leafPairConnected x (A ∪ B) := by
  classical
  obtain ⟨v,hv⟩ := hAB
  refine ⟨⟨v,mem_union_left _ (mem_inter.mp hv).1⟩, ?_⟩
  intro S hS hs hproper
  by_contra hn
  have hside (D : Shore G) (hD : G.leafPairConnected x D) (hsub : D ⊆ A ∪ B) :
      D ⊆ S ∨ Disjoint D S := by
    by_contra! h
    have hnon : (S ∩ D).Nonempty := by
      rw [inter_comm]
      exact not_disjoint_iff_nonempty_inter.mp h.2
    have hne : S ∩ D ≠ D := fun h' => h.1 (h' ▸ inter_subset_left)
    obtain ⟨e,hpair,hext,hends,heS⟩ := hD.2 (S ∩ D) inter_subset_right hnon hne
    have h₁ : (G.link e).1 ∈ D := hends (by simp [Instance.linkEnds])
    have h₂ : (G.link e).2 ∈ D := hends (by simp [Instance.linkEnds])
    have hc := (cutLinks_mem_crosses G (S ∩ D) e).mp heS
    have he : e ∈ G.cutLinks S := (cutLinks_mem_crosses G S e).mpr (by
      simpa [Instance.crosses, crossesShore, h₁, h₂] using hc)
    exact hn ⟨e,hpair,hext,hends.trans hsub,he⟩
  have h₁ := hside A hA subset_union_left
  have h₂ := hside B hB subset_union_right
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact hproper (Subset.antisymm hS (union_subset h₁ h₂))
  · exact disjoint_left.mp h₂ (mem_inter.mp hv).2 (h₁ (mem_inter.mp hv).1)
  · exact disjoint_left.mp h₁ (mem_inter.mp hv).1 (h₂ (mem_inter.mp hv).2)
  · obtain ⟨a,ha⟩ := hs
    rcases mem_union.mp (hS ha) with h | h
    · exact disjoint_left.mp h₁ h ha
    · exact disjoint_left.mp h₂ h ha

private theorem leafPairComponents_disjoint (G : Instance) (x : Point G) (C D E : Shore G)
    (hD : D ∈ G.leafPairComponents x C) (hE : E ∈ G.leafPairComponents x C)
    (hne : D ≠ E) : Disjoint D E := by
  by_contra hn
  obtain ⟨hDleaves, hDconn, hDmax⟩ := mem_filter.mp hD
  obtain ⟨hEleaves, hEconn, hEmax⟩ := mem_filter.mp hE
  have hc := leafPairConnected_union G x D E hDconn hEconn (not_disjoint_iff_nonempty_inter.mp hn)
  have hu := union_subset (mem_powerset.mp hDleaves) (mem_powerset.mp hEleaves)
  exact hne ((hDmax (D ∪ E) hu subset_union_left hc).symm.trans (hEmax (D ∪ E) hu subset_union_right hc))

private theorem oneLeafMass_anchorless_partition (G : Instance) (x : Point G) (C : Shore G) :
    G.oneLeafMass x C (G.anchorlessLeaves x C) =
      ∑ D ∈ G.anchorlessComponents x C, G.oneLeafMass x C D := by
  classical
  symm
  simp only [Instance.oneLeafMass, Instance.mass, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  let L := G.linkEnds e ∩ G.allFreeLeaves
  let groups := G.anchorlessComponents x C
  change (∑ D ∈ groups, if L.card = 1 ∧ L ⊆ D then x e else 0) =
    if L.card = 1 ∧ L ⊆ groups.biUnion id then x e else 0
  by_cases h : L.card = 1
  · obtain ⟨v,hv⟩ := card_eq_one.mp h
    simp only [hv, card_singleton, true_and, singleton_subset_iff]
    by_cases hU : v ∈ groups.biUnion id
    · obtain ⟨D,hD,hvD⟩ := mem_biUnion.mp hU
      have hf : groups.filter (v ∈ ·) = {D} := by
        ext E
        rw [mem_filter, mem_singleton]
        constructor
        · intro ⟨hE,hvE⟩
          by_contra hn
          have hd := leafPairComponents_disjoint G x C E D
            (mem_filter.mp hE).1 (mem_filter.mp hD).1 hn
          exact disjoint_left.mp hd hvE hvD
        · rintro rfl
          exact ⟨hD,hvD⟩
      rw [← sum_filter, hf, sum_singleton]
      simp [hU]
    · have hf : groups.filter (v ∈ ·) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro D hD
        exact hU (mem_biUnion.mpr ⟨D,(mem_filter.mp hD).1,(mem_filter.mp hD).2⟩)
      rw [← sum_filter, hf, sum_empty]
      simp [hU]
  · simp [h]

/-- The one-leaf mass on anchorless leaves counts each such link in its unique
anchorless component. -/
theorem anchorlessOneMass_partition (G : Instance) (x : Point G) :
    G.anchorlessOneMass x =
      ∑ C ∈ G.components, ∑ D ∈ G.anchorlessComponents x C, G.oneLeafMass x C D := by
  simp [Instance.anchorlessOneMass, oneLeafMass_anchorless_partition]

private theorem anchorless_deficit (G : Instance) (x : Point G) :
    (G.anchorlessCount x : ℚ) - G.anchorlessOneMass x ≤
      ∑ C ∈ G.components, ∑ D ∈ G.anchorlessComponents x C,
        max 0 (1 - G.oneLeafMass x C D) := by
  rw [anchorlessOneMass_partition, Instance.anchorlessCount, Nat.cast_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro C _
  have hh : (∑ D ∈ G.anchorlessComponents x C, (1 - G.oneLeafMass x C D)) ≤
      ∑ D ∈ G.anchorlessComponents x C, max 0 (1 - G.oneLeafMass x C D) :=
    sum_le_sum (fun _ _ => le_max_right _ _)
  simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] using hh


/-! ### The anchorless purchase and its contraction -/

private theorem freeConnected_cut_nonempty (G : Instance) (F : Finset (Fin G.f))
    {a b : Fin G.n} (h : G.freeConnected F a b) (U : Shore G) (hU : G.crosses U (a,b)) :
    (G.cutFree U ∩ F).Nonempty := by
  rcases hU with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · exact h U ha hb
  · have hc := h (univ \ U) (by simp [ha]) (by simp [hb])
    rwa [cutFree_compl] at hc

private theorem same_free_cut_crosses (G : Instance) {a b : Fin G.n}
    (h : G.freeConnected univ a b) (U W : Shore G) (heq : G.cutFree U = G.cutFree W) :
    G.crosses U (a,b) ↔ G.crosses W (a,b) := by
  classical
  let S := (U \ W) ∪ (W \ U)
  have hz : G.cutFree S = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro i hi
    have hh : G.crosses U (G.free i) ↔ G.crosses W (G.free i) := by
      rw [← cutFree_mem_crosses, ← cutFree_mem_crosses, heq]
    rw [cutFree_mem_crosses, crosses_symmetric_difference, hh] at hi
    simp at hi
  have hn : ¬ G.crosses S (a,b) := by
    intro hs
    have hS := freeConnected_cut_nonempty G univ h S hs
    simp [hz] at hS
  change ¬ G.crosses ((U \ W) ∪ (W \ U)) (a,b) at hn
  rw [crosses_symmetric_difference] at hn
  exact ⟨fun hU => not_not.mp (fun hW => hn (Or.inl ⟨hU,hW⟩)),
    fun hW => not_not.mp (fun hU => hn (Or.inr ⟨hW,hU⟩))⟩

private theorem free_path_of_fundamental_cut (G : Instance) {a b : Fin G.n}
    (i : Fin G.f) (W : Shore G) (hW : G.cutFree W = {i}) (hc : G.crosses W (a,b)) :
    (G.free i).1 ∈ G.freePathVertices a b ∧ (G.free i).2 ∈ G.freePathVertices a b := by
  have h (v : Fin G.n) (hv : v = (G.free i).1 ∨ v = (G.free i).2) :
      v ∈ G.freePathVertices a b := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases ha : v = a
    · exact Or.inl ha
    by_cases hb : v = b
    · exact Or.inr (Or.inl hb)
    right
    right
    intro hconn
    obtain ⟨j,hj⟩ := freeConnected_cut_nonempty G _ hconn W hc
    rw [hW] at hj
    have hji := mem_singleton.mp (mem_inter.mp hj).1
    have hn := (mem_filter.mp (mem_inter.mp hj).2).2
    subst j
    exact hv.elim (fun h => hn.1 h.symm) (fun h => hn.2 h.symm)
  exact ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩

/-- Each free path still connects its endpoints when restricted to free edges
whose endpoints belong to the path. -/
private theorem free_path_connects (G : Instance) {a b : Fin G.n}
    (hconn : G.freeConnected univ a b) :
    G.freeConnected (univ.filter fun i => (G.free i).1 ∈ G.freePathVertices a b ∧
      (G.free i).2 ∈ G.freePathVertices a b) a b := by
  classical
  intro U ha hb
  let W (i : Fin G.f) := (G.forest i).choose
  have hW (i j : Fin G.f) : G.crosses (W i) (G.free j) ↔ j = i :=
    (G.forest i).choose_spec j
  have hs (i : Fin G.f) : G.cutFree (W i) = {i} := by
    ext j
    rw [cutFree_mem_crosses, hW, mem_singleton]
  let T := (G.cutFree U).image W
  have hcount (i : Fin G.f) :
      crossingCount G T (G.free i) = if i ∈ G.cutFree U then 1 else 0 := by
    unfold crossingCount
    by_cases hi : i ∈ G.cutFree U
    · have hf : T.filter (fun V => G.crosses V (G.free i)) = {W i} := by
        ext V
        rw [mem_filter, mem_singleton]
        constructor
        · intro ⟨hV,hc⟩
          obtain ⟨j,_,rfl⟩ := mem_image.mp hV
          rw [(hW j i).mp hc]
        · rintro rfl
          exact ⟨mem_image.mpr ⟨i,hi,rfl⟩, (hW i i).mpr rfl⟩
      simp [hf,hi]
    · have hf : T.filter (fun V => G.crosses V (G.free i)) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro V hV
        obtain ⟨hV,hc⟩ := mem_filter.mp hV
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hV
        exact hi ((hW j i).mp hc ▸ hj)
      simp [hf,hi]
  let S := G.parityShore T
  have hEq : G.cutFree U = G.cutFree S := by
    ext i
    rw [cutFree_mem_crosses G S i]
    have h := crossingCount_parity G T (G.free i)
    rw [hcount] at h
    by_cases hi : i ∈ G.cutFree U <;> by_cases hc : G.crosses S (G.free i) <;>
      simp_all [S]
  have hS : G.crosses S (a,b) :=
    (same_free_cut_crosses G hconn U S hEq).mp (Or.inl ⟨ha,hb⟩)
  have hodd := crossingCount_parity G T (a,b)
  change crossingCount G T (a,b) % 2 = if G.crosses S (a,b) then 1 else 0 at hodd
  rw [ite_eq_left hS] at hodd
  have hnon : 0 < (T.filter (fun V => G.crosses V (a,b))).card := by
    change 0 < crossingCount G T (a,b)
    omega
  obtain ⟨V,hV⟩ := card_pos.mp hnon
  obtain ⟨hV,hcross⟩ := mem_filter.mp hV
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hV
  exact ⟨i, mem_inter.mpr ⟨hi,
    mem_filter.mpr ⟨mem_univ _, free_path_of_fundamental_cut G i (W i) (hs i) hcross⟩⟩⟩

private theorem internal_iff_end_subset (G : Instance) (D : Shore G) (e : Fin G.m) :
    e ∈ G.internal D ↔ G.linkEnds e ⊆ D := by
  simp only [Instance.internal, mem_filter, mem_univ, true_and, Instance.linkEnds]
  constructor
  · rintro ⟨h₁,h₂⟩ v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact h₁
    · exact mem_singleton.mp hv ▸ h₂
  · intro h
    exact ⟨h (mem_insert_self _ _), h (mem_insert_of_mem (mem_singleton_self _))⟩

private theorem internal_ends_freeConnected (G : Instance) (C : Shore G)
    (hC : C ∈ G.components) (e : Fin G.m) (he : e ∈ G.internal C) :
    G.freeConnected univ (G.link e).1 (G.link e).2 := by
  have hh := (mem_filter.mp he).2
  exact (freeComponent_eq_iff G _ _).mp
    (((component_mem_iff G C hC _).mp hh.1).symm.trans ((component_mem_iff G C hC _).mp hh.2))

private theorem freeConnected_mono' (G : Instance) {F E : Finset (Fin G.f)}
    (hsub : F ⊆ E) {a b : Fin G.n} (h : G.freeConnected F a b) :
    G.freeConnected E a b := by
  intro U ha hb
  obtain ⟨i,hi⟩ := h U ha hb
  exact ⟨i, mem_inter.mpr ⟨(mem_inter.mp hi).1,hsub (mem_inter.mp hi).2⟩⟩

private theorem protected_link_connected (G : Instance) (P : Purchase G)
    (e : Fin G.m) (he : e ∈ P) (hc : G.freeConnected univ (G.link e).1 (G.link e).2) :
    G.freeConnected (G.protectedByPairs P) (G.link e).1 (G.link e).2 := by
  apply freeConnected_mono' G _ (free_path_connects G hc)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,e,he,(mem_filter.mp hi).2⟩

private theorem linkTree_free_connected (G : Instance) (F : Finset (Fin G.f))
    (D : Shore G) (J : Purchase G) (hJ : G.LinkTree D J)
    (hj : ∀ e ∈ J, G.freeConnected F (G.link e).1 (G.link e).2)
    (a b : Fin G.n) (ha : a ∈ D) (hb : b ∈ D) : G.freeConnected F a b := by
  classical
  let U := D.filter (G.freeConnected F a)
  have haU : a ∈ U := mem_filter.mpr ⟨ha,freeConnected_refl G a⟩
  by_contra hn
  have hbU : b ∉ U := fun h => hn ((mem_filter.mp h).2)
  have hne : U ≠ D := fun hh => hbU (hh ▸ hb)
  obtain ⟨e,he⟩ := hJ.2.2 U (filter_subset _ _) ⟨a,haU⟩ hne
  have ⟨hmem,hcut⟩ := mem_inter.mp he
  have h₁ := hj e hmem
  have h₀ := (mem_filter.mp (hJ.1 hmem)).2
  rcases (cutLinks_mem_crosses G U e).mp hcut with h | h
  · exact h.2 (mem_filter.mpr ⟨h₀.2,freeConnected_trans G (mem_filter.mp h.1).2 h₁⟩)
  · exact h.2 (mem_filter.mpr
      ⟨h₀.1,freeConnected_trans G (mem_filter.mp h.1).2 (freeConnected_symm G h₁)⟩)

private theorem leafPairConnected_endpoints (G : Instance) (x : Point G) (e : Fin G.m)
    (he : e ∈ G.supportedLeafPairs x) (hn : e ∉ G.external) :
    G.leafPairConnected x (G.linkEnds e) := by
  have h₁ : (G.link e).1 ∈ G.linkEnds e := by simp [Instance.linkEnds]
  have h₂ : (G.link e).2 ∈ G.linkEnds e := by simp [Instance.linkEnds]
  refine ⟨⟨_,h₁⟩, ?_⟩
  intro S hS hnon hp
  refine ⟨e,he,hn,Subset.rfl,(cutLinks_mem_crosses G S e).mpr ?_⟩
  rw [crosses_iff_mem_disagrees]
  intro hiff
  obtain ⟨v,hv⟩ := hnon
  have hven := hS hv
  simp only [Instance.linkEnds, mem_insert, mem_singleton] at hven
  have ha : (G.link e).1 ∈ S := hven.elim (fun h => h ▸ hv) (fun h => hiff.mpr (h ▸ hv))
  apply hp (Subset.antisymm hS ?_)
  intro w hw
  simp only [Instance.linkEnds, mem_insert, mem_singleton] at hw
  exact hw.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hiff.mp ha)

private theorem leafPairComponent_contains_touching_pair (G : Instance) (x : Point G)
    (C D : Shore G) (hD : D ∈ G.leafPairComponents x C) (e : Fin G.m)
    (heL : G.linkEnds e ⊆ G.leaves C) (he : e ∈ G.supportedLeafPairs x)
    (hn : e ∉ G.external) (htouch : (D ∩ G.linkEnds e).Nonempty) :
    G.linkEnds e ⊆ D := by
  obtain ⟨hleaves,hconn,hmax⟩ := mem_filter.mp hD
  have hU := leafPairConnected_union G x D (G.linkEnds e) hconn
    (leafPairConnected_endpoints G x e he hn) htouch
  have heq := hmax (D ∪ G.linkEnds e) (union_subset (mem_powerset.mp hleaves) heL) subset_union_left hU
  simpa [heq] using (subset_union_right : G.linkEnds e ⊆ D ∪ G.linkEnds e)

private theorem anchorless_subset_leaves (G : Instance) (x : Point G) (C D : Shore G)
    (hD : D ∈ G.anchorlessComponents x C) : D ⊆ G.leaves C :=
  mem_powerset.mp (mem_filter.mp (mem_filter.mp hD).1).1

/-- The singleton leaf rows pay for the endpoints in an anchorless component. -/
theorem anchorless_component_mass (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (C : Shore G) (hC : C ∈ G.components) (D : Shore G)
    (hD : D ∈ G.anchorlessComponents x C) :
    (D.card : ℚ) ≤ 2 * G.pairMassIn x C D + G.oneLeafMass x C D := by
  classical
  have hleaves := anchorless_subset_leaves G x C D hD
  have hDC : D ⊆ C := hleaves.trans (filter_subset _ _)
  have hDL : D ⊆ G.allFreeLeaves := fun _ h => (leaf_mem_iff G C _).mp (hleaves h) |>.2
  have hleaf (v : Fin G.n) (hv : v ∈ D) : 1 ≤ G.mass x (G.cutLinks {v}) := by
    have hdeg := (mem_filter.mp (hleaves hv)).2
    have hh := base_cut G x hx {v} (singleton_proper G v)
    rw [hdeg, Nat.cast_one] at hh
    linarith
  have hleft : (D.card : ℚ) ≤ ∑ e, ((D ∩ G.linkEnds e).card : ℚ) * x e := by
    rw [← sum_singleton_link_mass G x D]
    simpa using (sum_le_sum hleaf :
      (∑ v ∈ D, (1 : ℚ)) ≤ ∑ v ∈ D, G.mass x (G.cutLinks {v}))
  refine hleft.trans ?_
  let J := (G.internal C).filter (fun e => G.linkEnds e ⊆ D)
  let K := (G.internal C).filter (fun e =>
    (G.linkEnds e ∩ G.allFreeLeaves).card = 1 ∧ G.linkEnds e ∩ G.allFreeLeaves ⊆ D)
  change _ ≤ 2 * G.mass x J + G.mass x K
  rw [mass_as_sum G x J, mass_as_sum G x K, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have hx₀ := (base_boxes G x hx e).1
  by_cases hx' : 0 < x e
  · by_cases ht : (D ∩ G.linkEnds e).Nonempty
    · obtain ⟨v,hv⟩ := ht
      have hvD := (mem_inter.mp hv).1
      have hvE := (mem_inter.mp hv).2
      have hvC := hDC hvD
      have hCmeets : linkMeets G C e := by
        simp only [linkMeets, Instance.linkEnds, mem_insert, mem_singleton] at hvE ⊢
        exact hvE.elim (fun h => Or.inl (h ▸ hvC)) (fun h => Or.inr (h ▸ hvC))
      have hn : e ∉ G.cutLinks C := by
        intro he
        have hd := (mem_filter.mp hD).2 e he hx'
        exact disjoint_left.mp hd hvE hvD
      have heC : e ∈ G.internal C := by
        rw [cutLinks_mem_crosses, crosses_iff_mem_disagrees, not_not] at hn
        exact mem_filter.mpr ⟨mem_univ _, hCmeets.elim
          (fun h => ⟨h,hn.mp h⟩) (fun h => ⟨hn.mpr h,h⟩)⟩
      let T := G.linkEnds e ∩ G.allFreeLeaves
      have hvT : v ∈ T := mem_inter.mpr ⟨hvE,hDL hvD⟩
      have hDT : D ∩ G.linkEnds e ⊆ T := fun _ h =>
        mem_inter.mpr ⟨(mem_inter.mp h).2,hDL (mem_inter.mp h).1⟩
      have he₂ : (G.linkEnds e).card = 2 := card_pair (G.link_loopless e)
      have hT₂ : T.card ≤ 2 := by
        simpa [he₂] using (card_le_card (inter_subset_left : T ⊆ G.linkEnds e))
      by_cases hT₁ : T.card = 1
      · have hTs : ({v} : Shore G) = T :=
          eq_of_subset_of_card_le (singleton_subset_iff.mpr hvT) (by rw [hT₁,card_singleton])
        have heK : e ∈ K := mem_filter.mpr ⟨heC,hT₁, by change T ⊆ D; rw [← hTs]; exact singleton_subset_iff.mpr hvD⟩
        have hc : ((D ∩ G.linkEnds e).card : ℚ) ≤ 1 := by
          exact_mod_cast (show (D ∩ G.linkEnds e).card ≤ 1 from hT₁ ▸ card_le_card hDT)
        have hmul := mul_le_mul_of_nonneg_right hc hx₀
        by_cases heJ : e ∈ J <;> simp [heK,heJ] <;> linarith
      · have hposT := card_pos.mpr (show T.Nonempty from ⟨v,hvT⟩)
        have hTeq : T = G.linkEnds e :=
          eq_of_subset_of_card_le inter_subset_left (by rw [he₂]; omega)
        have heL : G.linkEnds e ⊆ G.allFreeLeaves := hTeq ▸ inter_subset_right
        have heLe : G.linkEnds e ⊆ G.leaves C := fun w hw =>
          (leaf_mem_iff G C w).mpr ⟨(internal_iff_end_subset G C e).mp heC hw,heL hw⟩
        have hePos : e ∈ G.supportedLeafPairs x := mem_filter.mpr ⟨mem_univ _,hx',heL⟩
        have heInt : e ∉ G.external := fun h => (mem_filter.mp h).2
          (internal_ends_freeConnected G C hC e heC)
        have heD := leafPairComponent_contains_touching_pair G x C D (mem_filter.mp hD).1
          e heLe hePos heInt ⟨v,hv⟩
        have heJ : e ∈ J := mem_filter.mpr ⟨heC,heD⟩
        have hc : ((D ∩ G.linkEnds e).card : ℚ) ≤ 2 := by
          exact_mod_cast (show (D ∩ G.linkEnds e).card ≤ 2 from
            he₂ ▸ card_le_card (inter_subset_right : D ∩ G.linkEnds e ⊆ G.linkEnds e))
        have hmul := mul_le_mul_of_nonneg_right hc hx₀
        by_cases heK : e ∈ K <;> simp [heJ,heK] <;> linarith
    · have hz := not_nonempty_iff_eq_empty.mp ht
      by_cases hJ : e ∈ J <;> by_cases hK : e ∈ K <;> simp [hz,hJ,hK] <;> linarith
  · have he : x e = 0 := le_antisymm (not_lt.mp hx') hx₀
    simp [he]

private theorem anchorless_filtered_deficit (G : Instance) (x : Point G) (hx : G.BaseFeasible x) :
    (∑ C ∈ G.components, ∑ D ∈ G.anchorlessComponents x C,
        max 0 (1 - G.oneLeafMass x C D)) ≤
      ∑ C ∈ G.components, ∑ D ∈ (G.anchorlessComponents x C).filter
        (fun D => G.oneLeafMass x C D < 1), (2 * G.pairMassIn x C D - D.card + 1) := by
  apply sum_le_sum
  intro C hC
  rw [sum_filter]
  apply sum_le_sum
  intro D hD
  have ht := anchorless_component_mass G x hx C hC D hD
  by_cases hh : G.oneLeafMass x C D < 1
  · rw [ite_eq_left hh, max_eq_right (sub_nonneg.mpr hh.le)]
    linarith
  · rw [ite_eq_right hh, max_eq_left (sub_nonpos.mpr (not_lt.mp hh))]

private theorem anchorless_nonempty (G : Instance) (x : Point G) (C D : Shore G)
    (hD : D ∈ G.anchorlessComponents x C) : D.Nonempty :=
  (mem_filter.mp (mem_filter.mp hD).1).2.1.1

private theorem pairMassIn_eq_internal (G : Instance) (x : Point G) (C D : Shore G)
    (hD : D ⊆ C) : G.pairMassIn x C D = G.mass x (G.internal D) := by
  unfold Instance.pairMassIn
  congr 1
  ext e
  simp only [mem_filter, internal_iff_end_subset]
  exact ⟨fun h => h.2, fun h => ⟨h.trans hD,h⟩⟩

private theorem distinct_anchorless_internal_disjoint (G : Instance) (x : Point G)
    (C C' D E : Shore G) (hC : C ∈ G.components) (hC' : C' ∈ G.components)
    (hD : D ∈ G.anchorlessComponents x C) (hE : E ∈ G.anchorlessComponents x C')
    (hne : D ≠ E) : Disjoint (G.internal D) (G.internal E) := by
  have hd : Disjoint D E := by
    by_cases h : C = C'
    · subst C'
      exact leafPairComponents_disjoint G x C D E (mem_filter.mp hD).1 (mem_filter.mp hE).1 hne
    · exact Disjoint.mono ((anchorless_subset_leaves G x C D hD).trans (filter_subset _ _))
        ((anchorless_subset_leaves G x C' E hE).trans (filter_subset _ _))
        (component_disjoint_of_ne G C C' hC hC' h)
  rw [disjoint_left]
  intro e heD heE
  exact disjoint_left.mp hd (mem_filter.mp heD).2.1 (mem_filter.mp heE).2.1

/-- The spanning purchases and the residual factor-two certificate give the
claimed saving for the supplied anchorless candidate. -/
theorem anchorlessCandidate_saving (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (A : Purchase G) (hA : G.AnchorlessCandidate x A) :
    G.Augments A ∧
      (∑ C ∈ G.components, ∑ D ∈ (G.anchorlessComponents x C).filter
        (fun D => G.oneLeafMass x C D < 1), (2 * G.pairMassIn x C D - D.card + 1)) ≤
        2 * G.cost x - A.card := by
  classical
  let chosen (C : Shore G) :=
    (G.anchorlessComponents x C).filter (fun D => G.oneLeafMass x C D < 1)
  let groups := G.components.biUnion chosen
  obtain ⟨P,R,_,hPin,hTree,_,hRcard,hEq,hAug⟩ := hA
  refine ⟨hAug,?_⟩
  have hchosen (C D : Shore G) (hD : D ∈ chosen C) : D ⊆ C :=
    (anchorless_subset_leaves G x C D (mem_filter.mp hD).1).trans (filter_subset _ _)
  have hsep (C C' D D' : Shore G) (hC : C ∈ G.components) (hC' : C' ∈ G.components)
      (hD : D ∈ chosen C) (hD' : D' ∈ chosen C') (hne : C ≠ C') : Disjoint D D' :=
    Disjoint.mono (hchosen C D hD) (hchosen C' D' hD')
      (component_disjoint_of_ne G C C' hC hC' hne)
  have hgroups : (↑G.components : Set (Shore G)).PairwiseDisjoint chosen := by
    intro C hC C' hC' hne
    change Disjoint (chosen C) (chosen C')
    rw [disjoint_left]
    intro D hD hD'
    obtain ⟨v,hv⟩ := anchorless_nonempty G x C D (mem_filter.mp hD).1
    exact disjoint_left.mp (hsep C C' D D hC hC' hD hD' hne) hv hv
  have hdisjointP : (↑groups : Set (Shore G)).PairwiseDisjoint G.internal := by
    intro D hD E hE hne
    obtain ⟨C,hC,hD⟩ := mem_biUnion.mp hD
    obtain ⟨C',hC',hE⟩ := mem_biUnion.mp hE
    exact distinct_anchorless_internal_disjoint G x C C' D E hC hC'
      (mem_filter.mp hD).1 (mem_filter.mp hE).1 hne
  have hdisjointBought : (↑groups : Set (Shore G)).PairwiseDisjoint (fun D => P ∩ G.internal D) := by
    intro D hD E hE hne
    exact Disjoint.mono inter_subset_right inter_subset_right (hdisjointP hD hE hne)
  have hPaid : P = groups.biUnion (fun D => P ∩ G.internal D) := by
    ext e
    constructor
    · intro he
      obtain ⟨D,hD,heD⟩ := hPin e he
      exact mem_biUnion.mpr ⟨D,hD,mem_inter.mpr ⟨he,heD⟩⟩
    · intro he
      obtain ⟨D,_,heD⟩ := mem_biUnion.mp he
      exact (mem_inter.mp heD).1
  have hPcard : (P.card : ℚ) = ∑ D ∈ groups, ((D.card : ℚ) - 1) := by
    conv_lhs => rw [hPaid, card_biUnion hdisjointBought, Nat.cast_sum]
    apply sum_congr rfl
    intro D hD
    have hc : (((P ∩ G.internal D).card : ℕ) : ℚ) + 1 = (D.card : ℚ) := by
      exact_mod_cast (hTree D hD).2.1
    linarith
  have hpconn (e : Fin G.m) (he : e ∈ P) :
      G.freeConnected (G.protectedByPairs P) (G.link e).1 (G.link e).2 := by
    obtain ⟨D,hD,heD⟩ := hPin e he
    obtain ⟨C,hC,hDC⟩ := mem_biUnion.mp hD
    have heC := (internal_iff_end_subset G C e).mpr
      (((internal_iff_end_subset G D e).mp heD).trans (hchosen C D hDC))
    exact protected_link_connected G P e he (internal_ends_freeConnected G C hC e heC)
  have hsub : groups.biUnion G.internal ⊆ G.eliminatedLinks P := by
    apply biUnion_subset.mpr
    intro D hD e he
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hends := (mem_filter.mp he).2
    exact linkTree_free_connected G (G.protectedByPairs P) D _ (hTree D hD)
      (fun j hj => hpconn j (mem_inter.mp hj).1) _ _ hends.1 hends.2
  have hMass : (∑ D ∈ groups, G.mass x (G.internal D)) ≤ G.mass x (G.eliminatedLinks P) := by
    unfold Instance.mass
    rw [← sum_biUnion hdisjointP]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => (base_boxes G x hx e).1)
  have hsum : (∑ C ∈ G.components, ∑ D ∈ chosen C, (2 * G.pairMassIn x C D - D.card + 1)) =
      ∑ D ∈ groups, (2 * G.mass x (G.internal D) - D.card + 1) := by
    change _ = ∑ D ∈ G.components.biUnion chosen, _
    rw [sum_biUnion hgroups]
    apply sum_congr rfl
    intro C _
    apply sum_congr rfl
    intro D hD
    rw [pairMassIn_eq_internal G x C D (hchosen C D hD)]
  have hc : (A.card : ℚ) ≤ (P.card : ℚ) + R.card := by
    exact_mod_cast (hEq ▸ card_union_le P R)
  rw [hsum]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hPcard ⊢
  linarith

/-- The anchorless estimate follows from the local leaf inequalities and any
certified anchorless candidate for the supplied guide. -/
theorem anchorlessComponentSaving_of_candidate (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (A : Purchase G) (hA : G.AnchorlessCandidate x A) :
    (∀ C ∈ G.components, ∀ D ∈ G.anchorlessComponents x C,
      (D.card : ℚ) ≤ 2 * G.pairMassIn x C D + G.oneLeafMass x C D) ∧
    ∃ B : Purchase G, G.AnchorlessCandidate x B ∧ G.Augments B ∧
      (∑ C ∈ G.components, ∑ D ∈ G.anchorlessComponents x C,
        max 0 (1 - G.oneLeafMass x C D)) ≤
        (∑ C ∈ G.components, ∑ D ∈ (G.anchorlessComponents x C).filter
          (fun D => G.oneLeafMass x C D < 1), (2 * G.pairMassIn x C D - D.card + 1)) ∧
      (∑ C ∈ G.components, ∑ D ∈ (G.anchorlessComponents x C).filter
        (fun D => G.oneLeafMass x C D < 1), (2 * G.pairMassIn x C D - D.card + 1)) ≤
        2 * G.cost x - B.card := by
  obtain ⟨hAug,hCost⟩ := anchorlessCandidate_saving G x hx A hA
  exact ⟨anchorless_component_mass G x hx, A,hA,hAug,anchorless_filtered_deficit G x hx,hCost⟩

private theorem linkTree_insert (G : Instance) (U : Shore G) (J : Purchase G)
    (hJ : G.LinkTree U J) (e : Fin G.m) (u v : Fin G.n) (hu : u ∈ U) (hv : v ∉ U)
    (he : G.link e = (u,v) ∨ G.link e = (v,u)) :
    G.LinkTree (insert v U) (insert e J) := by
  classical
  have hne : e ∉ J := by
    intro hh
    have h := (mem_filter.mp (hJ.1 hh)).2
    rcases he with he | he <;> simp [he, hv] at h
  have hcross (S : Shore G) (hs : ¬ (u ∈ S ↔ v ∈ S)) : e ∈ G.cutLinks S := by
    rw [cutLinks_mem_crosses, crosses_iff_mem_disagrees]
    rcases he with h | h
    · simpa [h] using hs
    · simpa [h, iff_comm] using hs
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases he with he | he <;> simp [he, hu]
    · obtain ⟨_,h₁,h₂⟩ := mem_filter.mp (hJ.1 hj)
      exact mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem h₁,mem_insert_of_mem h₂⟩
  · rw [card_insert_of_notMem hne, card_insert_of_notMem hv]
    exact congrArg (· + 1) hJ.2.1
  · intro S hS hs hproper
    by_cases hpart : (S ∩ U).Nonempty
    · by_cases hall : S ∩ U = U
      · have hUsub : U ⊆ S := fun _ hh => (mem_inter.mp (hall.symm ▸ hh)).1
        have hvS : v ∉ S := by
          intro hh
          apply hproper (Subset.antisymm hS ?_)
          intro a ha
          rcases mem_insert.mp ha with rfl | ha
          · exact hh
          · exact hUsub ha
        exact ⟨e, mem_inter.mpr ⟨mem_insert_self _ _, hcross S (fun h => hvS (h.mp (hUsub hu)))⟩⟩
      · obtain ⟨j,hj⟩ := hJ.2.2 (S ∩ U) inter_subset_right hpart hall
        have hh := (mem_filter.mp (hJ.1 (mem_inter.mp hj).1)).2
        have hc : j ∈ G.cutLinks S := (cutLinks_mem_crosses G S j).mpr (by
          have hc := (cutLinks_mem_crosses G (S ∩ U) j).mp (mem_inter.mp hj).2
          simpa [Instance.crosses,crossesShore,hh.1,hh.2] using hc)
        exact ⟨j,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hj).1,hc⟩⟩
    · have hUonly : ∀ a ∈ U, a ∉ S := fun a ha hb => hpart ⟨a,mem_inter.mpr ⟨hb,ha⟩⟩
      have hvS : v ∈ S := by
        obtain ⟨a,ha⟩ := hs
        rcases mem_insert.mp (hS ha) with rfl | h
        · exact ha
        · exact (hUonly a h ha).elim
      exact ⟨e,mem_inter.mpr ⟨mem_insert_self _ _,hcross S (fun h => hUonly u hu (h.mpr hvS))⟩⟩

private theorem leafPairConnected_has_linkTree (G : Instance) (x : Point G) (D : Shore G)
    (hD : G.leafPairConnected x D) :
    ∃ J : Purchase G, J ⊆ G.supportedLeafPairs x ∧ G.LinkTree D J := by
  classical
  let choices := D.powerset.filter fun U =>
    ∃ J : Purchase G, J ⊆ G.supportedLeafPairs x ∧ G.LinkTree U J
  have hnon : choices.Nonempty := by
    obtain ⟨a,ha⟩ := hD.1
    refine ⟨{a}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),?_⟩⟩
    refine ⟨∅, empty_subset _, empty_subset _, by simp, ?_⟩
    intro S hs hS hneq
    obtain ⟨v,hv⟩ := hS
    have heq := mem_singleton.mp (hs hv)
    exact (hneq (Subset.antisymm hs (singleton_subset_iff.mpr (heq ▸ hv)))).elim
  obtain ⟨U,hU,hmax⟩ := exists_max_image choices Finset.card hnon
  have hsub := mem_powerset.mp (mem_filter.mp hU).1
  obtain ⟨J,hJsupp,hJ⟩ := (mem_filter.mp hU).2
  have hUeq : U = D := by
    by_contra hne
    have hUnon : U.Nonempty := card_pos.mp (by have := hJ.2.1; omega)
    obtain ⟨e,he,_,heD,hcut⟩ := hD.2 U hsub hUnon hne
    have hh : ∃ u ∈ U, ∃ v ∉ U, v ∈ D ∧ (G.link e = (u,v) ∨ G.link e = (v,u)) := by
      rcases (cutLinks_mem_crosses G U e).mp hcut with h | h
      · exact ⟨_,h.1,_,h.2,heD (by simp [Instance.linkEnds]),Or.inl Prod.mk.eta.symm⟩
      · exact ⟨_,h.1,_,h.2,heD (by simp [Instance.linkEnds]),Or.inr Prod.mk.eta.symm⟩
    obtain ⟨u,hu,v,hv,hvD,hEnds⟩ := hh
    have hsub' : insert v U ⊆ D := insert_subset_iff.mpr ⟨hvD,hsub⟩
    have hJsub : insert e J ⊆ G.supportedLeafPairs x := insert_subset_iff.mpr ⟨he,hJsupp⟩
    have hc : insert v U ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr hsub',
      insert e J,hJsub,linkTree_insert G U J hJ e u v hu hv hEnds⟩
    have hh := hmax _ hc
    rw [card_insert_of_notMem hv] at hh
    omega
  exact ⟨J,hJsupp,hUeq ▸ hJ⟩

private theorem leaf_pair_family_spanning_purchase (G : Instance) (x : Point G)
    (chosen : Finset (Shore G))
    (hconn : ∀ D ∈ chosen, G.leafPairConnected x D)
    (hdisjoint : (↑chosen : Set (Shore G)).PairwiseDisjoint G.internal) :
    ∃ P : Purchase G, P ⊆ G.supportedLeafPairs x ∧
      (∀ e ∈ P, ∃ D ∈ chosen, e ∈ G.internal D) ∧
      ∀ D ∈ chosen, G.LinkTree D (P ∩ G.internal D) := by
  classical
  have hExist (D : Shore G) (hD : D ∈ chosen) :
      ∃ J : Purchase G, J ⊆ G.supportedLeafPairs x ∧ G.LinkTree D J :=
    leafPairConnected_has_linkTree G x D (hconn D hD)
  let T (D : Shore G) : Purchase G := if h : D ∈ chosen then (hExist D h).choose else ∅
  have hT (D : Shore G) (h : D ∈ chosen) :
      T D ⊆ G.supportedLeafPairs x ∧ G.LinkTree D (T D) := by
    simpa only [T,dite_eq_left h] using (hExist D h).choose_spec
  let P := chosen.biUnion T
  refine ⟨P, ?_, ?_, ?_⟩
  · exact biUnion_subset.mpr (fun D h => (hT D h).1)
  · intro e he
    obtain ⟨D,hD,he⟩ := mem_biUnion.mp he
    exact ⟨D,hD,(hT D hD).2.1 he⟩
  · intro D hchosen
    have heq : P ∩ G.internal D = T D := by
      ext e
      constructor
      · intro he
        obtain ⟨E,hE,heE⟩ := mem_biUnion.mp (mem_inter.mp he).1
        by_cases hh : D = E
        · exact hh.symm ▸ heE
        · exact (disjoint_left.mp (hdisjoint hchosen hE hh) (mem_inter.mp he).2
            ((hT E hE).2.1 heE)).elim
      · intro he
        exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨D,hchosen,he⟩,(hT D hchosen).2.1 he⟩
    rw [heq]
    exact (hT D hchosen).2

/-- The prepaid part of the anchorless candidate can be chosen as supported
spanning trees of exactly the components selected by the one-leaf threshold. -/
theorem anchorless_spanning_purchase (G : Instance) (x : Point G) :
    let chosen := G.components.biUnion fun C =>
      (G.anchorlessComponents x C).filter fun D => G.oneLeafMass x C D < 1
    ∃ P : Purchase G, P ⊆ G.supportedLeafPairs x ∧
      (∀ e ∈ P, ∃ D ∈ chosen, e ∈ G.internal D) ∧
      ∀ D ∈ chosen, G.LinkTree D (P ∩ G.internal D) := by
  classical
  dsimp only
  let chosen := G.components.biUnion fun C =>
    (G.anchorlessComponents x C).filter fun D => G.oneLeafMass x C D < 1
  have hD (D : Shore G) (h : D ∈ chosen) :
      ∃ C ∈ G.components, D ∈ G.anchorlessComponents x C := by
    obtain ⟨C,hC,hD⟩ := mem_biUnion.mp h
    exact ⟨C,hC,(mem_filter.mp hD).1⟩
  apply leaf_pair_family_spanning_purchase G x chosen
  · intro D h
    obtain ⟨C,_,hC⟩ := hD D h
    exact (mem_filter.mp (mem_filter.mp hC).1).2.1
  · intro D hD' E hE' hne
    obtain ⟨C,hC,hDC⟩ := hD D hD'
    obtain ⟨C',hC',hEC'⟩ := hD E hE'
    exact distinct_anchorless_internal_disjoint G x C C' D E hC hC' hDC hEC' hne


/-! ### Expanding purchases after protected free paths are contracted -/

private theorem freePath_subset_bridge_side (G : Instance) (U : Shore G) (i : Fin G.f)
    (hU : G.cutFree U = {i}) {a b : Fin G.n} (hc : G.freeConnected univ a b)
    (ha : a ∈ U) (hb : b ∈ U) : G.freePathVertices a b ⊆ U := by
  classical
  intro v hv
  by_contra hn
  obtain ⟨u,hu,w,hw,hEnds⟩ : ∃ u ∈ U, ∃ w ∉ U,
      G.free i = (u,w) ∨ G.free i = (w,u) := by
    have hi : i ∈ G.cutFree U := hU.symm ▸ mem_singleton_self i
    rcases (cutFree_mem_crosses G U i).mp hi with h | h
    · exact ⟨_,h.1,_,h.2,Or.inl Prod.mk.eta.symm⟩
    · exact ⟨_,h.1,_,h.2,Or.inr Prod.mk.eta.symm⟩
  have hstay : G.freeConnected
      (univ.filter fun e => (G.free e).1 ≠ v ∧ (G.free e).2 ≠ v) a b := by
    intro W haW hbW
    let Z := (W ∩ U) ∪ ((univ \ U).filter fun _ => u ∈ W)
    have hZ (z : Fin G.n) : z ∈ Z ↔ if z ∈ U then z ∈ W else u ∈ W := by
      by_cases h : z ∈ U <;> by_cases h' : u ∈ W <;> simp [Z,h,h']
    have haZ : a ∈ Z := (hZ a).mpr (by simp [ha,haW])
    have hbZ : b ∉ Z := fun h => hbW (by simpa [hb] using (hZ b).mp h)
    obtain ⟨j,hj⟩ := hc Z haZ hbZ
    have hjZ := (cutFree_mem_crosses G Z j).mp (mem_inter.mp hj).1
    have hnot : ¬ G.crosses Z (G.free i) := by
      rw [crosses_iff_mem_disagrees]
      rcases hEnds with h | h <;> simp [h,hZ,hu,hw]
    have hji : j ≠ i := fun h => hnot (h ▸ hjZ)
    have hjU : (G.free j).1 ∈ U ↔ (G.free j).2 ∈ U := by
      by_contra h
      have hmem := (cutFree_mem_crosses G U j).mpr ((crosses_iff_mem_disagrees G U _).mpr h)
      rw [hU] at hmem
      exact hji (mem_singleton.mp hmem)
    have hboth : (G.free j).1 ∈ U ∧ (G.free j).2 ∈ U := by
      by_cases h₁ : (G.free j).1 ∈ U
      · exact ⟨h₁,hjU.mp h₁⟩
      · have h₂ : (G.free j).2 ∉ U := fun h => h₁ (hjU.mpr h)
        rw [crosses_iff_mem_disagrees, hZ, hZ] at hjZ
        simp [h₁,h₂] at hjZ
    have hjW : G.crosses W (G.free j) := by
      rw [crosses_iff_mem_disagrees, hZ, hZ] at hjZ
      simpa [crosses_iff_mem_disagrees,hboth.1,hboth.2] using hjZ
    exact ⟨j, mem_inter.mpr ⟨(cutFree_mem_crosses G W j).mpr hjW,
      mem_filter.mpr ⟨mem_univ _, fun h => hn (h ▸ hboth.1), fun h => hn (h ▸ hboth.2)⟩⟩⟩
  rcases (mem_filter.mp hv).2 with h | h | h
  · exact hn (h.symm ▸ ha)
  · exact hn (h.symm ▸ hb)
  · exact h hstay

private theorem protected_edge_cut_has_purchase (G : Instance) (P : Purchase G)
    (hp : ∀ e ∈ P, G.freeConnected univ (G.link e).1 (G.link e).2)
    (U : Shore G) (i : Fin G.f) (hU : G.cutFree U = {i}) (hi : i ∈ G.protectedByPairs P) :
    (G.cutLinks U ∩ P).Nonempty := by
  obtain ⟨e,he,ha,hb⟩ := (mem_filter.mp hi).2
  have hic := (cutFree_mem_crosses G U i).mp (hU.symm ▸ mem_singleton_self i)
  have hec : G.crosses U (G.link e) := by
    rw [crosses_iff_mem_disagrees]
    intro heq
    have hconn := hp e he
    by_cases hm : (G.link e).1 ∈ U
    · have hs := freePath_subset_bridge_side G U i hU hconn hm (heq.mp hm)
      exact hic.elim (fun h => h.2 (hs hb)) (fun h => h.2 (hs ha))
    · have hcomp : G.cutFree (univ \ U) = {i} := (cutFree_compl G U).trans hU
      have hs := freePath_subset_bridge_side G (univ \ U) i hcomp hconn
        (by simp [hm]) (by simp [show (G.link e).2 ∉ U from fun h => hm (heq.mpr h)])
      have ha' : (G.free i).1 ∉ U := by simpa using hs ha
      have hb' : (G.free i).2 ∉ U := by simpa using hs hb
      exact hic.elim (fun h => ha' h.1) (fun h => hb' h.1)
  exact ⟨e,mem_inter.mpr ⟨(cutLinks_mem_crosses G U e).mpr hec,he⟩⟩

/-- An augmentation of the residual graph lifts by restoring the prepaid
paths, with the surviving purchase labels mapped back to the original graph. -/
theorem protected_contraction_lifts_augmentation (G H : Instance) (P : Purchase G)
    (π : Fin G.n → Fin H.n) (κ : Fin H.f → Fin G.f) (ι : Fin H.m → Fin G.m)
    (h : FreeContraction G H π κ ι)
    (hπ : ∀ a b, π a = π b ↔ G.freeConnected (G.protectedByPairs P) a b)
    (hp : ∀ e ∈ P, G.freeConnected univ (G.link e).1 (G.link e).2)
    (R : Purchase H) (hR : H.Augments R) :
    G.Augments (P ∪ R.image ι) := by
  classical
  intro U hU
  by_cases hfree : 2 ≤ (G.cutFree U).card
  · exact hfree.trans (Nat.le_add_right _ _)
  by_cases hsat : ∀ a ∈ U, ∀ b, π a = π b → b ∈ U
  · let W := U.image π
    have hpre : shorePreimage π W = U := by
      ext a
      simp only [shorePreimage, mem_filter, mem_univ, true_and]
      constructor
      · intro ha
        obtain ⟨b,hb,heq⟩ := mem_image.mp ha
        exact hsat b hb a heq
      · intro ha
        exact mem_image.mpr ⟨a,ha,rfl⟩
    have hW : H.Proper W := by
      refine ⟨hU.1.image _,?_⟩
      intro heq
      apply hU.2
      rw [← hpre, heq]
      simp [shorePreimage]
    let k : Fin H.f ↪ Fin G.f := ⟨κ,h.freeInj⟩
    let l : Fin H.m ↪ Fin G.m := ⟨ι,h.linkInj⟩
    have hk : G.cutFree U = (H.cutFree W).map k := by
      rw [← hpre]
      exact contraction_cut G H π k G.free H.free h.freeEnds h.allFree W
    have hl : G.cutLinks U = (H.cutLinks W).map l := by
      rw [← hpre]
      exact contraction_cut G H π l G.link H.link h.linkEnds h.allLinks W
    have hcount :
        (G.cutFree U).card + (G.cutLinks U ∩ R.image ι).card =
          (H.cutFree W).card + (H.cutLinks W ∩ R).card := by
      rw [hk, hl, show R.image ι = R.map l from (map_eq_image l R).symm, ← map_inter, card_map, card_map]
    have hsub : G.cutLinks U ∩ R.image ι ⊆ G.cutLinks U ∩ (P ∪ R.image ι) :=
      fun _ he => mem_inter.mpr ⟨(mem_inter.mp he).1,mem_union_right _ (mem_inter.mp he).2⟩
    have hw := hR W hW
    rw [← hcount] at hw
    exact hw.trans (Nat.add_le_add_left (card_le_card hsub) _)
  · push Not at hsat
    obtain ⟨a,ha,b,hab,hb⟩ := hsat
    obtain ⟨i,hi⟩ := (hπ a b).mp hab U ha hb
    obtain ⟨hiU,hiP⟩ := mem_inter.mp hi
    have hU' : G.cutFree U = {i} := by
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hiU)
      rw [card_singleton]
      omega
    obtain ⟨e,he⟩ := protected_edge_cut_has_purchase G P hp U i hU' hiP
    have hpos : 0 < (G.cutLinks U ∩ (P ∪ R.image ι)).card := card_pos.mpr
      ⟨e,mem_inter.mpr ⟨(mem_inter.mp he).1,mem_union_left _ (mem_inter.mp he).2⟩⟩
    rw [hU',card_singleton]
    omega


private def freeCell (G : Instance) (F : Finset (Fin G.f)) (v : Fin G.n) : Shore G :=
  univ.filter (G.freeConnected F v)

private theorem freeCell_eq_iff (G : Instance) (F : Finset (Fin G.f)) (a b : Fin G.n) :
    freeCell G F a = freeCell G F b ↔ G.freeConnected F a b := by
  have hb : b ∈ freeCell G F b := mem_filter.mpr ⟨mem_univ _,freeConnected_refl G b⟩
  constructor
  · intro h
    exact (mem_filter.mp (h.symm ▸ hb)).2
  · intro h
    ext v
    simp only [freeCell, mem_filter, mem_univ, true_and]
    exact ⟨freeConnected_trans G (freeConnected_symm G h),freeConnected_trans G h⟩

/-- Connected cells of any subset of the free forest admit a labelled quotient
that retains exactly the free edges and paid links with distinct projected ends. -/
theorem free_subforest_contraction (G : Instance) (F : Finset (Fin G.f))
    (hk : 2 ≤ G.components.card) :
    ∃ (H : Instance) (π : Fin G.n → Fin H.n) (κ : Fin H.f → Fin G.f) (ι : Fin H.m → Fin G.m),
      FreeContraction G H π κ ι ∧ ∀ a b, π a = π b ↔ G.freeConnected F a b := by
  classical
  let cells := univ.image (freeCell G F)
  let V := {C // C ∈ cells}
  let cell (a : Fin G.n) : V := ⟨freeCell G F a, mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩
  have hcell (a b : Fin G.n) : cell a = cell b ↔ G.freeConnected F a b :=
    Subtype.ext_iff.trans (freeCell_eq_iff G F a b)
  have honto : Function.Surjective cell := by
    intro c
    obtain ⟨a,_,he⟩ := mem_image.mp c.property
    exact ⟨a,Subtype.ext he⟩
  have hcard : 2 ≤ Fintype.card V := by
    have hrep (C : ComponentIndex G) : ∃ a, freeComponent G a = C.val := by
      obtain ⟨a,_,ha⟩ := mem_image.mp C.property
      exact ⟨a,ha⟩
    let f (C : ComponentIndex G) := cell (hrep C).choose
    have hinj : Function.Injective f := by
      intro C D he
      have hc := (hcell _ _).mp he
      have hconn := freeConnected_mono' G (subset_univ F) hc
      have heq := (freeComponent_eq_iff G _ _).mpr hconn
      exact Subtype.ext ((hrep C).choose_spec.symm.trans (heq.trans (hrep D).choose_spec))
    have hm := Fintype.card_le_of_injective f hinj
    exact hk.trans (by simpa using hm)
  let vf := Fintype.equivFin V
  let π := fun a => vf (cell a)
  have hπ (a b : Fin G.n) : π a = π b ↔ G.freeConnected F a b :=
    vf.injective.eq_iff.trans (hcell a b)
  let FS := {i : Fin G.f // π (G.free i).1 ≠ π (G.free i).2}
  let PS := {e : Fin G.m // π (G.link e).1 ≠ π (G.link e).2}
  let ff := Fintype.equivFin FS
  let pf := Fintype.equivFin PS
  let κ := fun i => (ff.symm i).val
  let ι := fun j => (pf.symm j).val
  have hκ : Function.Injective κ := fun _ _ h => ff.symm.injective (Subtype.ext h)
  have hι : Function.Injective ι := fun _ _ h => pf.symm.injective (Subtype.ext h)
  let H : Instance := {
    n := Fintype.card V
    f := Fintype.card FS
    m := Fintype.card PS
    two_vertices := hcard
    free := fun i => (π (G.free (κ i)).1,π (G.free (κ i)).2)
    link := fun i => (π (G.link (ι i)).1,π (G.link (ι i)).2)
    link_loopless := fun i => (pf.symm i).property
    forest := by
      intro i
      have hi : κ i ∉ F := fun h => (ff.symm i).property ((hπ _ _).mpr (freeLabel_connects G F _ h))
      obtain ⟨U,hU⟩ := G.forest (κ i)
      have hc : G.cutFree U = {κ i} := by
        ext j
        rw [cutFree_mem_crosses]
        exact (hU j).trans mem_singleton.symm
      have hsat (a b : Fin G.n) (h : π a = π b) : a ∈ U ↔ b ∈ U := by
        by_contra hn
        have hv := freeConnected_cut_nonempty G F ((hπ a b).mp h) U
          ((crosses_iff_mem_disagrees G U (a,b)).mpr hn)
        rw [hc] at hv
        obtain ⟨j,hj⟩ := hv
        exact hi (mem_singleton.mp (mem_inter.mp hj).1 ▸ (mem_inter.mp hj).2)
      refine ⟨U.image π,?_⟩
      intro j
      have hW (a : Fin G.n) : π a ∈ U.image π ↔ a ∈ U := by
        constructor
        · intro ha
          obtain ⟨b,hb,he⟩ := mem_image.mp ha
          exact (hsat b a he).mp hb
        · intro ha
          exact mem_image.mpr ⟨a,ha,rfl⟩
      have he : κ j = κ i ↔ j = i := hκ.eq_iff
      simpa only [crossesShore,hW,he] using hU (κ j)
  }
  refine ⟨H,π,κ,ι, ?_,hπ⟩
  refine ⟨vf.surjective.comp honto,?_,hκ,hι,fun _ => Or.inl rfl,fun _ => Or.inl rfl,?_,?_⟩
  · intro a b hab
    apply freeConnected_mono' G _ ((hπ a b).mp hab)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(hπ _ _).mpr (freeLabel_connects G F i hi)⟩
  · intro e he
    exact ⟨ff ⟨e,he⟩,by simp [κ]⟩
  · intro e he
    exact ⟨pf ⟨e,he⟩,by simp [ι]⟩

private theorem surviving_mass_after_contraction (G H : Instance) (x : Point G) (P : Purchase G)
    (π : Fin G.n → Fin H.n) (κ : Fin H.f → Fin G.f) (ι : Fin H.m → Fin G.m)
    (h : FreeContraction G H π κ ι)
    (hπ : ∀ a b, π a = π b ↔ G.freeConnected (G.protectedByPairs P) a b) :
    H.cost (fun e => x (ι e)) = G.cost x - G.mass x (G.eliminatedLinks P) ∧
      ∀ i, ι i ∉ G.eliminatedLinks P := by
  classical
  have hsurvive (i : Fin H.m) : ι i ∉ G.eliminatedLinks P := by
    intro hi
    have he := (hπ _ _).mpr (mem_filter.mp hi).2
    have hd := H.link_loopless i
    rcases h.linkEnds i with h' | h'
    · rw [← h'] at hd
      exact hd he
    · rw [← h'] at hd
      exact hd he.symm
  refine ⟨?_,hsurvive⟩
  let l : Fin H.m ↪ Fin G.m := ⟨ι,h.linkInj⟩
  have hset : univ \ G.eliminatedLinks P = univ.map l := by
    ext e
    simp only [mem_sdiff, mem_univ, true_and, mem_map]
    constructor
    · intro he
      have hneq : π (G.link e).1 ≠ π (G.link e).2 := fun h' =>
        he (mem_filter.mpr ⟨mem_univ _,(hπ _ _).mp h'⟩)
      obtain ⟨i,hi⟩ := h.allLinks e hneq
      exact ⟨i,hi⟩
    · rintro ⟨i,rfl⟩
      exact hsurvive i
  have hsum := sum_sdiff (f := x) (subset_univ (G.eliminatedLinks P))
  rw [hset,sum_map] at hsum
  change H.cost (fun e => x (ι e)) + G.mass x (G.eliminatedLinks P) = G.cost x at hsum
  linarith

/-- Rounding the ordinary LP with a support-preserving factor-two bound on the
residual instance supplies the anchorless candidate. -/
theorem anchorlessCandidate_from_factor_two
    (factorTwo : ∀ (H : Instance) (y : Point H), H.BaseFeasible y →
      ∃ R : Purchase H, H.Augments R ∧ (∀ e ∈ R, 0 < y e) ∧
        (R.card : ℚ) ≤ 2 * H.cost y)
    (G : Instance) (x : Point G) (hx : G.BaseFeasible x) (hk : 2 ≤ G.components.card) :
    ∃ A : Purchase G, G.AnchorlessCandidate x A := by
  classical
  obtain ⟨P,hPsupp,hLocal,hTree⟩ := anchorless_spanning_purchase G x
  have hp (e : Fin G.m) (he : e ∈ P) :
      G.freeConnected univ (G.link e).1 (G.link e).2 := by
    obtain ⟨D,hD,heD⟩ := hLocal e he
    obtain ⟨C,hC,hDC⟩ := mem_biUnion.mp hD
    have hsub := (anchorless_subset_leaves G x C D (mem_filter.mp hDC).1).trans
      (filter_subset _ _)
    have heC := (internal_iff_end_subset G C e).mpr
      (((internal_iff_end_subset G D e).mp heD).trans hsub)
    exact internal_ends_freeConnected G C hC e heC
  obtain ⟨H,π,κ,ι,hCon,hπ⟩ := free_subforest_contraction G (G.protectedByPairs P) hk
  let y : Point H := fun i => x (ι i)
  have hy : H.BaseFeasible y := (free_contraction_lifts_rows G H π κ ι hCon).2.1 x hx
  obtain ⟨R,hR,hpos,hcost⟩ := factorTwo H y hy
  have haug := protected_contraction_lifts_augmentation G H P π κ ι hCon hπ hp R hR
  obtain ⟨hmass,hsurvive⟩ := surviving_mass_after_contraction G H x P π κ ι hCon hπ
  refine ⟨P ∪ R.image ι, P,R.image ι,hPsupp,hLocal,hTree,?_,?_,rfl,haug⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact ⟨hpos i hi,hsurvive i⟩
  · rw [card_image_of_injective _ hCon.linkInj, ← hmass]
    exact hcost

/-- The complete anchorless saving follows from a support-preserving
factor-two rounding theorem for the ordinary cut LP. -/
theorem anchorlessComponentSaving_from_factor_two
    (factorTwo : ∀ (H : Instance) (y : Point H), H.BaseFeasible y →
      ∃ R : Purchase H, H.Augments R ∧ (∀ e ∈ R, 0 < y e) ∧
        (R.card : ℚ) ≤ 2 * H.cost y)
    (G : Instance) (x : Point G) (hx : G.HalfFeasible x) (hk : 3 ≤ G.components.card) :
    (∀ C ∈ G.components, ∀ D ∈ G.anchorlessComponents x C,
      (D.card : ℚ) ≤ 2 * G.pairMassIn x C D + G.oneLeafMass x C D) ∧
    ∃ A : Purchase G, G.AnchorlessCandidate x A ∧ G.Augments A ∧
      (∑ C ∈ G.components, ∑ D ∈ G.anchorlessComponents x C,
        max 0 (1 - G.oneLeafMass x C D)) ≤
        (∑ C ∈ G.components, ∑ D ∈ (G.anchorlessComponents x C).filter
          (fun D => G.oneLeafMass x C D < 1), (2 * G.pairMassIn x C D - D.card + 1)) ∧
      (∑ C ∈ G.components, ∑ D ∈ (G.anchorlessComponents x C).filter
        (fun D => G.oneLeafMass x C D < 1), (2 * G.pairMassIn x C D - D.card + 1)) ≤
        2 * G.cost x - A.card := by
  have hb := half_base G x hx
  obtain ⟨A,hA⟩ := anchorlessCandidate_from_factor_two factorTwo G x hb (by omega)
  exact anchorlessComponentSaving_of_candidate G x hb A hA

end

end BoundedWeights.ExactLP
