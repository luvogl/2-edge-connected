module

public import Solution.Optimization.ExactLP.TreeCuts
public import Solution.Optimization.ExactLP.WordEncoding
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.TreeCuts
import all Solution.Optimization.ExactLP.WordEncoding

/-! # Least-slack duality, uncrossing, and the parity gadget -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

/-! ### Least slack and the crossing property -/

private theorem cut_indicator_submodular {α : Type*} [DecidableEq α] (U W : Finset α)
    (a b : α) (c : ℚ) (hc : 0 ≤ c) :
    (if (a ∈ U ∩ W) ≠ (b ∈ U ∩ W) then c else 0) +
      (if (a ∈ U ∪ W) ≠ (b ∈ U ∪ W) then c else 0) ≤
      (if (a ∈ U) ≠ (b ∈ U) then c else 0) +
      (if (a ∈ W) ≠ (b ∈ W) then c else 0) := by
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
    by_cases ha' : a ∈ W <;> by_cases hb' : b ∈ W <;>
    simp [ha,hb,ha',hb',add_nonneg hc hc]

private theorem sum_finset_cut_submodular {α ι : Type*} [DecidableEq α] [Fintype ι]
    (a b : ι → α) (w : ι → ℚ) (hw : ∀ e, 0 ≤ w e) (U W : Finset α) :
    (∑ e, if (a e ∈ U ∩ W) ≠ (b e ∈ U ∩ W) then w e else 0) +
      (∑ e, if (a e ∈ U ∪ W) ≠ (b e ∈ U ∪ W) then w e else 0) ≤
      (∑ e, if (a e ∈ U) ≠ (b e ∈ U) then w e else 0) +
      (∑ e, if (a e ∈ W) ≠ (b e ∈ W) then w e else 0) := by
  classical
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun e _ => cut_indicator_submodular U W (a e) (b e) (w e) (hw e)

private theorem cutFree_card_as_sum (G : Instance) (U : Shore G) :
    ((G.cutFree U).card : ℚ) = ∑ e : Fin G.f,
      if ((G.free e).1 ∈ U) ≠ ((G.free e).2 ∈ U) then 1 else 0 := by
  classical
  rw [← sum_filter]
  have h : univ.filter (fun e : Fin G.f => ((G.free e).1 ∈ U) ≠ ((G.free e).2 ∈ U)) =
      G.cutFree U := by
    ext e
    simp only [mem_filter,mem_univ,true_and,cutFree_mem_crosses,crosses_iff_mem_disagrees]
    tauto
  rw [h]
  simp

private theorem cutLinks_mass_as_sum (G : Instance) (x : Point G) (U : Shore G) :
    G.mass x (G.cutLinks U) = ∑ e,
      if ((G.link e).1 ∈ U) ≠ ((G.link e).2 ∈ U) then x e else 0 := by
  classical
  rw [mass_as_sum]
  apply sum_congr rfl
  intro e _
  simp only [cutLinks_mem_crosses,crosses_iff_mem_disagrees]
  by_cases ha : (G.link e).1 ∈ U <;> by_cases hb : (G.link e).2 ∈ U <;> simp [ha,hb]

private theorem cutSlack_crossing_submodular (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (U W : Shore G) (hI : G.Proper (U ∩ W)) (hJ : G.Proper (U ∪ W)) :
    G.cutSlack x (U ∩ W) + G.cutSlack x (U ∪ W) ≤ G.cutSlack x U + G.cutSlack x W := by
  classical
  have hne (V : Shore G) (h₁ : U ∩ W ⊆ V) (h₂ : V ⊆ U ∪ W) : G.Proper V :=
    ⟨hI.1.mono h₁,fun h => hJ.2 (Subset.antisymm (subset_univ _) (h ▸ h₂))⟩
  have hU := hne U inter_subset_left subset_union_left
  have hW := hne W inter_subset_right subset_union_right
  have hf := sum_finset_cut_submodular (fun e : Fin G.f => (G.free e).1)
    (fun e => (G.free e).2) (fun _ => 1) (fun _ => zero_le_one) U W
  simp only [← cutFree_card_as_sum G] at hf
  have hp := sum_finset_cut_submodular (fun e : Fin G.m => (G.link e).1)
    (fun e => (G.link e).2) x (fun e => (base_boxes G x hx e).1) U W
  simp only [← cutLinks_mass_as_sum G x] at hp
  simp only [Instance.cutSlack,ite_eq_left hI,ite_eq_left hJ,ite_eq_left hU,ite_eq_left hW]
  linarith

private theorem cutSlack_nonneg (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (U : Shore G) : 0 ≤ G.cutSlack x U := by
  classical
  by_cases hU : G.Proper U
  · have hb := base_cut G x hx U hU
    simp only [Instance.cutSlack,ite_eq_left hU]
    linarith
  · simp [Instance.cutSlack,hU]

private theorem slack_tight_inter_union (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (p : Fin G.n → ℚ) (hp : G.slackPotential x p) (U W : Shore G)
    (hU : (∑ v ∈ U, p v) = G.cutSlack x U) (hW : (∑ v ∈ W, p v) = G.cutSlack x W)
    (hI : (U ∩ W).Nonempty) (hJ : (univ \ (U ∪ W)).Nonempty) :
    (∑ v ∈ U ∩ W, p v) = G.cutSlack x (U ∩ W) ∧
      (∑ v ∈ U ∪ W, p v) = G.cutSlack x (U ∪ W) := by
  classical
  have hJ' : U ∪ W ≠ univ := fun h => by simp [h] at hJ
  have hI' : U ∩ W ≠ univ :=
    fun h => hJ' (Subset.antisymm (subset_univ _) (h ▸ inter_subset_union))
  have h := cutSlack_crossing_submodular G x hx U W ⟨hI,hI'⟩
    ⟨hI.mono inter_subset_union,hJ'⟩
  have hmod := sum_union_inter (s₁ := U) (s₂ := W) (f := p)
  have h₁ := hp.2 (U ∩ W)
  have h₂ := hp.2 (U ∪ W)
  constructor <;> linarith

private def SeparatesShore {α : Type*} (Z : Finset α) (F : Finset (Finset α)) : Prop :=
  ∀ z ∈ Z, ∀ s ∉ Z, ∃ A ∈ F, z ∈ A ∧ s ∉ A

private def ShoresCross {α : Type*} [Fintype α] [DecidableEq α] (A B : Finset α) : Prop :=
  (A ∩ B).Nonempty ∧ (univ \ (A ∪ B)).Nonempty ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A

private def extendByIntersecting {α : Type*} [DecidableEq α]
    (Z : Finset α) (M : α → Finset α) (A : Finset α) : Finset α :=
  A ∪ (Z.filter fun z => (M z ∩ A).Nonempty).biUnion M

private theorem subset_extend_by_intersecting {α : Type*} [DecidableEq α]
    (Z : Finset α) (M : α → Finset α) (A : Finset α) : A ⊆ extendByIntersecting Z M A :=
  subset_union_left

private theorem intersecting_piece_subset {α : Type*} [DecidableEq α]
    (Z : Finset α) (M : α → Finset α) (A : Finset α) {z : α} (hz : z ∈ Z)
    (hi : (M z ∩ A).Nonempty) : M z ⊆ extendByIntersecting Z M A :=
  fun _ hv => mem_union_right _ (mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨hz, hi⟩, hv⟩)

private theorem extend_by_intersecting_closed {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (M : α → Finset α) (F : Finset (Finset α)) (s : α)
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty → (univ \ (A ∪ B)).Nonempty →
      A ∩ B ∈ F ∧ A ∪ B ∈ F)
    (hM : ∀ z ∈ Z, M z ∈ F ∧ s ∉ M z)
    (A : Finset α) (hA : A ∈ F) (hs : s ∉ A) :
    extendByIntersecting Z M A ∈ F ∧ s ∉ extendByIntersecting Z M A := by
  have hadd (I : Finset α) (hI : I ⊆ Z.filter fun z => (M z ∩ A).Nonempty) :
      A ∪ I.biUnion M ∈ F ∧ s ∉ A ∪ I.biUnion M := by
    induction I using Finset.induction_on with
    | empty => simpa using And.intro hA hs
    | @insert z I hz ih =>
      obtain ⟨hF, hOut⟩ := ih ((subset_insert z I).trans hI)
      obtain ⟨hzZ, hzA⟩ := mem_filter.mp (hI (mem_insert_self z I))
      have hcap : ((A ∪ I.biUnion M) ∩ M z).Nonempty := by
        obtain ⟨v, hv⟩ := hzA
        exact ⟨v, mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hv).2, (mem_inter.mp hv).1⟩⟩
      obtain ⟨hMz, hsz⟩ := hM z hzZ
      have hout' : s ∉ (A ∪ I.biUnion M) ∪ M z := fun h => (mem_union.mp h).elim hOut hsz
      have hF' := (hclosed _ hF _ hMz hcap ⟨s, mem_sdiff.mpr ⟨mem_univ _, hout'⟩⟩).2
      simpa only [biUnion_insert, union_assoc, union_left_comm, union_comm] using And.intro hF' hout'
  exact hadd _ Subset.rfl

private theorem subset_overlap_iterate {α : Type*} [DecidableEq α]
    (Z : Finset α) (M : α → Finset α) (fuel : ℕ) (A : Finset α) :
    A ⊆ (extendByIntersecting Z M)^[fuel] A := by
  induction fuel with
  | zero => exact Subset.rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_extend_by_intersecting Z M _)

private theorem overlap_iterate_cover {α : Type*} [DecidableEq α]
    (Z : Finset α) (M : α → Finset α) (z : α) (hz : z ∈ Z) (fuel : ℕ) :
    ∀ v ∈ (extendByIntersecting Z M)^[fuel] (M z),
      ∃ w ∈ Z, v ∈ M w ∧ M w ⊆ (extendByIntersecting Z M)^[fuel] (M z) := by
  induction fuel with
  | zero => exact fun v hv => ⟨z, hz, hv, Subset.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨w, hw, hvm, hsub⟩ := ih v hv
      exact ⟨w, hw, hvm, hsub.trans (subset_extend_by_intersecting Z M _)⟩
    · obtain ⟨w, hw, hvm⟩ := mem_biUnion.mp hv
      obtain ⟨hwZ, hcap⟩ := mem_filter.mp hw
      exact ⟨w, hwZ, hvm, intersecting_piece_subset Z M _ hwZ hcap⟩

/-- For two families that agree on the pieces inside the final shore, a
growing sequence of overlapping pieces that touches a closed shore lies in it. -/
private theorem touching_overlap_iterate_subset {α : Type*} [DecidableEq α]
    (Z : Finset α) (M : α → Finset α) (z : α) (hz : z ∈ Z)
    (A B : Finset α)
    (hpiece : ∀ w ∈ Z, M w ⊆ B → (M w ∩ A).Nonempty → M w ⊆ A)
    (fuel : ℕ) (hsub : (extendByIntersecting Z M)^[fuel] (M z) ⊆ B)
    (htouch : ((extendByIntersecting Z M)^[fuel] (M z) ∩ A).Nonempty) :
    (extendByIntersecting Z M)^[fuel] (M z) ⊆ A := by
  induction fuel with
  | zero => exact hpiece z hz hsub htouch
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hsub htouch ⊢
    let S := (extendByIntersecting Z M)^[n] (M z)
    have hS : S ⊆ extendByIntersecting Z M S := subset_extend_by_intersecting Z M S
    have hprev : (S ∩ A).Nonempty := by
      obtain ⟨v, hv⟩ := htouch
      obtain ⟨hvg, hvA⟩ := mem_inter.mp hv
      rcases mem_union.mp hvg with hvs | hvnew
      · exact ⟨v, mem_inter.mpr ⟨hvs, hvA⟩⟩
      · obtain ⟨w, hw, hvm⟩ := mem_biUnion.mp hvnew
        obtain ⟨hwZ, huv⟩ := mem_filter.mp hw
        have hPw := (intersecting_piece_subset Z M S hwZ huv).trans hsub
        have hA := hpiece w hwZ hPw ⟨v, mem_inter.mpr ⟨hvm, hvA⟩⟩
        obtain ⟨u, hu⟩ := huv
        exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).2, hA (mem_inter.mp hu).1⟩⟩
    have ha := ih (hS.trans hsub) hprev
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact ha hv
    · obtain ⟨w, hw, hvm⟩ := mem_biUnion.mp hv
      obtain ⟨hwZ, hcap⟩ := mem_filter.mp hw
      have hPw := (intersecting_piece_subset Z M S hwZ hcap).trans hsub
      obtain ⟨u, hu⟩ := hcap
      exact hpiece w hwZ hPw ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, ha (mem_inter.mp hu).2⟩⟩ hvm

private def IsLeastSeparatingShore {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (z s : α) (A : Finset α) : Prop :=
  A ∈ F ∧ z ∈ A ∧ s ∉ A ∧ ∀ B ∈ F, z ∈ B → s ∉ B → A ⊆ B

private theorem least_separating_shore_exists {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (z s : α) (hex : ∃ A ∈ F, z ∈ A ∧ s ∉ A)
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty → (univ \ (A ∪ B)).Nonempty →
      A ∩ B ∈ F ∧ A ∪ B ∈ F) :
    ∃ A, IsLeastSeparatingShore F z s A := by
  let candidates := F.filter fun A => z ∈ A ∧ s ∉ A
  obtain ⟨A, hA, hmin⟩ := exists_min_image candidates card
    (let ⟨A, hA, hz, hs⟩ := hex; ⟨A, mem_filter.mpr ⟨hA, hz, hs⟩⟩)
  obtain ⟨hAF, hzA, hsA⟩ := mem_filter.mp hA
  refine ⟨A, hAF, hzA, hsA, fun B hBF hzB hsB => ?_⟩
  have hsU : s ∉ A ∪ B := fun h => (mem_union.mp h).elim hsA hsB
  have hI := (hclosed A hAF B hBF ⟨z, mem_inter.mpr ⟨hzA, hzB⟩⟩
    ⟨s, mem_sdiff.mpr ⟨mem_univ _, hsU⟩⟩).1
  have h := hmin (A ∩ B) (mem_filter.mpr ⟨hI, mem_inter.mpr ⟨hzA, hzB⟩, fun h => hsA (mem_inter.mp h).1⟩)
  have he := eq_of_subset_of_card_le (inter_subset_left : A ∩ B ⊆ A) h
  exact he ▸ inter_subset_right

private def overlapShore {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (M : α → α → Finset α) (z s : α) : Finset α :=
  (extendByIntersecting Z (fun w => M w s))^[Fintype.card α] (M z s)

private def overlapShoreFamily {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (M : α → α → Finset α) : Finset (Finset α) :=
  (Z.product (univ \ Z)).image fun p => overlapShore Z M p.1 p.2

/-- Starting with the least shore for each ordered pair, expanding its overlap
component gives a tight separating family. Each expansion is bounded by
one round per vertex, and the output shores are pairwise noncrossing. -/
private theorem noncrossing_overlap_shore_family {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (F : Finset (Finset α)) (M : α → α → Finset α)
    (hM : ∀ z ∈ Z, ∀ s ∉ Z, IsLeastSeparatingShore F z s (M z s))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty → (univ \ (A ∪ B)).Nonempty →
      A ∩ B ∈ F ∧ A ∪ B ∈ F) :
    let D := overlapShoreFamily Z M
    D ⊆ F ∧ D.card ≤ Z.card * (univ \ Z).card ∧ SeparatesShore Z D ∧
      ∀ A ∈ D, ∀ B ∈ D, ¬ ShoresCross A B := by
  have hshift (z s t : α) (hz : z ∈ Z) (hs : s ∉ Z) (ht : t ∉ Z) (hn : t ∉ M z s) :
      M z s = M z t := by
    obtain ⟨hFs, hzs, hss, hminS⟩ := hM z hz s hs
    obtain ⟨hFt, hzt, _, hminT⟩ := hM z hz t ht
    have hsub := hminT _ hFs hzs hn
    exact Subset.antisymm (hminS _ hFt hzt (fun h => hss (hsub h))) hsub
  have hproper (z s : α) (hz : z ∈ Z) (hs : s ∉ Z) :
      overlapShore Z M z s ∈ F ∧ s ∉ overlapShore Z M z s := by
    let step := extendByIntersecting Z fun v => M v s
    have h (n : ℕ) : step^[n] (M z s) ∈ F ∧ s ∉ step^[n] (M z s) := by
      induction n with
      | zero => exact ⟨(hM z hz s hs).1, (hM z hz s hs).2.2.1⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact extend_by_intersecting_closed Z (fun v => M v s) F s hclosed
          (fun w hw => ⟨(hM w hw s hs).1, (hM w hw s hs).2.2.1⟩) _ ih.1 ih.2
    exact h _
  have hinside (z s : α) (hz : z ∈ Z) (hs : s ∉ Z) : z ∈ overlapShore Z M z s :=
    subset_overlap_iterate Z (fun v => M v s) _ _ (hM z hz s hs).2.1
  have hcontains (z s u : α) (hu : u ∈ Z)
      (hcap : (M u s ∩ overlapShore Z M z s).Nonempty) : M u s ⊆ overlapShore Z M z s := by
    have h := intersecting_piece_subset Z (fun v => M v s) (overlapShore Z M z s) hu hcap
    rw [show extendByIntersecting Z (fun v => M v s) (overlapShore Z M z s) =
      overlapShore Z M z s from inflationary_finset_iteration_fixed _ (subset_extend_by_intersecting Z _)
        _ _ (by omega)] at h
    exact h
  have hcompare (z s w t : α) (hw : w ∈ Z) (hs : s ∉ Z) (ht : t ∉ Z)
      (hnot : s ∉ overlapShore Z M w t)
      (hcap : (overlapShore Z M w t ∩ overlapShore Z M z s).Nonempty) :
      overlapShore Z M w t ⊆ overlapShore Z M z s := by
    apply touching_overlap_iterate_subset Z (fun v => M v t) w hw
      (overlapShore Z M z s) (overlapShore Z M w t) _ _ Subset.rfl hcap
    intro u hu hsub hmeet
    have he := hshift u t s hu ht hs (fun h => hnot (hsub h))
    rw [he] at hmeet ⊢
    exact hcontains z s u hu hmeet
  have hmember (A : Finset α) (hA : A ∈ overlapShoreFamily Z M) :
      ∃ z ∈ Z, ∃ s ∉ Z, A = overlapShore Z M z s := by
    obtain ⟨⟨z, s⟩, hp, rfl⟩ := mem_image.mp hA
    exact ⟨z, (mem_product.mp hp).1, s, (mem_sdiff.mp (mem_product.mp hp).2).2, rfl⟩
  refine ⟨fun A hA => ?_, card_image_le.trans_eq (card_product _ _), ?_, ?_⟩
  · obtain ⟨z, hz, s, hs, rfl⟩ := hmember A hA
    exact (hproper z s hz hs).1
  · intro z hz s hs
    have hp : (z, s) ∈ Z.product (univ \ Z) :=
      mem_product.mpr ⟨hz, mem_sdiff.mpr ⟨mem_univ _, hs⟩⟩
    let f (p : α × α) := overlapShore Z M p.1 p.2
    have himage : f (z, s) ∈ (Z.product (univ \ Z)).image f := mem_image_of_mem f hp
    exact ⟨overlapShore Z M z s, himage, hinside z s hz hs, (hproper z s hz hs).2⟩
  · intro A hA B hB hcross
    obtain ⟨a, ha, s, hs, rfl⟩ := hmember A hA
    obtain ⟨b, hb, t, ht, rfl⟩ := hmember B hB
    let A := overlapShore Z M a s
    let B := overlapShore Z M b t
    change ShoresCross A B at hcross
    by_cases htA : t ∈ A
    · by_cases hsB : s ∈ B
      · obtain ⟨z, hz, htM, hsub⟩ := overlap_iterate_cover Z (fun v => M v s) a ha _ t htA
        have hsM : s ∈ M z t := by
          by_contra hn
          have he := hshift z t s hz ht hs hn
          exact (hM z hz t ht).2.2.1 (he.symm ▸ htM)
        have hMB := hcontains b t z hz ⟨s, mem_inter.mpr ⟨hsM, hsB⟩⟩
        have hzA := hsub (hM z hz s hs).2.1
        have hzB := hMB (hM z hz t ht).2.1
        have hI := (hclosed A (hproper a s ha hs).1 B (hproper b t hb ht).1 hcross.1 hcross.2.1).1
        have hsI : s ∉ A ∩ B := fun h => (hproper a s ha hs).2 (mem_inter.mp h).1
        have hMin := (hM z hz s hs).2.2.2 _ hI (mem_inter.mpr ⟨hzA, hzB⟩) hsI
        exact (hproper b t hb ht).2 (mem_inter.mp (hMin htM)).2
      · exact hcross.2.2.2 (hcompare a s b t hb hs ht hsB (inter_comm A B ▸ hcross.1))
    · exact hcross.2.2.1 (hcompare b t a s ha ht hs htA hcross.1)

private theorem least_pair_shore_table_exists {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (F : Finset (Finset α)) (hsep : SeparatesShore Z F)
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty → (univ \ (A ∪ B)).Nonempty →
      A ∩ B ∈ F ∧ A ∪ B ∈ F) :
    ∃ M : α → α → Finset α, ∀ z ∈ Z, ∀ s ∉ Z, IsLeastSeparatingShore F z s (M z s) := by
  classical
  let h z s (hz : z ∈ Z ∧ s ∉ Z) := least_separating_shore_exists F z s (hsep z hz.1 s hz.2) hclosed
  refine ⟨fun z s => if hz : z ∈ Z ∧ s ∉ Z then Classical.choose (h z s hz) else ∅, ?_⟩
  intro z hz s hs
  simpa only [dite_eq_left (And.intro hz hs)] using Classical.choose_spec (h z s ⟨hz, hs⟩)

private theorem alternating_card (A B : Finset ℕ) (hA : A.Nonempty)
    (hAB : ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∃ b ∈ B, a < b ∧ b < a')
    (hBA : ∀ b ∈ B, ∀ b' ∈ B, b < b' → ∃ a ∈ A, b < a ∧ a < b')
    (hedge : ∀ b ∈ B, (∃ a ∈ A, a < b) ∧ ∃ a ∈ A, b < a) :
    A.card = B.card + 1 := by
  induction B using Finset.strongInductionOn generalizing A
  rename_i B ih
  by_cases hB : B.Nonempty
  · let a := A.min' hA
    let b := B.min' hB
    have ha : a ∈ A := min'_mem _ _
    have hb : b ∈ B := min'_mem _ _
    obtain ⟨l,hl,hlt⟩ := (hedge b hb).1
    have hab := (min'_le A l hl).trans_lt hlt
    have hab' (a' : ℕ) (ha' : a' ∈ A.erase a) : b < a' := by
      obtain ⟨hn,ha'⟩ := mem_erase.mp ha'
      have hlt := (min'_le A a' ha').lt_of_ne (Ne.symm hn)
      obtain ⟨v,hv,hleft,hright⟩ := hAB a ha a' ha' hlt
      exact (min'_le B v hv).trans_lt hright
    have hsub : B.erase b ⊂ B := erase_ssubset hb
    obtain ⟨v,hv,hvb⟩ := (hedge b hb).2
    have hvn : (A.erase a).Nonempty := ⟨v,mem_erase.mpr ⟨by omega,hv⟩⟩
    have hstep := ih (B.erase b) hsub (A.erase a) hvn
      (by
        intro l hl r hr h
        obtain ⟨v,hv,hvl,hvr⟩ := hAB l (mem_erase.mp hl).2 r (mem_erase.mp hr).2 h
        exact ⟨v,mem_erase.mpr ⟨by have := hab' l hl; omega,hv⟩,hvl,hvr⟩)
      (by
        intro l hl r hr h
        obtain ⟨v,hv,hvl,hvr⟩ := hBA l (mem_erase.mp hl).2 r (mem_erase.mp hr).2 h
        have hbl := min'_le B l (mem_erase.mp hl).2
        exact ⟨v,mem_erase.mpr ⟨by omega,hv⟩,hvl,hvr⟩)
      (by
        intro r hr
        have hbr := (min'_le B r (mem_erase.mp hr).2).lt_of_ne (Ne.symm (mem_erase.mp hr).1)
        obtain ⟨v,hv,hvb,hvr⟩ := hBA b hb r (mem_erase.mp hr).2 hbr
        obtain ⟨u,hu,hur⟩ := (hedge r (mem_erase.mp hr).2).2
        exact ⟨⟨v,mem_erase.mpr ⟨by omega,hv⟩,hvr⟩,u,mem_erase.mpr ⟨by omega,hu⟩,hur⟩)
    rw [card_erase_of_mem ha,card_erase_of_mem hb] at hstep
    have := card_pos.mpr hA
    have := card_pos.mpr hB
    omega
  · rw [not_nonempty_iff_eq_empty.mp hB,card_empty,zero_add]
    obtain ⟨a,ha⟩ := hA
    apply card_eq_one.mpr
    refine ⟨a,Subset.antisymm ?_ (singleton_subset_iff.mpr ha)⟩
    intro v hv
    rw [mem_singleton]
    rcases lt_trichotomy a v with h | h | h
    · obtain ⟨b,hb,_⟩ := hAB a ha v hv h
      exact (hB ⟨b,hb⟩).elim
    · exact h.symm
    · obtain ⟨b,hb,_⟩ := hAB v hv a ha h
      exact (hB ⟨b,hb⟩).elim

private def ShoreEssential {α : Type*} (Z : Finset α) (D : Finset (Finset α)) : Prop :=
  ∀ A ∈ D, ∃ z ∈ Z, ∃ s ∉ Z, z ∈ A ∧ s ∉ A ∧
    ∀ B ∈ D, z ∈ B → s ∉ B → B = A

private def decidesSeparatesShore {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (D : Finset (Finset α)) : Decidable (SeparatesShore Z D) := by
  unfold SeparatesShore
  infer_instance

private def dropRedundantShore {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (D : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  @ite _ (SeparatesShore Z (D.erase A)) (decidesSeparatesShore Z (D.erase A)) (D.erase A) D

private theorem separates_shore_mono {α : Type*} [DecidableEq α]
    (Z : Finset α) {D E : Finset (Finset α)} (hDE : D ⊆ E)
    (hD : SeparatesShore Z D) : SeparatesShore Z E := by
  intro z hz s hs
  obtain ⟨A, hA, hzA, hsA⟩ := hD z hz s hs
  exact ⟨A, hDE hA, hzA, hsA⟩

/-- A single pass deletes redundant shores. Once a shore is indispensable, it
remains indispensable in every smaller separating family that retains it. -/
private theorem prune_separators_fold {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (order : List (Finset α)) (D : Finset (Finset α)) (hD : SeparatesShore Z D) :
    let E := order.foldl (dropRedundantShore Z) D
    E ⊆ D ∧ SeparatesShore Z E ∧ ∀ A ∈ order, A ∈ E → ¬ SeparatesShore Z (E.erase A) := by
  classical
  induction order generalizing D with
  | nil => exact ⟨Subset.rfl, hD, by simp⟩
  | cons A order ih =>
    by_cases hd : SeparatesShore Z (D.erase A)
    · simp only [List.foldl_cons, dropRedundantShore, ite_eq_left hd, List.mem_cons]
      obtain ⟨hsub, he, hfix⟩ := ih (D.erase A) hd
      refine ⟨hsub.trans (erase_subset _ _), he, ?_⟩
      rintro W (rfl | hw) hW
      · exact ((mem_erase.mp (hsub hW)).1 rfl).elim
      · exact hfix W hw hW
    · simp only [List.foldl_cons, dropRedundantShore, ite_eq_right hd, List.mem_cons]
      obtain ⟨hsub, he, hfix⟩ := ih D hD
      refine ⟨hsub, he, ?_⟩
      rintro W (rfl | hw) hW
      · exact fun h => hd (separates_shore_mono Z (erase_subset_erase W hsub) h)
      · exact hfix W hw hW

private def overlapShoreOrder {n : ℕ} (Z : Finset (Fin n))
    (M : Fin n → Fin n → Finset (Fin n)) : List (Finset (Fin n)) :=
  ((List.finRange n).filter fun z => decide (z ∈ Z)).flatMap fun z =>
    ((List.finRange n).filter fun s => decide (s ∉ Z)).map fun s => overlapShore Z M z s

private theorem overlap_shore_order_toFinset {n : ℕ} (Z : Finset (Fin n))
    (M : Fin n → Fin n → Finset (Fin n)) :
    (overlapShoreOrder Z M).toFinset = overlapShoreFamily Z M := by
  ext A
  simp only [List.mem_toFinset, overlapShoreOrder, List.mem_flatMap, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map, overlapShoreFamily, mem_image,
    Prod.exists]
  constructor
  · rintro ⟨z, hz, s, hs, h⟩
    exact ⟨z, s, mem_product.mpr ⟨hz, mem_sdiff.mpr ⟨mem_univ _, hs⟩⟩, h⟩
  · rintro ⟨z, s, hpair, h⟩
    obtain ⟨hz, hs⟩ := mem_product.mp hpair
    exact ⟨z, hz, s, (mem_sdiff.mp hs).2, h⟩

private def pruneSlackShoreOrder {n : ℕ} (Z : Finset (Fin n)) (order : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  let E := order.foldl (dropRedundantShore Z) order.toFinset
  order.dedup.filter fun A => decide (A ∈ E)

/-- Use the vertex order to list the expanded shores and prune them once.
Deduplicating the filtered list gives the same family in a fixed order. -/
private def recoverSlackCutFamily {n : ℕ} (Z : Finset (Fin n))
    (M : Fin n → Fin n → Finset (Fin n)) : List (Finset (Fin n)) :=
  pruneSlackShoreOrder Z (overlapShoreOrder Z M)

private theorem pruned_separating_shore_list {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (order : List (Finset α)) (hD : SeparatesShore Z order.toFinset) :
    let E := order.foldl (dropRedundantShore Z) order.toFinset
    E ⊆ order.toFinset ∧ SeparatesShore Z E ∧ ShoreEssential Z E := by
  classical
  intro E
  obtain ⟨hsub, hsep, hfix⟩ := prune_separators_fold Z order order.toFinset hD
  refine ⟨hsub, hsep, ?_⟩
  intro A hA
  by_contra! hn
  have h : SeparatesShore Z (E.erase A) := by
    intro z hz s hs
    obtain ⟨B, hB, hzB, hsB⟩ := hsep z hz s hs
    by_cases h : B = A
    · subst B
      obtain ⟨C, hC, hzC, hsC, hne⟩ := hn z hz s hs hzB hsB
      exact ⟨C, mem_erase.mpr ⟨hne, hC⟩, hzC, hsC⟩
    · exact ⟨B, mem_erase.mpr ⟨h, hB⟩, hzB, hsB⟩
  exact hfix A (List.mem_toFinset.mp (hsub hA)) hA h

private theorem recover_slack_cut_family_spec {n : ℕ} (Z : Finset (Fin n))
    (F : Finset (Finset (Fin n))) (M : Fin n → Fin n → Finset (Fin n))
    (hM : ∀ z ∈ Z, ∀ s ∉ Z, IsLeastSeparatingShore F z s (M z s))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty → (univ \ (A ∪ B)).Nonempty →
      A ∩ B ∈ F ∧ A ∪ B ∈ F) :
    let L := recoverSlackCutFamily Z M
    let E := L.toFinset
    L.Nodup ∧ E ⊆ F ∧ E.card ≤ Z.card * (univ \ Z).card ∧
      SeparatesShore Z E ∧ ShoreEssential Z E ∧ ∀ A ∈ E, ∀ B ∈ E, ¬ ShoresCross A B := by
  intro L E
  obtain ⟨hDF, hcard, hD, hnc⟩ := noncrossing_overlap_shore_family Z F M hM hclosed
  let order := overlapShoreOrder Z M
  have heq : order.toFinset = overlapShoreFamily Z M := overlap_shore_order_toFinset Z M
  have horder : SeparatesShore Z order.toFinset := heq.symm ▸ hD
  let E' := order.foldl (dropRedundantShore Z) order.toFinset
  obtain ⟨hsub, hsep, hEss⟩ := pruned_separating_shore_list Z order horder
  have hresult : E = E' := by
    ext A
    change A ∈ (order.dedup.filter fun B => decide (B ∈ E')).toFinset ↔ A ∈ E'
    simp only [List.mem_toFinset, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩⟩
  have hnodup : L.Nodup := (List.nodup_dedup _).filter _
  have hsub' : E' ⊆ overlapShoreFamily Z M := heq ▸ hsub
  rw [hresult]
  exact ⟨hnodup, hsub'.trans hDF, (card_le_card hsub').trans hcard, hsep, hEss,
    fun A hA B hB => hnc A (hsub' hA) B (hsub' hB)⟩

private theorem noncrossing_constant_outside {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (h : ¬ ShoresCross A B)
    {u v : α} (hu : u ∈ A) (hv : v ∈ A) (huB : u ∈ B) (hvB : v ∉ B)
    {r s : α} (hr : r ∉ A) (hs : s ∉ A) :
    r ∈ B ↔ s ∈ B := by
  constructor
  · intro hrB
    by_contra hsB
    exact h ⟨⟨u,mem_inter.mpr ⟨hu,huB⟩⟩,⟨s,by simp [hs,hsB]⟩,
      fun h' => hvB (h' hv),fun h' => hr (h' hrB)⟩
  · intro hsB
    by_contra hrB
    exact h ⟨⟨u,mem_inter.mpr ⟨hu,huB⟩⟩,⟨r,by simp [hr,hrB]⟩,
      fun h' => hvB (h' hv),fun h' => hs (h' hsB)⟩

private theorem shoresCross_compl_left {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (h : ShoresCross (univ \ A) B) : ShoresCross A B := by
  classical
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,hn₁,hn₂⟩ := h
  obtain ⟨r,hr,hrB⟩ := not_subset.mp hn₁
  obtain ⟨s,hs,hsA⟩ := not_subset.mp hn₂
  have hcases (z : α) : z ∈ univ \ A ↔ z ∉ A := by simp
  have hvA : v ∈ A := by
    by_contra hn
    exact (mem_sdiff.mp hv).2 (mem_union_left _ ((hcases v).mpr hn))
  exact ⟨⟨s,mem_inter.mpr ⟨not_not.mp (fun h => hsA ((hcases s).mpr h)),hs⟩⟩,
    ⟨r,by simp [(hcases r).mp hr,hrB]⟩,
    fun hh => (mem_sdiff.mp hv).2 (mem_union_right _ (hh hvA)),
    fun hh => (hcases u).mp (mem_inter.mp hu).1 (hh (mem_inter.mp hu).2)⟩

private theorem shoresCross_comm {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (h : ShoresCross A B) : ShoresCross B A := by
  exact ⟨inter_comm A B ▸ h.1,union_comm A B ▸ h.2.1,h.2.2.2,h.2.2.1⟩

private theorem noncrossing_essential_compl {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (D : Finset (Finset α)) (hsep : SeparatesShore Z D)
    (hess : ShoreEssential Z D) (hD : ∀ A ∈ D, ∀ B ∈ D, ¬ ShoresCross A B) :
    let Z' := univ \ Z
    let D' := D.image (fun A => univ \ A)
    SeparatesShore Z' D' ∧ ShoreEssential Z' D' ∧ ∀ A ∈ D', ∀ B ∈ D', ¬ ShoresCross A B := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro s hs z hz
    have hs' : s ∉ Z := by simpa using hs
    have hz' : z ∈ Z := by simpa using hz
    obtain ⟨A,hA,hzA,hsA⟩ := hsep z hz' s hs'
    exact ⟨univ \ A,mem_image.mpr ⟨A,hA,rfl⟩,by simpa using hsA,by simpa using hzA⟩
  · intro A hA
    obtain ⟨V,hVD,rfl⟩ := mem_image.mp hA
    obtain ⟨z,hz,s,hs,hzA,hsA,huniq⟩ := hess V hVD
    refine ⟨s,by simpa using hs,z,by simpa using hz,by simpa using hsA,by simpa using hzA,?_⟩
    intro B hB hsB hzB
    obtain ⟨W,hWD,rfl⟩ := mem_image.mp hB
    exact congrArg (fun W => univ \ W) (huniq W hWD (by simpa using hzB) (by simpa using hsB))
  · intro A hA B hB h
    obtain ⟨V,hVD,rfl⟩ := mem_image.mp hA
    obtain ⟨W,hWD,rfl⟩ := mem_image.mp hB
    exact hD W hWD V hVD (shoresCross_compl_left W V
      (shoresCross_comm V _ (shoresCross_compl_left V _ h)))

private theorem reverse_separator_between {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (D : Finset (Finset α)) (hsep : SeparatesShore Z D)
    (hess : ShoreEssential Z D) (hD : ∀ A ∈ D, ∀ B ∈ D, ¬ ShoresCross A B)
    (A B : Finset α) (hA : A ∈ D) (hB : B ∈ D) (hAB : A ⊂ B) :
    ∃ C ∈ D, A ⊂ univ \ C ∧ univ \ C ⊂ B := by
  classical
  obtain ⟨za,hza,sa,hsa,hzaA,hsaA,huA⟩ := hess A hA
  obtain ⟨zb,hzb,sb,hsb,hzbB,hsbB,huB⟩ := hess B hB
  have hsaB : sa ∈ B := by
    by_contra hn
    exact hAB.ne (huA B hB (hAB.subset hzaA) hn).symm
  have hzbA : zb ∉ A := fun hz => hAB.ne (huB A hA hz (fun hs => hsbB (hAB.subset hs)))
  obtain ⟨C,hC,hzbC,hsaC⟩ := hsep zb hzb sa hsa
  have hCA : C ≠ A := fun h => hzbA (h ▸ hzbC)
  have hCB : C ≠ B := fun h => hsaC (h.symm ▸ hsaB)
  have hzaC : za ∉ C := fun h => hCA (huA C hC h hsaC)
  have hsbC : sb ∈ C := by
    by_contra hn
    exact hCB (huB C hC hzbC hn)
  have hleft : A ⊆ univ \ C := by
    intro v hv
    simp only [mem_sdiff,mem_univ,true_and]
    exact fun h => hzaC ((noncrossing_constant_outside (univ \ A) C
      (fun h' => hD A hA C hC (shoresCross_compl_left A C h'))
      (by simp [hzbA]) (by simp [hsaA]) hzbC hsaC (by simp [hv]) (by simp [hzaA])).mp h)
  have hright : univ \ C ⊆ B := by
    intro v hv
    by_contra hvB
    exact (mem_sdiff.mp hv).2 ((noncrossing_constant_outside B C
      (hD B hB C hC) hzbB hsaB hzbC hsaC hsbB hvB).mp hsbC)
  refine ⟨C,hC,Finset.ssubset_iff_subset_ne.mpr ⟨hleft,?_⟩,Finset.ssubset_iff_subset_ne.mpr ⟨hright,?_⟩⟩
  · exact fun h => hsaA (h.symm ▸ (show sa ∈ univ \ C by simp [hsaC]))
  · exact fun h => (mem_sdiff.mp (h.symm ▸ hzbB)).2 hzbC

private theorem forward_separator_inside_compl {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (D : Finset (Finset α)) (hsep : SeparatesShore Z D)
    (hess : ShoreEssential Z D) (hD : ∀ A ∈ D, ∀ B ∈ D, ¬ ShoresCross A B)
    (i : α) (hi : i ∈ Z) (A : Finset α) (hA : A ∈ D) (hiA : i ∉ A) :
    ∃ C ∈ D, i ∈ C ∧ C ⊂ univ \ A := by
  classical
  obtain ⟨z,hz,s,hs,hzA,hsA,hu⟩ := hess A hA
  obtain ⟨C,hC,hiC,hsC⟩ := hsep i hi s hs
  have hzC : z ∉ C := fun h => hiA (hu C hC h hsC ▸ hiC)
  have hsub : C ⊆ univ \ A := by
    intro v hv
    simp only [mem_sdiff,mem_univ,true_and]
    intro hvA
    exact hzC ((noncrossing_constant_outside (univ \ A) C
      (fun h => hD A hA C hC (shoresCross_compl_left A C h))
      (by simp [hiA]) (by simp [hsA]) hiC hsC (by simp [hvA]) (by simp [hzA])).mp hv)
  exact ⟨C,hC,hiC,Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun h => hsC (h.symm ▸ (show s ∈ univ \ A by simp [hsA]))⟩⟩

private theorem nested_separator_by_card {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (h : ¬ ShoresCross A B) (i j : α)
    (hiA : i ∈ A) (hiB : i ∈ B) (hjA : j ∉ A) (hjB : j ∉ B)
    (hcard : A.card ≤ B.card) : A ⊆ B := by
  classical
  by_contra hn
  have hs : B ⊆ A := by
    by_contra hs
    exact h ⟨⟨i,mem_inter.mpr ⟨hiA,hiB⟩⟩,⟨j,by simp [hjA,hjB]⟩,hn,hs⟩
  exact hn (eq_of_subset_of_card_le hs hcard ▸ Subset.rfl)

private theorem separating_multiplicity_difference {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (D : Finset (Finset α)) (hsep : SeparatesShore Z D)
    (hess : ShoreEssential Z D) (hD : ∀ A ∈ D, ∀ B ∈ D, ¬ ShoresCross A B)
    (i j : α) (hi : i ∈ Z) (hj : j ∉ Z) :
    (D.filter (fun W => i ∈ W)).card = (D.filter (fun W => j ∈ W)).card + 1 := by
  classical
  -- For the fixed pair, orient the separating shores to contain i and exclude j.
  -- The forward and reversed shores alternate in the resulting inclusion order.
  let F := D.filter (fun W => i ∈ W ∧ j ∉ W)
  let R := D.filter (fun W => j ∈ W ∧ i ∉ W)
  let A := F.image card
  let B := R.image (fun W => (univ \ W).card)
  have hF (P Q : Finset α) (hP : P ∈ F) (hQ : Q ∈ F) (h : P.card ≤ Q.card) : P ⊆ Q :=
    nested_separator_by_card P Q (hD P (mem_filter.mp hP).1 Q (mem_filter.mp hQ).1) i j
      (mem_filter.mp hP).2.1 (mem_filter.mp hQ).2.1
      (mem_filter.mp hP).2.2 (mem_filter.mp hQ).2.2 h
  let Dc := D.image (fun W => univ \ W)
  obtain ⟨hcSep,hcEss,hcD⟩ := noncrossing_essential_compl Z D hsep hess hD
  have hci : j ∈ univ \ Z := by simp [hj]
  have hcMem (W : Finset α) (hW : W ∈ D) : univ \ W ∈ Dc := mem_image.mpr ⟨W,hW,rfl⟩
  have hc2 (W : Finset α) : univ \ (univ \ W) = W := by ext v; simp
  have hR (P Q : Finset α) (hP : P ∈ R) (hQ : Q ∈ R)
      (h : (univ \ P).card ≤ (univ \ Q).card) : univ \ P ⊆ univ \ Q := by
    have ⟨hPD,hjP,hiP⟩ := mem_filter.mp hP
    have ⟨hQD,hjQ,hiQ⟩ := mem_filter.mp hQ
    exact nested_separator_by_card _ _ (hcD _ (hcMem P hPD) _ (hcMem Q hQD)) i j
      (by simp [hiP]) (by simp [hiQ]) (by simp [hjP]) (by simp [hjQ]) h
  have hAB (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) (hab : a < b) :
      ∃ v ∈ B, a < v ∧ v < b := by
    obtain ⟨P,hP,rfl⟩ := mem_image.mp ha
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hb
    have hPQ := Finset.ssubset_iff_subset_ne.mpr ⟨hF P Q hP hQ hab.le,fun h => by simp [h] at hab⟩
    obtain ⟨W,hW,h₁,h₂⟩ := reverse_separator_between Z D hsep hess hD P Q
      (mem_filter.mp hP).1 (mem_filter.mp hQ).1 hPQ
    have hWi := h₁.subset (mem_filter.mp hP).2.1
    have hWj : j ∈ W := by
      by_contra hn
      exact (mem_filter.mp hQ).2.2 (h₂.subset (by simp [hn]))
    exact ⟨_,mem_image.mpr ⟨W,mem_filter.mpr ⟨hW,hWj,(mem_sdiff.mp hWi).2⟩,rfl⟩,
      card_lt_card h₁,card_lt_card h₂⟩
  have hBA (a : ℕ) (ha : a ∈ B) (b : ℕ) (hb : b ∈ B) (hab : a < b) :
      ∃ v ∈ A, a < v ∧ v < b := by
    obtain ⟨P,hP,rfl⟩ := mem_image.mp ha
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hb
    have hPQ := Finset.ssubset_iff_subset_ne.mpr ⟨hR P Q hP hQ hab.le,fun h => by simp [h] at hab⟩
    obtain ⟨W,hW,h₁,h₂⟩ := reverse_separator_between _ Dc hcSep hcEss hcD (univ \ P) (univ \ Q)
      (hcMem P (mem_filter.mp hP).1) (hcMem Q (mem_filter.mp hQ).1) hPQ
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hW
    rw [hc2] at h₁ h₂
    have hiV := h₁.subset (by simpa using (mem_filter.mp hP).2.2)
    have hjV := fun hv => (mem_sdiff.mp (h₂.subset hv)).2 (mem_filter.mp hQ).2.1
    exact ⟨_,mem_image.mpr ⟨V,mem_filter.mpr ⟨hV,hiV,hjV⟩,rfl⟩,
      card_lt_card h₁,card_lt_card h₂⟩
  have hedge (b : ℕ) (hb : b ∈ B) :
      (∃ a ∈ A, a < b) ∧ ∃ a ∈ A, b < a := by
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hb
    obtain ⟨hPD,hjP,hiP⟩ := mem_filter.mp hP
    obtain ⟨W,hWD,hiW,hWP⟩ := forward_separator_inside_compl Z D hsep hess hD i hi P hPD hiP
    obtain ⟨V,hVD,hjV,hVP⟩ := forward_separator_inside_compl _ Dc hcSep hcEss hcD j hci
      (univ \ P) (hcMem P hPD) (by simp [hjP])
    obtain ⟨Q,hQD,rfl⟩ := mem_image.mp hVD
    rw [hc2] at hVP
    have hPQ : univ \ P ⊂ Q := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun v hv => ?_,fun h => hVP.ne (by rw [← h,hc2])⟩
      by_contra hn
      exact (mem_sdiff.mp hv).2 (hVP.subset (by simp [hn]))
    exact ⟨⟨_,mem_image.mpr ⟨W,mem_filter.mpr
      ⟨hWD,hiW,fun h => (mem_sdiff.mp (hWP.subset h)).2 hjP⟩,rfl⟩,card_lt_card hWP⟩,
      _,mem_image.mpr ⟨Q,mem_filter.mpr ⟨hQD,hPQ.subset (by simp [hiP]),
        (mem_sdiff.mp hjV).2⟩,rfl⟩,card_lt_card hPQ⟩
  obtain ⟨W,hW,hiW,hjW⟩ := hsep i hi j hj
  have hn : A.Nonempty := ⟨W.card,mem_image.mpr ⟨W,mem_filter.mpr ⟨hW,hiW,hjW⟩,rfl⟩⟩
  have hCa : A.card = F.card := card_image_of_injOn (fun P hP Q hQ h =>
    Subset.antisymm (hF P Q hP hQ h.le) (hF Q P hQ hP h.ge))
  have hCb : B.card = R.card := card_image_of_injOn (fun P hP Q hQ h => by
    have he := Subset.antisymm (hR P Q hP hQ h.le) (hR Q P hQ hP h.ge)
    simpa only [hc2] using congrArg (fun W => univ \ W) he)
  have hc := alternating_card A B hn hAB hBA hedge
  rw [hCa,hCb] at hc
  let K := D.filter fun W => i ∈ W ∧ j ∈ W
  have hiEq : (D.filter fun W => i ∈ W).card = F.card + K.card := by
    have heq : (D.filter fun W => i ∈ W) = F ∪ K := by
      ext W
      by_cases h : j ∈ W <;> simp [F,K,h]
    rw [heq,card_union_of_disjoint]
    exact disjoint_left.mpr (fun W hF hK => (mem_filter.mp hF).2.2 (mem_filter.mp hK).2.2)
  have hjEq : (D.filter fun W => j ∈ W).card = R.card + K.card := by
    have heq : (D.filter fun W => j ∈ W) = R ∪ K := by
      ext W
      by_cases h : i ∈ W <;> simp [R,K,h]
    rw [heq,card_union_of_disjoint]
    exact disjoint_left.mpr (fun W hR hK => (mem_filter.mp hR).2.2 (mem_filter.mp hK).2.1)
  omega

private theorem separating_uniform_multiplicity {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (D : Finset (Finset α)) (hsep : SeparatesShore Z D)
    (hess : ShoreEssential Z D) (hD : ∀ A ∈ D, ∀ B ∈ D, ¬ ShoresCross A B)
    (i j : α) (hi : i ∈ Z) (hj : j ∉ Z) (v : α) :
    (D.filter (fun W => v ∈ W)).card =
      (D.filter (fun W => j ∈ W)).card + if v ∈ Z then 1 else 0 := by
  by_cases hv : v ∈ Z
  · simpa only [hv, ite_true] using separating_multiplicity_difference Z D hsep hess hD v j hv hj
  · have h₁ := separating_multiplicity_difference Z D hsep hess hD i v hi hv
    have h₂ := separating_multiplicity_difference Z D hsep hess hD i j hi hj
    simp only [hv, ite_false, add_zero]
    omega

private theorem sum_shore_prices_of_multiplicity {α : Type*} [Fintype α] [DecidableEq α]
    (Z : Finset α) (D : Finset (Finset α)) (k : ℕ)
    (hcount : ∀ v, (D.filter (fun W => v ∈ W)).card = k + if v ∈ Z then 1 else 0)
    (q : α → ℚ) :
    (∑ W ∈ D, ∑ v ∈ W, q v) = (k : ℚ) * (∑ v, q v) + ∑ v ∈ Z, q v := by
  calc
    (∑ W ∈ D, ∑ v ∈ W, q v) = ∑ W ∈ D, ∑ v, if v ∈ W then q v else 0 := by
      apply sum_congr rfl
      intro W _
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    _ = ∑ v, ∑ W ∈ D, if v ∈ W then q v else 0 := sum_comm
    _ = ∑ v, (((D.filter (fun W => v ∈ W)).card : ℕ) : ℚ) * q v := by
      apply sum_congr rfl
      intro v _
      rw [← sum_filter]
      simp [nsmul_eq_mul]
    _ = ∑ v, ((k : ℚ) * q v + if v ∈ Z then q v else 0) := by
      apply sum_congr rfl
      intro v _
      by_cases hv : v ∈ Z <;> simp [hcount, hv, Nat.cast_add, add_mul]
    _ = (k : ℚ) * (∑ v, q v) + ∑ v ∈ Z, q v := by
      rw [sum_add_distrib, mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter]

private def slackScale (G : Instance) (x : Point G) : ℕ := ∏ e, (x e).den

/-- A single product of denominators of input coordinates clears every cut
slack. Its factors are indexed by the input links. -/
private theorem scaled_cut_slacks (G : Instance) (x : Point G) :
    0 < slackScale G x ∧
      ∃ c : Shore G → ℤ, ∀ W, (c W : ℚ) = (slackScale G x : ℚ) * G.cutSlack x W := by
  classical
  let D := slackScale G x
  have hD : 0 < D := prod_pos (fun i _ => (x i).pos)
  have hlink (e : Fin G.m) : integralAtScale D (x e) :=
    integral_at_scale_of_den_dvd D (x e) (dvd_prod_of_mem (fun e => (x e).den) (mem_univ e))
  choose w hw using hlink
  refine ⟨hD, fun W => if G.Proper W then
    (D : ℤ) * (G.cutFree W).card + ∑ e ∈ G.cutLinks W, w e - 2 * (D : ℤ) else 0, ?_⟩
  intro W
  by_cases hW : G.Proper W
  · simp only [Instance.cutSlack, hW, ite_true, Int.cast_sub, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_ofNat, hw, Instance.mass]
    rw [← mul_sum]
    change _ = (D : ℚ) * _
    ring
  · simp [Instance.cutSlack, hW]

private theorem upper_bound_on_cut_slack (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (W : Shore G) : G.cutSlack x W ≤ (G.f : ℚ) + G.m := by
  classical
  by_cases hW : G.Proper W
  · have hf : ((G.cutFree W).card : ℚ) ≤ G.f := by
      exact_mod_cast (card_le_univ (G.cutFree W)).trans_eq (Fintype.card_fin G.f)
    have hmass : G.mass x (G.cutLinks W) ≤ ((G.cutLinks W).card : ℚ) := by
      simpa [Instance.mass] using sum_le_sum (fun e (_ : e ∈ G.cutLinks W) => (base_boxes G x hx e).2)
    have hm : ((G.cutLinks W).card : ℚ) ≤ G.m := by
      exact_mod_cast (card_le_univ (G.cutLinks W)).trans_eq (Fintype.card_fin G.m)
    simp only [Instance.cutSlack, hW, ite_true]
    linarith
  · simp [Instance.cutSlack, hW, add_nonneg]

private theorem scaled_slack_potential_bound (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (c : Shore G → ℤ)
    (hc : ∀ W, (c W : ℚ) = (slackScale G x : ℚ) * G.cutSlack x W)
    (q : Fin G.n → ℤ) (hqsum : (∑ v, q v) = 0) (hq : ∀ W : Shore G, (∑ v ∈ W, q v) ≤ c W) :
    ∀ v, (q v).natAbs ≤ slackScale G x * (G.f + G.m) := by
  have hbound (W : Shore G) : c W ≤ (slackScale G x * (G.f + G.m) : ℕ) := by
    have h : (c W : ℚ) ≤ (slackScale G x : ℚ) * ((G.f : ℚ) + G.m) := by
      rw [hc]
      exact mul_le_mul_of_nonneg_left (upper_bound_on_cut_slack G x hx W) (Nat.cast_nonneg _)
    exact_mod_cast h
  intro v
  have hupper : q v ≤ (slackScale G x * (G.f + G.m) : ℕ) := by
    simpa using (hq {v}).trans (hbound {v})
  have hcomp : (∑ w ∈ univ \ {v}, q w) = -q v := by
    have h := sum_sdiff (f := q) (subset_univ ({v} : Shore G))
    simp only [sum_singleton, hqsum] at h
    omega
  have hlower := (hq (univ \ {v})).trans (hbound (univ \ {v}))
  rw [hcomp] at hlower
  omega

private theorem potential_with_nested_tight_separators (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (X Y : Shore G) (hXY : X ⊆ Y) :
    ∃ p : Fin G.n → ℚ, G.slackPotential x p ∧
      (∃ q : Fin G.n → ℤ, ∀ v, p v = q v / (slackScale G x : ℚ) ∧
        (q v).natAbs ≤ slackScale G x * (G.f + G.m)) ∧
      let F := univ.filter (fun W : Shore G => (∑ v ∈ W, p v) = G.cutSlack x W)
      SeparatesShore X F ∧ SeparatesShore Y F := by
  classical
  -- A single integral maximizer supplies tight separators for both nested shores.
  obtain ⟨hdNat, c, hc⟩ := scaled_cut_slacks G x
  let d : ℚ := slackScale G x
  have hd : 0 < d := Nat.cast_pos.mpr hdNat
  let feasible (q : Fin G.n → ℤ) := (∑ v, q v) = 0 ∧
    ∀ W : Shore G, (∑ v ∈ W, q v) ≤ c W
  let objective (q : Fin G.n → ℤ) := (∑ v ∈ X, q v) + (∑ v ∈ Y, q v)
  let values : Set ℤ := {t | ∃ q, feasible q ∧ objective q = t}
  have hnon : values.Nonempty := by
    refine ⟨0,fun _ => 0,⟨by simp,?_⟩,by simp [objective]⟩
    intro W
    simp only [sum_const_zero]
    exact_mod_cast (show (0 : ℚ) ≤ (c W : ℚ) by rw [hc]; exact mul_nonneg hd.le (cutSlack_nonneg G x hx W))
  have hb : BddAbove values := by
    refine ⟨c X + c Y,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact add_le_add (hq.2 X) (hq.2 Y)
  obtain ⟨t,⟨q,hq,rfl⟩,hmax⟩ := Int.exists_greatest_of_bdd hb hnon
  let p (v : Fin G.n) : ℚ := q v / d
  have hp (W : Shore G) : (∑ v ∈ W, p v) = ((∑ v ∈ W, q v : ℤ) : ℚ) / d := by
    simp [p,Int.cast_sum,div_eq_mul_inv,sum_mul]
  have hnum := scaled_slack_potential_bound G x hx c hc q hq.1 hq.2
  refine ⟨p, ⟨?_, ?_⟩, ⟨q, fun v => ⟨rfl, hnum v⟩⟩, ?_⟩
  · rw [hp,hq.1,Int.cast_zero,zero_div]
  · intro W
    rw [hp,div_le_iff₀ hd, mul_comm _ d,← hc]
    exact_mod_cast hq.2 W
  let tight := univ.filter (fun W : Shore G => (∑ v ∈ W, p v) = G.cutSlack x W)
  have hsep (z s : Fin G.n) (hgain : (if z ∈ X then (1 : ℤ) else 0) -
        (if s ∈ X then 1 else 0) + ((if z ∈ Y then 1 else 0) - (if s ∈ Y then 1 else 0)) > 0) :
      ∃ W ∈ tight, z ∈ W ∧ s ∉ W := by
    by_contra hn
    let q' (v : Fin G.n) := q v + (if v = z then 1 else 0) - (if v = s then 1 else 0)
    have hq' (W : Shore G) : (∑ v ∈ W, q' v) = (∑ v ∈ W, q v) +
        (if z ∈ W then 1 else 0) - (if s ∈ W then 1 else 0) := by
      simp [q',sum_add_distrib,sum_sub_distrib]
    have hf : feasible q' := by
      refine ⟨by simp [hq',hq.1],?_⟩
      intro W
      rw [hq']
      have hu := hq.2 W
      by_cases hz : z ∈ W <;> by_cases hs : s ∈ W
      · simp [hz,hs,hu]
      · have hne : (∑ v ∈ W, q v) ≠ c W := by
          intro h
          apply hn
          refine ⟨W,mem_filter.mpr ⟨mem_univ _,?_⟩,hz,hs⟩
          rw [hp,h,hc,mul_comm]
          exact mul_div_cancel_right₀ _ hd.ne'
        simp only [hz,hs,ite_true,ite_false,sub_zero]
        omega
      · simp only [hz,hs,ite_true,ite_false,add_zero]
        omega
      · simp [hz,hs,hu]
    have hh : objective q' ≤ objective q := hmax (objective q') ⟨q',hf,rfl⟩
    unfold objective at hh
    rw [hq',hq'] at hh
    omega
  constructor
  · intro z hz s hs
    have hzY := hXY hz
    apply hsep z s
    by_cases h : s ∈ Y <;> simp [hz,hs,hzY,h]
  · intro z hz s hs
    have hsX : s ∉ X := fun h => hs (hXY h)
    apply hsep z s
    by_cases h : z ∈ X <;> simp [hz,hs,hsX,h]

private noncomputable def slackTightShores (G : Instance) (x : Point G)
    (p : Fin G.n → ℚ) : Finset (Shore G) :=
  univ.filter fun W => (∑ v ∈ W, p v) = G.cutSlack x W

private theorem slack_tight_shores_closed (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (p : Fin G.n → ℚ) (hp : G.slackPotential x p)
    (A : Shore G) (hA : A ∈ slackTightShores G x p)
    (B : Shore G) (hB : B ∈ slackTightShores G x p)
    (hI : (A ∩ B).Nonempty) (hJ : (univ \ (A ∪ B)).Nonempty) :
    A ∩ B ∈ slackTightShores G x p ∧ A ∪ B ∈ slackTightShores G x p := by
  obtain ⟨h₁, h₂⟩ := slack_tight_inter_union G x hx p hp A B
    (mem_filter.mp hA).2 (mem_filter.mp hB).2 hI hJ
  exact ⟨mem_filter.mpr ⟨mem_univ _, h₁⟩, mem_filter.mpr ⟨mem_univ _, h₂⟩⟩

/-- The computed family certifies the value of the supplied potential.
Its multiplicity differs from the indicator of the prescribed shore by a
constant, which cancels against the potential's zero total. -/
private theorem recovered_slack_family_attains (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (p : Fin G.n → ℚ) (hp : G.slackPotential x p)
    (Z : Shore G) (M : Fin G.n → Fin G.n → Shore G)
    (hM : ∀ z ∈ Z, ∀ s ∉ Z, IsLeastSeparatingShore (slackTightShores G x p) z s (M z s)) :
    let D := recoverSlackCutFamily Z M
    let E := D.toFinset
    D.Nodup ∧ E.card ≤ Z.card * (univ \ Z).card ∧
      G.admissibleFamily E ∧ G.sameCutParity E Z ∧ G.familySlack x E = ∑ v ∈ Z, p v ∧
      ∀ q, G.slackPotential x q → (∑ v ∈ Z, q v) ≤ ∑ v ∈ Z, p v := by
  classical
  intro D E
  obtain ⟨hlist, hEF, hcard, hE, hEss, hnc⟩ :=
    recover_slack_cut_family_spec Z (slackTightShores G x p) M hM (slack_tight_shores_closed G x hx p hp)
  refine ⟨hlist, hcard, ?_⟩
  by_cases hZ : G.Proper Z
  · have hadm : G.admissibleFamily E := by
      intro W hW
      obtain ⟨v,_,w,_,hv,hw,_⟩ := hEss W hW
      exact ⟨⟨v,hv⟩,fun h => hw (h.symm ▸ mem_univ w)⟩
    obtain ⟨i,hi⟩ := hZ.1
    obtain ⟨j,hj⟩ : ∃ j, j ∉ Z := by
      by_contra! h
      exact hZ.2 (Subset.antisymm (subset_univ _) (fun u _ => h u))
    let N (v : Fin G.n) := (E.filter (fun W => v ∈ W)).card
    let k := N j
    have hcount (v : Fin G.n) : N v = k + if v ∈ Z then 1 else 0 :=
      separating_uniform_multiplicity Z E hE hEss hnc i j hi hj v
    have hpar : G.sameCutParity E Z := by
      by_cases hk : k % 2 = 0
      · left
        ext v
        change (_ ∈ univ.filter (fun w => N w % 2 = 1)) ↔ _
        simp only [mem_filter,mem_univ,true_and,hcount]
        have hOdd : (k + 1) % 2 = 1 := by omega
        by_cases hv : v ∈ Z <;> simp [hv,hk,hOdd]
      · right
        ext v
        change (_ ∈ univ.filter (fun w => N w % 2 = 1)) ↔ _
        simp only [mem_filter,mem_univ,true_and,mem_sdiff,hcount]
        have hEven : (k + 1) % 2 = 0 := by omega
        have hOdd : k % 2 = 1 := by omega
        by_cases hv : v ∈ Z <;> simp [hv,hEven,hOdd]
    have heq (q : Fin G.n → ℚ) (hsum : (∑ v, q v) = 0) :
        (∑ W ∈ E, ∑ v ∈ W, q v) = ∑ v ∈ Z, q v := by
      simpa only [hsum, mul_zero, zero_add] using sum_shore_prices_of_multiplicity Z E k hcount q
    have hval : G.familySlack x E = ∑ v ∈ Z, p v := by
      rw [← heq p hp.1]
      apply sum_congr rfl
      intro W hW
      exact (mem_filter.mp (hEF hW)).2.symm
    refine ⟨hadm, hpar, hval, ?_⟩
    intro q hq
    rw [← heq q hq.1,← hval]
    exact sum_le_sum fun W _ => hq.2 W
  · have hEmpty : E = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨A, hA⟩
      obtain ⟨z, hz, s, hs, _⟩ := hEss A hA
      exact hZ ⟨⟨z, hz⟩, fun h => hs (h.symm ▸ mem_univ _)⟩
    rw [hEmpty]
    have hZ' : Z = ∅ ∨ Z = univ := by
      rw [Instance.Proper, not_and_or, not_not, not_nonempty_iff_eq_empty] at hZ
      exact hZ
    rcases hZ' with rfl | rfl
    · exact ⟨by simp [Instance.admissibleFamily], Or.inl (parityShore_empty G),
        by simp [Instance.familySlack], by simp⟩
    · exact ⟨by simp [Instance.admissibleFamily], Or.inr (by simp [parityShore_empty]),
        by simp [Instance.familySlack, hp.1], fun q hq => by rw [hq.1, hp.1]⟩

private theorem tight_separators_certify_potential (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (p : Fin G.n → ℚ) (hp : G.slackPotential x p) (Z : Shore G)
    (hsep : SeparatesShore Z (slackTightShores G x p)) :
    (∃ D : List (Shore G), D.Nodup ∧ G.admissibleFamily D.toFinset ∧
      G.sameCutParity D.toFinset Z ∧ G.familySlack x D.toFinset = ∑ v ∈ Z, p v ∧
      D.toFinset.card ≤ Z.card * (univ \ Z).card) ∧
      (∀ q, G.slackPotential x q → (∑ v ∈ Z, q v) ≤ ∑ v ∈ Z, p v) := by
  obtain ⟨M, hM⟩ := least_pair_shore_table_exists Z (slackTightShores G x p) hsep
    (slack_tight_shores_closed G x hx p hp)
  obtain ⟨hlist, hcard, hadm, hpar, hval, hmax⟩ := recovered_slack_family_attains G x hx p hp Z M hM
  exact ⟨⟨recoverSlackCutFamily Z M, hlist, hadm, hpar, hval, hcard⟩, hmax⟩

private theorem optimal_slack_potential_exists (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (Z : Shore G) :
    ∃ p, G.slackPotential x p ∧ ∀ q, G.slackPotential x q →
      (∑ v ∈ Z, q v) ≤ ∑ v ∈ Z, p v := by
  obtain ⟨p,hp,_,hsep,_⟩ := potential_with_nested_tight_separators G x hx Z Z Subset.rfl
  exact ⟨p,hp,(tight_separators_certify_potential G x hx p hp Z hsep).2⟩

private noncomputable def slackSupport (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (Z : Shore G) : ℚ :=
  ∑ v ∈ Z, Classical.choose (optimal_slack_potential_exists G x hx Z) v

private theorem slackSupport_eq_of_optimal (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (Z : Shore G) (p : Fin G.n → ℚ) (hp : G.slackPotential x p)
    (h : ∀ q, G.slackPotential x q → (∑ v ∈ Z, q v) ≤ ∑ v ∈ Z, p v) :
    slackSupport G x hx Z = ∑ v ∈ Z, p v := by
  have hs := Classical.choose_spec (optimal_slack_potential_exists G x hx Z)
  exact le_antisymm (h _ hs.1) (hs.2 p hp)

private theorem slackSupport_submodular (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (U W : Shore G) :
    slackSupport G x hx (U ∩ W) + slackSupport G x hx (U ∪ W) ≤
      slackSupport G x hx U + slackSupport G x hx W := by
  classical
  obtain ⟨p,hp,_,hI,hJ⟩ := potential_with_nested_tight_separators G x hx (U ∩ W) (U ∪ W) inter_subset_union
  rw [slackSupport_eq_of_optimal G x hx (U ∩ W) p hp
      (tight_separators_certify_potential G x hx p hp _ hI).2,
    slackSupport_eq_of_optimal G x hx (U ∪ W) p hp
      (tight_separators_certify_potential G x hx p hp _ hJ).2]
  have hmod := sum_union_inter (s₁ := U) (s₂ := W) (f := p)
  have hU := (Classical.choose_spec (optimal_slack_potential_exists G x hx U)).2 p hp
  have hW := (Classical.choose_spec (optimal_slack_potential_exists G x hx W)).2 p hp
  change (∑ v ∈ U, p v) ≤ slackSupport G x hx U at hU
  change (∑ v ∈ W, p v) ≤ slackSupport G x hx W at hW
  linarith

private theorem cutSlack_compl (G : Instance) (x : Point G) (U : Shore G) :
    G.cutSlack x (univ \ U) = G.cutSlack x U := by
  classical
  have hP (W : Shore G) (hW : G.Proper W) : G.Proper (univ \ W) := by
    constructor
    · by_contra hc
      apply hW.2
      ext v
      simp only [mem_univ, iff_true]
      by_contra hn
      exact hc ⟨v,by simp [hn]⟩
    · intro h
      obtain ⟨v,hv⟩ := hW.1
      have hc : v ∈ univ \ W := h.symm ▸ mem_univ v
      exact (mem_sdiff.mp hc).2 hv
  have hh : G.Proper (univ \ U) ↔ G.Proper U := by
    constructor
    · intro h
      have heq : univ \ (univ \ U) = U := by ext v; simp
      exact heq ▸ hP _ h
    · exact hP U
  simp [Instance.cutSlack,hh,cutLinks_compl,cutFree_compl]

private theorem slackSupport_compl (G : Instance) (x : Point G) (hx : G.BaseFeasible x) (U : Shore G) :
    slackSupport G x hx (univ \ U) = slackSupport G x hx U := by
  classical
  have hswap (W : Shore G) : slackSupport G x hx (univ \ W) ≤ slackSupport G x hx W := by
    obtain ⟨p,hp,hopt⟩ := optimal_slack_potential_exists G x hx (univ \ W)
    have hs (Z : Shore G) : (∑ v ∈ univ \ Z, p v) = -(∑ v ∈ Z, p v) := by
      have h := sum_sdiff (f := p) (subset_univ Z)
      rw [hp.1] at h
      linarith
    have hn : G.slackPotential x (fun v => -p v) := by
      refine ⟨by simp [sum_neg_distrib,hp.1],?_⟩
      intro Z
      rw [sum_neg_distrib,← hs,← cutSlack_compl G x Z]
      exact hp.2 _
    rw [slackSupport_eq_of_optimal G x hx _ p hp hopt,hs]
    have h := (Classical.choose_spec (optimal_slack_potential_exists G x hx W)).2 _ hn
    change (∑ v ∈ W, -p v) ≤ slackSupport G x hx W at h
    simpa only [sum_neg_distrib] using h
  have hm : univ \ (univ \ U) = U := by ext v; simp
  have h := hswap (univ \ U)
  rw [hm] at h
  exact le_antisymm (hswap U) h

private theorem slackSupport_symmDiff (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (U W : Shore G) :
    slackSupport G x hx ((U \ W) ∪ (W \ U)) ≤ slackSupport G x hx U + slackSupport G x hx W := by
  classical
  have hI : (U \ W) ∩ (W \ U) = ∅ := by
    ext v
    simp only [mem_inter,mem_sdiff,notMem_empty,iff_false]
    tauto
  have h₁ := slackSupport_submodular G x hx (U \ W) (W \ U)
  rw [hI,show slackSupport G x hx ∅ = 0 by simp [slackSupport],zero_add] at h₁
  have h₂ := slackSupport_submodular G x hx U (univ \ W)
  have hInter : U ∩ (univ \ W) = U \ W := by ext v; simp
  have hUnion : univ \ (U ∪ (univ \ W)) = W \ U := by
    ext v
    simp [and_comm]
  rw [hInter,← slackSupport_compl G x hx (U ∪ (univ \ W)),hUnion,
    slackSupport_compl G x hx W] at h₂
  exact h₁.trans h₂

private theorem parityShore_insert (G : Instance) (U : Shore G) (D : Finset (Shore G))
    (hU : U ∉ D) :
    G.parityShore (insert U D) = (U \ G.parityShore D) ∪ (G.parityShore D \ U) := by
  classical
  ext v
  let n := (D.filter (fun W => v ∈ W)).card
  have hcard : ((insert U D).filter (fun W => v ∈ W)).card = n + if v ∈ U then 1 else 0 := by
    by_cases hv : v ∈ U
    · rw [filter_insert,ite_eq_left hv,card_insert_of_notMem (fun h => hU (mem_filter.mp h).1)]
      simp [n,hv]
    · simp [filter_insert,hv,n]
  simp only [Instance.parityShore,mem_filter,mem_univ,true_and,mem_sdiff,mem_union,hcard]
  change (n + (if v ∈ U then 1 else 0)) % 2 = 1 ↔ _ ∧ ¬ n % 2 = 1 ∨ n % 2 = 1 ∧ _
  have hflip : (n + 1) % 2 = 1 ↔ ¬ n % 2 = 1 := by omega
  by_cases hv : v ∈ U <;> simp [hv,hflip]

private theorem slackSupport_le_familySlack (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (D : Finset (Shore G)) :
    slackSupport G x hx (G.parityShore D) ≤ G.familySlack x D := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [parityShore_empty, Instance.familySlack, slackSupport]
  | @insert W D hW ih =>
    have hWb : slackSupport G x hx W ≤ G.cutSlack x W :=
      (Classical.choose_spec (optimal_slack_potential_exists G x hx W)).1.2 W
    rw [parityShore_insert G W D hW,Instance.familySlack,sum_insert hW]
    exact (slackSupport_symmDiff G x hx W (G.parityShore D)).trans (add_le_add hWb ih)

/-- An optimal potential and an attaining family have short integer and
shore representations. Each essential shore accounts for a different ordered
pair of vertices separated by the prescribed shore. -/
private theorem least_slack_short_certificate (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (U : Shore G) :
    ∃ (p : Fin G.n → ℚ) (q : Fin G.n → ℤ) (D : List (Shore G)),
      D.Nodup ∧ G.admissibleFamily D.toFinset ∧ G.sameCutParity D.toFinset U ∧
      G.familySlack x D.toFinset = G.leastSlack x U ∧
      G.slackPotential x p ∧ (∑ v ∈ U, p v) = G.leastSlack x U ∧
      (∀ r, G.slackPotential x r → (∑ v ∈ U, r v) ≤ G.leastSlack x U) ∧
      D.toFinset.card ≤ U.card * (univ \ U).card ∧
      ∀ v, p v = q v / (slackScale G x : ℚ) ∧ (q v).natAbs ≤ slackScale G x * (G.f + G.m) := by
  obtain ⟨p, hp, ⟨q, hq⟩, hsep, _⟩ := potential_with_nested_tight_separators G x hx U U Subset.rfl
  obtain ⟨⟨D, hlist, hD, hpar, hfamily, hcard⟩, hmax⟩ := tight_separators_certify_potential G x hx p hp U hsep
  obtain ⟨⟨E, _, hEP, hEval⟩, hmin⟩ := leastSlack_attained G x U
  have hpSupport := slackSupport_eq_of_optimal G x hx U p hp hmax
  have hUpper := slackSupport_le_familySlack G x hx E
  rw [hEval] at hUpper
  have hSupport : slackSupport G x hx U = G.leastSlack x U := by
    apply le_antisymm _ ((hmin D.toFinset hD hpar).trans_eq (hfamily.trans hpSupport.symm))
    rcases hEP with h | h
    · rwa [h] at hUpper
    · rwa [h, slackSupport_compl G x hx U] at hUpper
  have he := hpSupport.symm.trans hSupport
  exact ⟨p, q, D, hlist, hD, hpar, hfamily.trans he, hp, he, fun r hr => (hmax r hr).trans_eq he, hcard, hq⟩

private theorem slackSupport_eq_leastSlack (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (U : Shore G) : slackSupport G x hx U = G.leastSlack x U := by
  obtain ⟨p, _, _, _, _, _, _, hp, he, hmax, _, _⟩ := least_slack_short_certificate G x hx U
  exact (slackSupport_eq_of_optimal G x hx U p hp (fun r hr => (hmax r hr).trans_eq he.symm)).trans he

private theorem potential_word_length_bound (G : Instance) (x : Point G)
    (p : Fin G.n → ℚ) (q : Fin G.n → ℤ)
    (hq : ∀ v, p v = q v / (slackScale G x : ℚ) ∧
      (q v).natAbs ≤ slackScale G x * (G.f + G.m)) :
    ((List.ofFn p).flatMap ratWord).length ≤
      G.n * (4 * (pointWord x).length + 2 * (G.f + G.m).size + 7) := by
  let b : ℕ := ∑ e, (x e).den.size
  have hd := (scaled_cut_slacks G x).1
  have hscale : slackScale G x ≤ 2 ^ b := by
    change (∏ e, (x e).den) ≤ 2 ^ (∑ e, (x e).den.size)
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod fun e _ => (Nat.lt_size_self (x e).den).le
  have hbits : b ≤ (pointWord x).length := by
    simp only [pointWord, List.length_flatMap, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    exact sum_le_sum (fun e _ => by rw [rat_word_length]; omega)
  simp only [List.length_flatMap, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  calc
    (∑ v, (ratWord (p v)).length) ≤
        ∑ _ : Fin G.n, (4 * (pointWord x).length + 2 * (G.f + G.m).size + 7) := by
      apply sum_le_sum
      intro v _
      obtain ⟨hden, hnum⟩ := reduced_fraction_size _ _ _ hd (hq v).1
      have hd' := Nat.size_le_size (hden.trans hscale)
      rw [Nat.size_pow] at hd'
      have hn' : (p v).num.natAbs ≤ 2 ^ (b + (G.f + G.m).size) := by
        rw [pow_add]
        exact ((hnum.trans (hq v).2).trans <|
          Nat.mul_le_mul hscale (Nat.lt_size_self (G.f + G.m)).le)
      have hns := Nat.size_le_size hn'
      rw [Nat.size_pow] at hns
      rw [rat_word_length]
      omega
    _ = _ := by simp

private theorem shore_list_word_length (G : Instance) (D : List (Shore G)) :
    (shoreListWord (G := G) D).length = 2 * D.length.size + 1 + D.length * G.n := by
  simp only [shoreListWord, List.length_append, nat_word_length]
  congr 1
  induction D with
  | nil => simp
  | cons U D ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, shoreWord, List.length_ofFn, ih]
    rw [Nat.succ_mul, Nat.add_comm G.n]

/-- The witnesses used by the least-slack oracle have polynomial length in
the challenge's binary encoding of the graph, guide and prescribed shore. -/
private theorem least_slack_encoded_certificate (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (U : Shore G) :
    let L := (graphWord G ++ pointWord x ++ shoreWord (G := G) U).length
    ∃ (p : Fin G.n → ℚ) (D : List (Shore G)),
      D.Nodup ∧ G.admissibleFamily D.toFinset ∧ G.sameCutParity D.toFinset U ∧
      G.familySlack x D.toFinset = G.leastSlack x U ∧
      G.slackPotential x p ∧ (∑ v ∈ U, p v) = G.leastSlack x U ∧
      (∀ r, G.slackPotential x r → (∑ v ∈ U, r v) ≤ G.leastSlack x U) ∧
      ((List.ofFn p).flatMap ratWord ++ shoreListWord (G := G) D).length ≤
        L ^ 3 + 8 * L ^ 2 + 9 * L + 1 := by
  classical
  intro L
  obtain ⟨p, q, D, hlist, hD, hpar, hcost, hp, heq, hmax, hcard, hq⟩ := least_slack_short_certificate G x hx U
  refine ⟨p, D, hlist, hD, hpar, hcost, hp, heq, hmax, ?_⟩
  have hn : G.n ≤ L := by
    simp only [L, graphWord, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have hpoint : (pointWord x).length ≤ L := by simp only [L, List.length_append]; omega
  have hf : G.f.size ≤ L := by
    simp only [L, graphWord, List.length_append, nat_word_length]
    omega
  have hm : G.m.size ≤ L := by
    simp only [L, graphWord, List.length_append, nat_word_length]
    omega
  have hsum : (G.f + G.m).size ≤ L + 1 := by
    have hf' := (Nat.lt_size_self G.f).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hf)
    have hm' := (Nat.lt_size_self G.m).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
    apply Nat.size_le.mpr
    rw [pow_succ]
    omega
  have hpotential : ((List.ofFn p).flatMap ratWord).length ≤ L * (6 * L + 9) :=
    (potential_word_length_bound G x p q hq).trans (Nat.mul_le_mul hn (by omega))
  have hlen : D.length ≤ L ^ 2 := by
    have hb (A : Shore G) : A.card ≤ L :=
      ((card_le_univ A).trans_eq (Fintype.card_fin G.n)).trans hn
    simpa [List.toFinset_card_of_nodup hlist, pow_two] using hcard.trans (Nat.mul_le_mul (hb U) (hb (univ \ U)))
  have hshore : (shoreListWord (G := G) D).length ≤ L ^ 2 * (L + 2) + 1 := by
    calc
      _ = 2 * D.length.size + 1 + D.length * G.n := shore_list_word_length G _
      _ ≤ 2 * D.length + 1 + D.length * G.n := by
        have h := Nat.size_le.mpr (Nat.lt_two_pow_self (n := D.length))
        omega
      _ = D.length * (G.n + 2) + 1 := by ring
      _ ≤ L ^ 2 * (L + 2) + 1 := by gcongr
  rw [List.length_append]
  calc
    _ ≤ L * (6 * L + 9) + (L ^ 2 * (L + 2) + 1) := Nat.add_le_add hpotential hshore
    _ = _ := by ring

/-- The finite parity minimum agrees with an attained maximum over vertex potentials. -/
theorem leastSlack_min_max (G : Instance) (x : Point G) (hx : G.BaseFeasible x) (U : Shore G) :
    (∃ D : Finset (Shore G), G.admissibleFamily D ∧ G.sameCutParity D U ∧
      G.familySlack x D = G.leastSlack x U) ∧
    (∀ D : Finset (Shore G), G.admissibleFamily D → G.sameCutParity D U →
      G.leastSlack x U ≤ G.familySlack x D) ∧
    (∃ p : Fin G.n → ℚ, G.slackPotential x p ∧ (∑ v ∈ U, p v) = G.leastSlack x U) ∧
    (∀ p : Fin G.n → ℚ, G.slackPotential x p → (∑ v ∈ U, p v) ≤ G.leastSlack x U) := by
  obtain ⟨p, D, _, hD, hpar, hfamily, hp, he, hmax, _⟩ := least_slack_encoded_certificate G x hx U
  exact ⟨⟨D.toFinset, hD, hpar, hfamily⟩, (leastSlack_attained G x U).2, ⟨p, hp, he⟩, hmax⟩

theorem leastSlack_symmetric_submodular (G : Instance) (x : Point G) (hx : G.BaseFeasible x) :
    (∀ U : Shore G, G.leastSlack x U = G.leastSlack x (Finset.univ \ U)) ∧
    (∀ U W : Shore G, G.leastSlack x (U ∩ W) + G.leastSlack x (U ∪ W) ≤
      G.leastSlack x U + G.leastSlack x W) := by
  constructor
  · intro U
    simpa only [slackSupport_eq_leastSlack G x hx] using (slackSupport_compl G x hx U).symm
  · intro U W
    simpa only [slackSupport_eq_leastSlack G x hx] using slackSupport_submodular G x hx U W

private theorem gadget_cut_as_sum {α ι : Type*} [DecidableEq α] [Fintype ι]
    (a b : ι → α) (w : ι → ℚ) (Y : Finset α) :
    (∑ e ∈ univ.filter (fun e => decide (a e ∈ Y) ≠ decide (b e ∈ Y)), w e) =
      ∑ e, if (a e ∈ Y) ≠ (b e ∈ Y) then w e else 0 := by
  classical
  rw [sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases ha : a e ∈ Y <;> by_cases hb : b e ∈ Y <;> simp [ha,hb]

private theorem gadget_pathCapacity_as_sums (G : Instance) (x : Point G)
    (Y : Finset G.GadgetVertex) :
    G.pathCutCapacity x Y =
      (∑ e : Fin G.m, if (Sum.inl (G.link e).1 ∈ Y) ≠ (Sum.inr e ∈ Y) then 1 - x e else 0) +
      (∑ e : Fin G.m, if (Sum.inr e ∈ Y) ≠ (Sum.inl (G.link e).2 ∈ Y) then x e else 0) := by
  classical
  rw [Instance.pathCutCapacity,Instance.mass,Instance.firstPathCut,Instance.secondPathCut,
    gadget_cut_as_sum,gadget_cut_as_sum]

private theorem weighted_cut_compl {α ι : Type*} [DecidableEq α] [Fintype α] [Fintype ι]
    (a b : ι → α) (w : ι → ℚ) (Y : Finset α) :
    (∑ e, if (a e ∈ univ \ Y) ≠ (b e ∈ univ \ Y) then w e else 0) =
      ∑ e, if (a e ∈ Y) ≠ (b e ∈ Y) then w e else 0 := by
  classical
  apply sum_congr rfl
  intro e _
  by_cases ha : a e ∈ Y <;> by_cases hb : b e ∈ Y <;> simp [ha,hb]

theorem gadgetObjective_symmetric_submodular (G : Instance) (x : Point G) (hx : G.BaseFeasible x) :
    (∀ Y : Finset G.GadgetVertex, G.gadgetObjective x Y = G.gadgetObjective x (Finset.univ \ Y)) ∧
    (∀ Y Z : Finset G.GadgetVertex, G.gadgetObjective x (Y ∩ Z) + G.gadgetObjective x (Y ∪ Z) ≤
      G.gadgetObjective x Y + G.gadgetObjective x Z) := by
  classical
  obtain ⟨hsymm,hsub⟩ := leastSlack_symmetric_submodular G x hx
  constructor
  · intro Y
    have hO : G.originalShore (univ \ Y) = univ \ G.originalShore Y := by
      ext v
      simp [Instance.originalShore]
    simp only [Instance.gadgetObjective,hO,gadget_pathCapacity_as_sums,weighted_cut_compl]
    rw [← hsymm (G.originalShore Y)]
  · intro Y Z
    have hI : G.originalShore (Y ∩ Z) = G.originalShore Y ∩ G.originalShore Z := by
      ext v
      simp [Instance.originalShore]
    have hJ : G.originalShore (Y ∪ Z) = G.originalShore Y ∪ G.originalShore Z := by
      ext v
      simp [Instance.originalShore]
    have h₀ := hsub (G.originalShore Y) (G.originalShore Z)
    have h₁ := sum_finset_cut_submodular (fun e : Fin G.m => Sum.inl (G.link e).1)
      (fun e => (Sum.inr e : G.GadgetVertex)) (fun e => 1 - x e)
      (fun e => sub_nonneg.mpr (base_boxes G x hx e).2) Y Z
    have h₂ := sum_finset_cut_submodular (fun e : Fin G.m => (Sum.inr e : G.GadgetVertex))
      (fun e => Sum.inl (G.link e).2) x (fun e => (base_boxes G x hx e).1) Y Z
    simp only [Instance.gadgetObjective,hI,hJ,gadget_pathCapacity_as_sums]
    linarith

end BoundedWeights.ExactLP
