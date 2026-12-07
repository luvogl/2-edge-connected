module

public import Model

/-! Finite minimization and price bounds for thin sets of tree shadows. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

lemma eta_pos {K : ℚ} (hK : 1 ≤ K) : 0 < eta K := by
  unfold eta
  positivity

lemma eta_le_half {K : ℚ} (hK : 1 ≤ K) : eta K ≤ 1/2 := by
  have hp : 1 ≤ K ^ 6 := one_le_pow₀ hK
  have hc : (2 : ℚ) ≤ 10 ^ 19 * K ^ 6 := by
    calc
      (2 : ℚ) ≤ 10 ^ 19 * 1 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  unfold eta
  exact one_div_le_one_div_of_le (by norm_num) hc

lemma eta_lt_one {K : ℚ} (hK : 1 ≤ K) : eta K < 1 :=
  (eta_le_half hK).trans_lt (by norm_num)

lemma thinness_pos {K : ℚ} (hK : 1 ≤ K) : 1 ≤ thinness K :=
  Nat.one_le_ceil_iff.mpr (one_div_pos.mpr (eta_pos hK))

namespace Graph

variable (G : Graph)

lemma links_cost_pos {e : E G} (he : e ∈ G.links) : 0 < G.c e := by
  have hne : G.c e ≠ 0 := by
    intro hz
    apply (mem_sdiff.mp he).2
    simp [free, hz]
  exact lt_of_le_of_ne (G.nonneg e) (Ne.symm hne)

lemma provider_spec {T P : Edges G} {e : E G} (he : e ∈ G.providers T P) :
    e ∈ G.links \ T ∧ P ⊆ G.route T e := by
  classical
  exact mem_filter.mp he

lemma shadowPrice_attained {T P : Edges G} (hn : (G.providers T P).Nonempty) :
    ∃ e ∈ G.providers T P, G.c e = G.shadowPrice T P := by
  rw [shadowPrice, dite_eq_left hn]
  exact mem_image.mp (min'_mem _ _)

lemma shadowPrice_of_cheapest {T P : Edges G} {e : E G} (he : e ∈ G.providers T P)
    (hc : ∀ f ∈ G.providers T P, G.c e ≤ G.c f) : G.shadowPrice T P = G.c e := by
  rw [shadowPrice, dite_eq_left (show (G.providers T P).Nonempty from ⟨e, he⟩)]
  apply le_antisymm (min'_le _ _ (mem_image_of_mem _ he))
  apply le_min'
  intro c hc'
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hc'
  exact hc f hf

private lemma shadowPrice_pos {T P : Edges G} (h : G.shadow T P) :
    0 < G.shadowPrice T P := by
  obtain ⟨e, he, hcost⟩ := shadowPrice_attained G h.2.2
  rw [← hcost]
  exact links_cost_pos G (mem_sdiff.mp (provider_spec G he).1).1

lemma shadowPrice_nonneg (T P : Edges G) : 0 ≤ G.shadowPrice T P := by
  by_cases hn : (G.providers T P).Nonempty
  · obtain ⟨e, _, he⟩ := shadowPrice_attained G hn
    rw [← he]
    exact G.nonneg e
  · simp [shadowPrice, hn]

lemma familyPrice_nonneg (T : Edges G) (C : Finset (Edges G)) : 0 ≤ G.familyPrice T C :=
  sum_nonneg fun P _ => shadowPrice_nonneg G T P

lemma familyPrice_mono {T : Edges G} {C D : Finset (Edges G)} (h : C ⊆ D) :
    G.familyPrice T C ≤ G.familyPrice T D :=
  sum_le_sum_of_subset_of_nonneg h fun P _ _ => shadowPrice_nonneg G T P

lemma drop_spec {U C : Finset (Edges G)} {P : Edges G} :
    P ∈ G.drop U C ↔ P ∈ U ∧ P ⊆ C.biUnion id := by
  classical
  exact mem_filter

lemma drop_subset (U C : Finset (Edges G)) : G.drop U C ⊆ U :=
  fun _ hP => (drop_spec G).mp hP |>.1

lemma drop_nonempty_of_eligible {T : Edges G} {b : ℕ} {U C : Finset (Edges G)}
    (h : G.eligible T b U C) : (G.drop U C).Nonempty := by
  by_contra hn
  have hz := not_nonempty_iff_eq_empty.mp hn
  simpa [hz, familyPrice] using h.2

lemma h_le_ratio {T : Edges G} {b : ℕ} {U C : Finset (Edges G)}
    (hC : G.eligible T b U C) : G.h T b U ≤ G.ratio T U C := by
  classical
  let A := (univ : Finset (Finset (Edges G))).filter (G.eligible T b U)
  let values := A.image (G.ratio T U)
  have hm : G.ratio T U C ∈ values := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hC⟩)
  have hn : values.Nonempty := ⟨_, hm⟩
  have heq : G.h T b U = values.min' hn := by
    unfold h
    exact dite_eq_left hn
  rw [heq]
  exact min'_le values _ hm

private lemma ratio_pos {T : Edges G} {r : V G} {b : ℕ} {U C : Finset (Edges G)}
    (hU : G.reference T r U) (h : G.eligible T b U C) : 0 < G.ratio T U C := by
  obtain ⟨P, hP⟩ := drop_nonempty_of_eligible G h
  have hdrop := (drop_spec G).mp hP
  obtain ⟨f, hf⟩ := (hU.2.1 P hdrop.1).1.1
  obtain ⟨S, hS, _⟩ := mem_biUnion.mp (hdrop.2 hf)
  exact div_pos (sum_pos' (fun A _ => shadowPrice_nonneg G T A)
    ⟨S, hS, shadowPrice_pos G (h.1.1 S hS)⟩) h.2

private lemma eligible_singleton {T : Edges G} {r : V G} {b : ℕ} {U : Finset (Edges G)}
    (hU : G.reference T r U) (hb : 1 ≤ b) {P : Edges G} (hP : P ∈ U) :
    G.eligible T b U {P} ∧ G.ratio T U {P} ≤ 1 := by
  classical
  have hs := (hU.2.1 P hP).1
  have hd : P ∈ G.drop U {P} := (drop_spec G).mpr ⟨hP, by simp⟩
  have hsmall : G.familyPrice T {P} ≤ G.familyPrice T (G.drop U {P}) :=
    familyPrice_mono G (singleton_subset_iff.mpr hd)
  have hpositive : 0 < G.familyPrice T {P} := by
    simpa [familyPrice] using shadowPrice_pos G hs
  have hden := hpositive.trans_le hsmall
  refine ⟨⟨⟨?_, ?_⟩, hden⟩, (div_le_one hden).mpr hsmall⟩
  · intro A hA
    rwa [mem_singleton.mp hA]
  · intro v
    exact (card_le_card (filter_subset _ _)).trans (by simpa using hb)

/-- The finite minimum is attained. The singleton of a reference shadow gives an upper bound. -/
lemma h_attained {T : Edges G} {r : V G} {b : ℕ} {U : Finset (Edges G)}
    (hU : G.reference T r U) (hb : 1 ≤ b) :
    ∃ C, G.eligible T b U C ∧ G.ratio T U C = G.h T b U ∧
      0 < G.h T b U ∧ G.h T b U ≤ 1 := by
  classical
  let A := (univ : Finset (Finset (Edges G))).filter (G.eligible T b U)
  let values := A.image (G.ratio T U)
  obtain ⟨P, hP⟩ := hU.1
  obtain ⟨hPeligible, hPbound⟩ := eligible_singleton G hU hb hP
  have hPmem : {P} ∈ A := mem_filter.mpr ⟨mem_univ _, hPeligible⟩
  have hv : values.Nonempty := ⟨_, mem_image_of_mem _ hPmem⟩
  have hval : G.h T b U = values.min' hv := by
    unfold h
    exact dite_eq_left hv
  obtain ⟨C, hC, hEq⟩ := mem_image.mp (min'_mem values hv)
  have hCel := (mem_filter.mp hC).2
  exact ⟨C, hCel, hEq.trans hval.symm, hval ▸ hEq ▸ ratio_pos G hU hCel,
    hval.symm ▸ (min'_le values _ (mem_image_of_mem _ hPmem)).trans hPbound⟩

end Graph
end BoundedWeights
