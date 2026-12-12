module

public import Model

/-! Cut connectivity, forest component counts, and fundamental cuts. -/

public section
noncomputable section
open scoped BigOperators
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

theorem mem_free_iff (e : E G) : e ∈ G.free ↔ G.c e = 0 := by
  unfold free
  simp only [mem_filter, mem_univ, true_and]

theorem mem_links_iff (e : E G) : e ∈ G.links ↔ G.c e ≠ 0 := by
  simp only [links, mem_sdiff, mem_univ, true_and, mem_free_iff]

theorem mem_cut_iff (A : Edges G) (S : Shore G) (e : E G) :
    e ∈ G.cut A S ↔ e ∈ A ∧ ¬ ((G.ends e).1 ∈ S ↔ (G.ends e).2 ∈ S) :=
  mem_filter

theorem cut_mono {A B : Edges G} (h : A ⊆ B) (S : Shore G) :
    G.cut A S ⊆ G.cut B S := by
  intro e he
  exact (mem_cut_iff G B S e).mpr ⟨h ((mem_cut_iff G A S e).mp he).1,
    ((mem_cut_iff G A S e).mp he).2⟩

theorem cut_union (A B : Edges G) (S : Shore G) :
    G.cut (A ∪ B) S = G.cut A S ∪ G.cut B S := by
  ext e
  simp only [mem_cut_iff, mem_union]
  tauto

theorem cut_insert (e : E G) (A : Edges G) (S : Shore G) :
    G.cut (insert e A) S = if ¬ ((G.ends e).1 ∈ S ↔ (G.ends e).2 ∈ S)
      then insert e (G.cut A S) else G.cut A S := by
  classical
  by_cases h : ¬ ((G.ends e).1 ∈ S ↔ (G.ends e).2 ∈ S)
  · rw [ite_eq_left h]
    ext f
    simp only [mem_cut_iff, mem_insert]
    by_cases hf : f = e <;> simp [hf, h]
  · rw [ite_eq_right h]
    ext f
    simp only [mem_cut_iff, mem_insert]
    by_cases hf : f = e
    · subst f
      tauto
    · simp [hf]

theorem cut_eq_empty_iff (A : Edges G) (S : Shore G) :
    G.cut A S = ∅ ↔ ∀ e ∈ A, (G.ends e).1 ∈ S ↔ (G.ends e).2 ∈ S := by
  classical
  simp only [eq_empty_iff_forall_notMem, mem_cut_iff, not_and, not_not]

theorem joined_iff (A : Edges G) (u v : V G) :
    G.joined A u v ↔ ∀ S, G.cut A S = ∅ → (u ∈ S ↔ v ∈ S) := by
  classical
  constructor
  · intro h S hS
    constructor
    · intro hu
      by_contra hv
      simpa [hS] using h S ⟨hu, hv⟩
    · intro hv
      by_contra hu
      have hc : G.cut A (univ \ S) = ∅ := by
        rw [cut_eq_empty_iff] at hS ⊢
        simpa using fun e he => not_congr (hS e he)
      have hz := h (univ \ S) ⟨by simp [hu], by simp [hv]⟩
      simp [hc] at hz
  · intro h S hS
    by_contra hn
    exact hS.2 ((h S (not_nonempty_iff_eq_empty.mp hn)).mp hS.1)

theorem joined_refl (A : Edges G) (u : V G) : G.joined A u u :=
  (joined_iff G A u u).mpr fun _ _ => Iff.rfl

theorem joined_symm {A : Edges G} {u v : V G} (h : G.joined A u v) :
    G.joined A v u :=
  (joined_iff G A v u).mpr fun S hS => ((joined_iff G A u v).mp h S hS).symm

theorem joined_trans {A : Edges G} {u v w : V G}
    (h₁ : G.joined A u v) (h₂ : G.joined A v w) : G.joined A u w :=
  (joined_iff G A u w).mpr fun S hS =>
    ((joined_iff G A u v).mp h₁ S hS).trans ((joined_iff G A v w).mp h₂ S hS)

theorem joined_mono {A B : Edges G} (hAB : A ⊆ B) {u v : V G}
    (h : G.joined A u v) : G.joined B u v :=
  fun S hs => (h S hs).mono (cut_mono G hAB S)

theorem joined_of_mem {A : Edges G} {e : E G} (he : e ∈ A) :
    G.joined A (G.ends e).1 (G.ends e).2 := by
  rw [joined_iff]
  exact fun S hS => (cut_eq_empty_iff G A S).mp hS e he

theorem mem_component_iff (A : Edges G) (u v : V G) :
    v ∈ G.component A u ↔ G.joined A u v := by
  simp only [component, mem_filter, mem_univ, true_and]

theorem component_eq_iff (A : Edges G) (u v : V G) :
    G.component A u = G.component A v ↔ G.joined A u v := by
  constructor
  · intro h
    exact (mem_component_iff G A u v).mp (h ▸ (mem_component_iff G A v v).mpr
      (joined_refl G A v))
  · intro h
    ext w
    simp only [mem_component_iff]
    exact ⟨joined_trans G (joined_symm G h), joined_trans G h⟩

theorem cut_component (A : Edges G) (u : V G) :
    G.cut A (G.component A u) = ∅ := by
  rw [cut_eq_empty_iff]
  intro e he
  simp only [mem_component_iff]
  have hj := joined_of_mem G he
  exact ⟨fun h => joined_trans G h hj, fun h => joined_trans G h (joined_symm G hj)⟩

theorem joined_insert_iff (A : Edges G) (e : E G) (u v : V G) :
    G.joined (insert e A) u v ↔ G.joined A u v ∨
      (G.joined A u (G.ends e).1 ∧ G.joined A (G.ends e).2 v) ∨
      (G.joined A u (G.ends e).2 ∧ G.joined A (G.ends e).1 v) := by
  classical
  have hmono {p q : V G} := joined_mono G (subset_insert e A) (u := p) (v := q)
  have he := joined_of_mem G (mem_insert_self e A)
  constructor
  · intro huv
    by_contra h
    push Not at h
    let S : Shore G := G.component A u
    let L : Shore G := G.component A (G.ends e).1
    let R : Shore G := G.component A (G.ends e).2
    have hu : u ∈ S := (mem_component_iff G A u u).mpr (joined_refl G A u)
    have hv : v ∉ S := fun hv => h.1 ((mem_component_iff G A u v).mp hv)
    have hUnion (C D : Shore G) (hC : G.cut A C = ∅) (hD : G.cut A D = ∅) :
        G.cut A (C ∪ D) = ∅ := by
      rw [cut_eq_empty_iff] at hC hD ⊢
      intro f hf
      simp only [mem_union]
      exact or_congr (hC f hf) (hD f hf)
    have hNo (W : Shore G) (hW : G.cut A W = ∅) (huW : u ∈ W) (hvW : v ∉ W)
        (hEnds : (G.ends e).1 ∈ W ↔ (G.ends e).2 ∈ W) : False := by
      have hEmpty : G.cut (insert e A) W = ∅ := by simp [cut_insert, hEnds, hW]
      exact hvW (((joined_iff G _ _ _).mp huv W hEmpty).mp huW)
    by_cases hl : (G.ends e).1 ∈ S
    · have hvR : v ∉ R := fun hvR => h.2.1 ((mem_component_iff G _ _ _).mp hl)
        ((mem_component_iff G _ _ _).mp hvR)
      exact hNo (S ∪ R) (hUnion S R (cut_component G _ _) (cut_component G _ _))
        (mem_union_left _ hu) (by simp [hv, hvR])
        (iff_of_true (mem_union_left _ hl) (mem_union_right _
          ((mem_component_iff G _ _ _).mpr (joined_refl G _ _))))
    · by_cases hr : (G.ends e).2 ∈ S
      · have hvL : v ∉ L := fun hvL => h.2.2 ((mem_component_iff G _ _ _).mp hr)
          ((mem_component_iff G _ _ _).mp hvL)
        exact hNo (S ∪ L) (hUnion S L (cut_component G _ _) (cut_component G _ _))
          (mem_union_left _ hu) (by simp [hv, hvL])
          (iff_of_true (mem_union_right _
            ((mem_component_iff G _ _ _).mpr (joined_refl G _ _))) (mem_union_left _ hr))
      · exact hNo S (cut_component G _ _) hu hv (iff_of_false hl hr)
  · rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact hmono h
    · exact joined_trans G (hmono h₁) (joined_trans G he (hmono h₂))
    · exact joined_trans G (hmono h₁) (joined_trans G (joined_symm G he) (hmono h₂))

theorem component_insert (A : Edges G) (e : E G) (u : V G) :
    G.component (insert e A) u =
      if G.component A u = G.component A (G.ends e).1 ∨
          G.component A u = G.component A (G.ends e).2 then
        G.component A (G.ends e).1 ∪ G.component A (G.ends e).2
      else G.component A u := by
  classical
  by_cases h : G.component A u = G.component A (G.ends e).1 ∨
      G.component A u = G.component A (G.ends e).2
  · rw [ite_eq_left h]
    ext v
    rw [mem_component_iff, joined_insert_iff, mem_union]
    constructor
    · rintro (huv | ⟨_, hv⟩ | ⟨_, hv⟩)
      · have hv := (mem_component_iff G _ _ _).mpr huv
        rcases h with h | h
        · exact Or.inl (h ▸ hv)
        · exact Or.inr (h ▸ hv)
      · exact Or.inr ((mem_component_iff G _ _ _).mpr hv)
      · exact Or.inl ((mem_component_iff G _ _ _).mpr hv)
    · rw [mem_component_iff, mem_component_iff]
      rcases h with h | h
      · have hu := (component_eq_iff G _ _ _).mp h
        rintro (hv | hv)
        · exact Or.inl (joined_trans G hu hv)
        · exact Or.inr (Or.inl ⟨hu, hv⟩)
      · have hu := (component_eq_iff G _ _ _).mp h
        rintro (hv | hv)
        · exact Or.inr (Or.inr ⟨hu, hv⟩)
        · exact Or.inl (joined_trans G hu hv)
  · rw [ite_eq_right h]
    ext v
    rw [mem_component_iff, joined_insert_iff, mem_component_iff]
    simp only [component_eq_iff, not_or] at h
    simp [h.1, h.2]

theorem mem_components_iff (A : Edges G) (C : Shore G) :
    C ∈ G.components A ↔ ∃ u, G.component A u = C := by
  simp [components]

private theorem components_insert_card (A : Edges G) (e : E G)
    (h : ¬ G.joined A (G.ends e).1 (G.ends e).2) :
    (G.components (insert e A)).card + 1 = (G.components A).card := by
  classical
  let L := G.component A (G.ends e).1
  let R := G.component A (G.ends e).2
  let old := G.components A
  have hLR : L ≠ R := fun he => h ((component_eq_iff G _ _ _).mp he)
  have hL : L ∈ old := (mem_components_iff G _ _).mpr ⟨_, rfl⟩
  have hR : R ∈ old := (mem_components_iff G _ _).mpr ⟨_, rfl⟩
  have huL : (G.ends e).1 ∈ L := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
  have hvR : (G.ends e).2 ∈ R := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
  have hNL : L ∪ R ≠ L := by
    intro he
    have hm : (G.ends e).2 ∈ L := he ▸ mem_union_right L hvR
    exact h ((mem_component_iff G _ _ _).mp hm)
  have hNR : L ∪ R ≠ R := by
    intro he
    have hm : (G.ends e).1 ∈ R := he ▸ mem_union_left R huL
    exact h (joined_symm G ((mem_component_iff G _ _ _).mp hm))
  have hn : L ∪ R ∉ old := by
    intro hm
    obtain ⟨u, hu⟩ := (mem_components_iff G _ _).mp hm
    have hj : G.joined A u (G.ends e).1 := (mem_component_iff G _ _ _).mp
      (hu ▸ mem_union_left R huL)
    exact hNL (hu.symm.trans ((component_eq_iff G _ _ _).mpr hj))
  have heq : G.components (insert e A) = insert (L ∪ R) ((old.erase L).erase R) := by
    ext C
    rw [mem_components_iff, mem_insert, mem_erase, mem_erase]
    constructor
    · rintro ⟨u, hu⟩
      rw [component_insert] at hu
      change (if G.component A u = L ∨ G.component A u = R then L ∪ R
        else G.component A u) = C at hu
      split at hu
      · exact Or.inl hu.symm
      · rename_i hnot
        exact Or.inr ⟨fun hc => hnot (Or.inr (hu.trans hc)),
          fun hc => hnot (Or.inl (hu.trans hc)), (mem_components_iff G _ _).mpr ⟨u, hu⟩⟩
    · rintro (rfl | ⟨hCR, hCL, hC⟩)
      · refine ⟨(G.ends e).1, ?_⟩
        rw [component_insert]
        exact ite_eq_left (Or.inl rfl)
      · obtain ⟨u, hu⟩ := (mem_components_iff G _ _).mp hC
        refine ⟨u, ?_⟩
        rw [component_insert]
        exact (ite_eq_right (by simpa only [hu, not_or] using And.intro hCL hCR)).trans hu
  rw [heq, card_insert_of_notMem (fun hm => hn (mem_of_mem_erase (mem_of_mem_erase hm)))]
  have hR' := mem_erase.mpr ⟨hLR.symm, hR⟩
  have hcard₁ := card_erase_add_one hL
  have hcard₂ := card_erase_add_one hR'
  change ((old.erase L).erase R).card + 1 + 1 = old.card
  omega

theorem forest_mono {A B : Edges G} (hB : G.forest B) (hAB : A ⊆ B) :
    G.forest A := by
  intro e he
  refine ⟨he, fun h => (hB e (hAB he)).2 (joined_mono G ?_ h)⟩
  intro f hf
  exact mem_erase.mpr ⟨(mem_erase.mp hf).1, hAB (mem_erase.mp hf).2⟩

theorem forest_card (A : Edges G) (hA : G.forest A) :
    A.card + (G.components A).card = G.n := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have hsing (u : V G) : G.component ∅ u = {u} := by
      ext v
      rw [mem_component_iff, mem_singleton]
      constructor
      · intro h
        have hcut : G.cut ∅ {u} = ∅ := by simp [cut]
        simpa using ((joined_iff G _ _ _).mp h {u} hcut).mp (mem_singleton_self u)
      · rintro rfl
        exact joined_refl G _ _
    have hcomp : G.components ∅ = univ.image fun u : V G => ({u} : Shore G) := by
      rw [components, funext hsing]
    simp [hcomp, card_image_of_injective, singleton_injective]
  | @insert e A he ih =>
    have h := (hA e (mem_insert_self e A)).2
    rw [erase_insert he] at h
    have hc := components_insert_card G A e h
    rw [card_insert_of_notMem he]
    have hrec := ih (forest_mono G hA (subset_insert e A))
    omega

theorem tree_card {T : Edges G} (hT : G.tree T) (hn : 0 < G.n) :
    T.card = G.n - 1 := by
  classical
  let r : V G := ⟨0, hn⟩
  have hC : G.components T = {G.component T r} := by
    ext C
    rw [mem_components_iff, mem_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      exact (component_eq_iff G _ _ _).mpr (hT.2 _ _)
    · rintro rfl
      exact ⟨r, rfl⟩
  have hcard := forest_card G T hT.1
  rw [hC, card_singleton] at hcard
  omega

theorem joined_erase_iff_of_singleton_cut {T : Edges G}
    {f : E G} {S : Shore G} (hs : G.cut T S = {f}) {u v : V G} (hj : G.joined T u v) :
    G.joined (T.erase f) u v ↔ (u ∈ S ↔ v ∈ S) := by
  classical
  have hf := (mem_cut_iff G T S f).mp (hs ▸ mem_singleton_self f)
  have he : G.cut (T.erase f) S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have hem := (mem_cut_iff G _ _ _).mp he
    have hcut := cut_mono G (erase_subset f T) S he
    rw [hs, mem_singleton] at hcut
    exact (mem_erase.mp hem.1).1 hcut
  have hcut_iff {a b : V G} (h : G.joined (T.erase f) a b) :=
    (joined_iff G _ _ _).mp h S he
  refine ⟨hcut_iff, fun h => ?_⟩
  rw [← insert_erase hf.1, joined_insert_iff] at hj
  rcases hj with hj | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hj
  · exact (hf.2 ((hcut_iff h₁).symm.trans (h.trans (hcut_iff h₂).symm))).elim
  · exact (hf.2 ((hcut_iff h₂).trans (h.symm.trans (hcut_iff h₁)))).elim

theorem feasible_of_route_cover {T H : Edges G} (ht : G.tree T)
    (ha : ∀ f ∈ T, ∃ e ∈ H, e ∉ T ∧ f ∈ G.route T e) : G.feasible (T ∪ H) := by
  classical
  intro S hS
  obtain ⟨u, hu⟩ := hS.1
  obtain ⟨v, hv⟩ : ∃ v : V G, v ∉ S := by
    by_contra h
    push Not at h
    exact hS.2 (eq_univ_of_forall h)
  have hc := ht.2 u v S ⟨hu, hv⟩
  have hpos := card_pos.mpr hc
  by_cases hlarge : 2 ≤ (G.cut T S).card
  · exact hlarge.trans (card_le_card (cut_mono G subset_union_left S))
  · obtain ⟨f, hf⟩ := card_eq_one.mp (show (G.cut T S).card = 1 by omega)
    have hfc := (mem_cut_iff G _ _ _).mp (hf ▸ mem_singleton_self f)
    obtain ⟨b, hbH, hbT, hb⟩ := ha f hfc.1
    have hroute := (mem_filter.mp hb).2
    have hcross : ¬ ((G.ends b).1 ∈ S ↔ (G.ends b).2 ∈ S) :=
      fun h => hroute.2 ((joined_erase_iff_of_singleton_cut G hf hroute.1).mpr h)
    have hsub : ({f, b} : Edges G) ⊆ G.cut (T ∪ H) S := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact (mem_cut_iff G _ _ _).mpr ⟨mem_union_left _ hfc.1, hfc.2⟩
      · exact (mem_cut_iff G _ _ _).mpr ⟨mem_union_right _ hbH, hcross⟩
    have hne : f ≠ b := fun he => hbT (he ▸ hfc.1)
    simpa [card_pair hne] using card_le_card hsub

end BoundedWeights.Graph
