module

public import Model
import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.PathOrder

/-! Retain links attaining the longest prefix and suffix on each chain. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

private lemma one_extreme {α β : Type} [LinearOrder β] (A : Finset α) (score : α → β) :
    ∃ B ⊆ A, B.card ≤ 1 ∧ ∀ a ∈ A, ∃ b ∈ B, score a ≤ score b := by
  by_cases h : A.Nonempty
  · obtain ⟨b,hb,hmax⟩ := exists_max_image A score h
    exact ⟨{b},singleton_subset_iff.mpr hb,by simp,fun a ha => ⟨b,mem_singleton_self _,hmax a ha⟩⟩
  · exact ⟨∅,empty_subset _,by simp,fun a ha => (h ⟨a,ha⟩).elim⟩

private lemma degree_pos_of_between {P : Edges G} {C : Shore G} (hC : C ∈ G.components P)
    (hP : G.forest P) (o : ComponentOrder G P C) {u v a : V G} (hu : u ∈ C) (hv : v ∈ C)
    (ha : a ∈ C) (hne : u ≠ v) (hl : min (o.rank u) (o.rank v) ≤ o.rank a)
    (hr : o.rank a ≤ max (o.rank u) (o.rank v)) : 0 < G.degree (G.path P u v) a := by
  have hJ {b c : V G} (hb : b ∈ C) (hc : c ∈ C) : G.joined P b c :=
    joined_mono G (fun _ hf => ((mem_componentEdges G).mp hf).1) (joined_componentEdges_of_mem G hC hb hc)
  by_cases he : a = u
  · subst a
    exact card_pos.mpr ((path_connected G hP (hJ hu hv)).1 {u}
      ⟨mem_singleton_self _,fun h => hne (mem_singleton.mp h).symm⟩)
  have hsub : G.path P u a ⊆ G.path P u v := by
    intro e he
    obtain ⟨h₀,h₁,h₂⟩ := (ComponentOrder.mem_path_unordered G o hu ha e).mp he
    have hl' : min (o.rank u) (o.rank v) ≤ min (o.rank u) (o.rank a) :=
      le_min (min_le_left _ _) hl
    have hr' : max (o.rank u) (o.rank a) ≤ max (o.rank u) (o.rank v) :=
      max_le (le_max_left _ _) hr
    exact (ComponentOrder.mem_path_unordered G o hu hv e).mpr ⟨h₀,hl'.trans_lt h₁,h₂.trans hr'⟩
  have hj := joined_symm G (joined_mono G hsub (path_connected G hP (hJ hu ha)).1)
  exact card_pos.mpr (hj {a} ⟨mem_singleton_self _,fun h => he (mem_singleton.mp h).symm⟩)

lemma two_chain_links {P : Edges G} (hp : G.paths P) (C : Finset (Edges G)) {D : Edges G} {u v : V G} (hD : D = G.path P u v)
    (huv : u ≠ v) :
    ∃ B ⊆ G.sameNonlocal P C, B.card ≤ 2 ∧
      ∀ e ∈ G.sameNonlocal P C, ∀ f ∈ G.route P e, f ∈ D → D ∈ C → ∃ b ∈ B, f ∈ G.route P b := by
  classical
  by_cases hDn : D.Nonempty
  · let Q := G.component P u
    have hQ : Q ∈ G.components P := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
    have hu : u ∈ Q := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
    have hmem : hDn.choose ∈ G.path P u v := hD ▸ hDn.choose_spec
    have hj := (mem_filter.mp hmem).2.1
    have hv : v ∈ Q := (mem_component_iff G _ _ _).mpr hj
    have hDQ : D ⊆ G.componentEdges P Q := by
      intro e he
      have he' := hD ▸ he
      exact (mem_componentEdges G).mpr ⟨path_subset G P u v he',
        (mem_component_iff G _ _ _).mpr
          (joined_mono G (path_subset G P u v) ((path_connected G hp.1 hj).2 _ he').1)⟩
    obtain ⟨o⟩ := exists_component_order G hp hQ (hDn.mono hDQ)
    let low (e : E G) := min (o.rank (G.ends e).1) (o.rank (G.ends e).2)
    let high (e : E G) := max (o.rank (G.ends e).1) (o.rank (G.ends e).2)
    let l := min (o.rank u) (o.rank v)
    let r := max (o.rank u) (o.rank v)
    let candidates := (G.sameNonlocal P C).filter fun e => (G.ends e).1 ∈ Q ∧ (G.ends e).2 ∈ Q
    let L := candidates.filter (fun e => low e < l)
    let R := candidates.filter (fun e => r < high e)
    obtain ⟨B₁,hB₁,hB₁card,hB₁max⟩ := one_extreme L high
    obtain ⟨B₂,hB₂,hB₂card,hB₂min⟩ := one_extreme R (fun e => (OrderDual.toDual (low e) : ℕᵒᵈ))
    have hl : L ⊆ candidates := filter_subset _ _
    have hr : R ⊆ candidates := filter_subset _ _
    have heN : candidates ⊆ G.sameNonlocal P C := filter_subset _ _
    refine ⟨B₁ ∪ B₂,union_subset (hB₁.trans (hl.trans heN)) (hB₂.trans (hr.trans heN)),
      (card_union_le _ _).trans (by omega),?_⟩
    intro e he f hef hf hDC
    have hfQ := hDQ hf
    have hspan : f ∈ G.path P u v := hD ▸ hf
    have hInt := (ComponentOrder.mem_path_unordered G o hu hv f).mp hspan
    have hDint : l < high f ∧ high f ≤ r := ⟨hInt.2.1,hInt.2.2⟩
    have hends (e : E G) (hef : f ∈ G.route P e) : (G.ends e).1 ∈ Q ∧ (G.ends e).2 ∈ Q := by
      have hj := (mem_filter.mp hef).2.1
      have hparent := ((path_connected G hp.1 hj).2 f hef).1
      have hroot : G.joined P u (G.ends f).1 :=
        (mem_component_iff G _ _ _).mp ((mem_componentEdges G).mp hfQ).2
      have he₁ := joined_trans G hroot (joined_symm G (joined_mono G (path_subset G P _ _) hparent))
      exact ⟨(mem_component_iff G _ _ _).mpr he₁,(mem_component_iff G _ _ _).mpr (joined_trans G he₁ hj)⟩
    have ⟨he₁,he₂⟩ := hends e hef
    have heE : e ∈ candidates := mem_filter.mpr ⟨he,he₁,he₂⟩
    have hLim := (ComponentOrder.mem_path_unordered G o he₁ he₂ f).mp hef
    have heInt : low e < high f ∧ high f ≤ high e := ⟨hLim.2.1,hLim.2.2⟩
    by_cases hleft : low e < l
    · obtain ⟨b,hb,hmax⟩ := hB₁max e (mem_filter.mpr ⟨heE,hleft⟩)
      obtain ⟨hbE,hbl⟩ := mem_filter.mp (hB₁ hb)
      obtain ⟨_,hb₁,hb₂⟩ := mem_filter.mp hbE
      exact ⟨b,mem_union_left _ hb,(ComponentOrder.mem_path_unordered G o hb₁ hb₂ f).mpr
        ⟨hfQ,hbl.trans hDint.1,heInt.2.trans hmax⟩⟩
    have hright : r < high e := by
      by_contra h
      have H (a : V G) (ha : a ∈ Q) (hl : low e ≤ o.rank a) (hr : o.rank a ≤ high e) :
          0 < G.degree D a := by
        rw [hD]
        exact degree_pos_of_between G hQ hp.1 o hu hv ha huv (le_trans (le_of_not_gt hleft) hl)
          (le_trans hr (le_of_not_gt h))
      have hlocal : G.localLink C e := ⟨D,hDC,
        H _ he₁ (min_le_left _ _) (le_max_left _ _),H _ he₂ (min_le_right _ _) (le_max_right _ _)⟩
      exact (mem_filter.mp he).2 hlocal
    obtain ⟨b,hb,hmin⟩ := hB₂min e (mem_filter.mpr ⟨heE,hright⟩)
    obtain ⟨hbE,hbr⟩ := mem_filter.mp (hB₂ hb)
    obtain ⟨_,hb₁,hb₂⟩ := mem_filter.mp hbE
    have hlow : low b ≤ low e := hmin
    exact ⟨b,mem_union_right _ hb,(ComponentOrder.mem_path_unordered G o hb₁ hb₂ f).mpr
      ⟨hfQ,hlow.trans_lt heInt.1,hDint.2.trans hbr.le⟩⟩
  · exact ⟨∅,empty_subset _,by simp,fun _ _ _ _ h _ => (hDn ⟨_,h⟩).elim⟩

theorem exists_chain_links {P : Edges G} (hp : G.paths P) {C : Finset (Edges G)} {t : ℕ} (hC : G.chainCover P C t) :
    ∃ B, G.chainLinks P C B := by
  classical
  have hlocal (D : Edges G) (hD : D ∈ C) :
      ∃ B ⊆ G.sameNonlocal P C, B.card ≤ 2 ∧
        ∀ e ∈ G.sameNonlocal P C, ∀ f ∈ G.route P e, f ∈ D → D ∈ C → ∃ b ∈ B, f ∈ G.route P b := by
    obtain ⟨u,v,hne,_,_,he,_⟩ := hC.2.1 D hD
    exact two_chain_links G hp C he hne
  let F (D : Edges G) := if h : D ∈ C then (hlocal D h).choose else ∅
  have hF (D : Edges G) (hD : D ∈ C) :
      F D ⊆ G.sameNonlocal P C ∧ (F D).card ≤ 2 ∧
        ∀ e ∈ G.sameNonlocal P C, ∀ f ∈ G.route P e, f ∈ D → D ∈ C → ∃ b ∈ F D, f ∈ G.route P b := by
    simpa only [F,dite_eq_left hD] using (hlocal D hD).choose_spec
  let B := C.biUnion F
  have hBound : B.card ≤ 2*C.card := by
    have h := card_biUnion_le_card_mul C F 2 (fun D hD => (hF D hD).2.1)
    simpa only [Nat.mul_comm] using h
  refine ⟨B,?_,hBound,?_⟩
  · intro e he
    obtain ⟨D,hD,heD⟩ := mem_biUnion.mp he
    exact (hF D hD).1 heD
  · intro e he f hf
    have hfP := path_subset G P _ _ hf
    obtain ⟨D,hD,hfD⟩ := mem_biUnion.mp (hC.1.symm ▸ hfP)
    obtain ⟨b,hb,hf⟩ := (hF D hD).2.2 e he f hf hfD hD
    exact ⟨b,mem_biUnion.mpr ⟨D,hD,hb⟩,hf⟩

end BoundedWeights
