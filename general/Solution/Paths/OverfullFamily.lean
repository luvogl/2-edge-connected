module

public import Solution.Graph.ComponentRefinement
import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! A smallest family of paths with more than twice its tree rank in
retained labels has at least three labels across any nontrivial partition. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

private theorem family_split_count {P Y : Edges G} {S A : Finset (Shore G)}
    (hS : S ⊆ G.components P) (hA : A ⊆ S) :
    (G.internal Y (S.biUnion id)).card =
      (G.internal Y (A.biUnion id)).card + (G.internal Y ((S \ A).biUnion id)).card +
        (G.cut (G.internal Y (S.biUnion id)) (A.biUnion id)).card := by
  let U := A.biUnion id
  let V := (S \ A).biUnion id
  let W := S.biUnion id
  let L := G.internal Y U
  let R := G.internal Y V
  let C := G.cut (G.internal Y W) U
  have hUV : U ∪ V = W := by
    ext v
    simp only [U,V,W,mem_union,mem_biUnion,id_eq,mem_sdiff]
    constructor
    · rintro (⟨B,hB,hv⟩ | ⟨B,hB,hv⟩)
      · exact ⟨B,hA hB,hv⟩
      · exact ⟨B,hB.1,hv⟩
    · rintro ⟨B,hB,hv⟩
      by_cases h : B ∈ A
      · exact Or.inl ⟨B,h,hv⟩
      · exact Or.inr ⟨B,⟨hB,h⟩,hv⟩
  have hdis : Disjoint U V := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨B,hB,hv⟩ := mem_biUnion.mp hv
    obtain ⟨D,hD,hw⟩ := mem_biUnion.mp hw
    obtain ⟨hD,hnot⟩ := mem_sdiff.mp hD
    exact disjoint_left.mp (G.components_disjoint P B (hS (hA hB)) D (hS hD)
      (fun h => hnot (h ▸ hB))) hv hw
  have hLR : Disjoint L R := disjoint_left.mpr fun _ hl hr =>
    disjoint_left.mp hdis (mem_filter.mp hl).2.1 (mem_filter.mp hr).2.1
  have hLC : Disjoint (L ∪ R) C := by
    apply disjoint_left.mpr
    intro e he hf
    have hs := ((G.mem_cut_iff _ _ _).mp hf).2
    rcases mem_union.mp he with he | he
    · exact hs (iff_of_true (mem_filter.mp he).2.1 (mem_filter.mp he).2.2)
    · exact hs (iff_of_false (fun h => disjoint_left.mp hdis h (mem_filter.mp he).2.1)
        (fun h => disjoint_left.mp hdis h (mem_filter.mp he).2.2))
  have heq : G.internal Y W = L ∪ R ∪ C := by
    ext e
    have hd₁ : (G.ends e).1 ∈ U → (G.ends e).1 ∉ V := fun hv => disjoint_left.mp hdis hv
    have hd₂ : (G.ends e).2 ∈ U → (G.ends e).2 ∉ V := fun hv => disjoint_left.mp hdis hv
    simp only [L,R,C,internal,mem_filter,mem_union,G.mem_cut_iff,← hUV]
    tauto
  change (G.internal Y W).card = L.card + R.card + C.card
  rw [heq,card_union_of_disjoint hLC,card_union_of_disjoint hLR]

theorem exists_min_overfull {P Y : Edges G} (hY : G.betweenChildren P Y)
    (hlarge : 2*((G.components P).card-1) < Y.card) :
    ∃ S ⊆ G.components P, 2 ≤ S.card ∧
      2*(S.card-1) < (G.internal Y (S.biUnion id)).card ∧
      ∀ A ⊆ S, A.Nonempty → A ≠ S →
        3 ≤ (G.cut (G.internal Y (S.biUnion id)) (A.biUnion id)).card := by
  let B := G.components P
  let Over := B.powerset.filter fun S => 2*(S.card-1) < (G.internal Y (S.biUnion id)).card
  have h0 : Over.Nonempty := by
    refine ⟨B,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,?_⟩⟩
    rw [show B.biUnion id = univ from G.components_biUnion P]
    rw [show G.internal Y univ = Y by ext e; simp [internal]]
    exact hlarge
  obtain ⟨S,hS,hmin⟩ := exists_min_image Over Finset.card h0
  obtain ⟨hSB,hbig⟩ := mem_filter.mp hS
  have hs : S ⊆ B := mem_powerset.mp hSB
  have hcard : 2 ≤ S.card := by
    by_contra! h
    have hex : (G.internal Y (S.biUnion id)).Nonempty := card_pos.mp (by omega)
    obtain ⟨e,he⟩ := hex
    obtain ⟨he,hL,hR⟩ := mem_filter.mp he
    obtain ⟨U,hU,hL⟩ := mem_biUnion.mp hL
    obtain ⟨V,hV,hR⟩ := mem_biUnion.mp hR
    have hUV : U = V := by
      by_contra hn
      have hb : ({U,V} : Finset (Shore G)) ⊆ S := insert_subset hU (singleton_subset_iff.mpr hV)
      have hc := card_le_card hb
      rw [card_pair hn] at hc
      omega
    have hj := G.joined_componentEdges_of_mem (hs hU) hL (hUV.symm ▸ hR)
    exact hY e he (G.joined_mono (fun _ h => (G.mem_componentEdges.mp h).1) hj)
  have hsmall (A : Finset (Shore G)) (hA : A ⊆ S) (hne : A ≠ S) :
      (G.internal Y (A.biUnion id)).card ≤ 2*(A.card-1) := by
    by_contra! h
    have hm := hmin A (mem_filter.mpr ⟨mem_powerset.mpr (hA.trans hs),h⟩)
    exact not_lt_of_ge hm (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA,hne⟩))
  refine ⟨S,hs,hcard,hbig,fun A hA hn hne => ?_⟩
  let C := S \ A
  have hC : C ⊆ S := sdiff_subset
  have hneq : C ≠ S := by
    obtain ⟨a,ha⟩ := hn
    exact fun h => (mem_sdiff.mp (h.symm ▸ hA ha)).2 ha
  have hCn : C.Nonempty := sdiff_nonempty.mpr (fun h => hne (Subset.antisymm hA h))
  have hsum : A.card+C.card = S.card := by rw [add_comm]; exact card_sdiff_add_card_eq_card hA
  have he := G.family_split_count hs hA (Y := Y)
  have h₁ := hsmall A hA hne
  have h₂ := hsmall C hC hneq
  have hApos := card_pos.mpr hn
  have hCpos := card_pos.mpr hCn
  change _ ≤ 2*(C.card-1) at h₂
  change _ = _ + (G.internal Y (C.biUnion id)).card + _ at he
  omega

end WeightedECSS.Graph
