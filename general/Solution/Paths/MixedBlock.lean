module

public import Solution.Paths.BlockDefinitions
import Solution.Paths.BlockExtremes
import Solution.Paths.SparseBlockCore
import Mathlib.Tactic

/-! A block needs attachment extremes only on its open paths. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

private theorem blockBank_of_attachments {A : Edges G} {B : Groups G} {C D : Shore G}
    {e : E G} (he : e ∈ A) (hC : C ∈ B) (hD : D ∈ B) (b : Bool)
    (h₁ : (G.arcEnds (e,b)).1 ∈ C) (h₂ : (G.arcEnds (e,b)).2 ∈ D) : e ∈ G.internal A (B.biUnion id) := by
  refine mem_filter.mpr ⟨he,?_⟩
  have hu : (G.arcEnds (e,b)).1 ∈ B.biUnion id := mem_biUnion.mpr ⟨C,hC,h₁⟩
  have hv : (G.arcEnds (e,b)).2 ∈ B.biUnion id := mem_biUnion.mpr ⟨D,hD,h₂⟩
  cases b
  · exact ⟨hu,hv⟩
  · exact ⟨hv,hu⟩

private theorem exists_positions_of_core {Y : Edges G} {B : Groups G} (hB : G.qBlockCore Y B)
    {C : Shore G} (hC : C ∈ B) : (G.positions Y C (B.erase C)).Nonempty := by
  have hne : ({C} : Groups G) ≠ B := by
    intro h
    have hb := hB.1
    rw [← h, card_singleton] at hb
    omega
  obtain ⟨D,hD,E,hE,_,e,he,b,hl,hr⟩ := hB.2.1 {C} (singleton_subset_iff.mpr hC) (singleton_nonempty _) hne
  have heq : D = C := mem_singleton.mp hD
  subst D
  have hE' : E ∈ B.erase C := by simpa only [sdiff_singleton_eq_erase] using hE
  exact ⟨_,(G.mem_positions).mpr ⟨hl,e,he,b,rfl,mem_biUnion.mpr ⟨E,hE',hr⟩⟩⟩

private theorem singleton_extremes {P X Y : Edges G} {B : Groups G} (hB : G.qBlockCore Y B)
    {C : Shore G} (hC : C ∈ B) (hcard : C.card = 1) : G.extremes P X Y C (B.erase C) := by
  obtain ⟨u,hu⟩ := G.exists_positions_of_core hB hC
  obtain ⟨w,hw⟩ := card_eq_one.mp hcard
  refine ⟨u,hu,u,hu,fun a ha => Or.inl ?_⟩
  exact (mem_singleton.mp (hw ▸ (G.mem_positions.mp ha).1)).trans
    (mem_singleton.mp (hw ▸ (G.mem_positions.mp hu).1)).symm

theorem exists_mixed_block {P X : Edges G} (hp : G.paths P) {I B : Groups G}
    (hI : ∀ C ∈ I, C.card = 1) (hB : G.block P X B) :
    ∃ Y ⊆ X, Y.card ≤ 2*(B.card-1) + 2*((B \ I).card-1) ∧ G.qBlockCore Y B ∧
      (∀ C ∈ B, G.extremes P X Y C (B.erase C)) ∧
      (B.card = 2 → 2 ≤ (G.internal X (B.biUnion id)).card → 2 ≤ (G.internal Y (B.biUnion id)).card) := by
  classical
  choose L hL using fun C : B => G.exists_extreme_links hp hB C.property
  let openNodes : Finset B := univ.filter (fun C : B => C.val ∉ I)
  let U := openNodes.biUnion L
  let r := (B \ I).card
  have hnodes : openNodes.card = r := by
    have hmap : openNodes.image Subtype.val = B \ I := by
      ext C
      constructor
      · intro h
        obtain ⟨D,hD,rfl⟩ := mem_image.mp h
        exact mem_sdiff.mpr ⟨D.property,(mem_filter.mp hD).2⟩
      · intro h
        exact mem_image.mpr ⟨⟨C,(mem_sdiff.mp h).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩,rfl⟩
    change openNodes.card = (B \ I).card
    rw [← hmap,card_image_of_injective _ Subtype.val_injective]
  have hUsize : U.card ≤ 2*r := calc
    _ ≤ ∑ C ∈ openNodes, (L C).card := card_biUnion_le
    _ ≤ ∑ _C ∈ openNodes, 2 := sum_le_sum fun C _ => (hL C).2.2.1
    _ = _ := by simp [hnodes,mul_comm]
  have hUspec (e : E G) (he : e ∈ U) : ∃ C : B, e ∈ L C := by
    obtain ⟨C,_,heC⟩ := mem_biUnion.mp he
    exact ⟨C,heC⟩
  have hrmin := hB.2.1.1
  have hsel : ∃ C : B, ∃ e ∈ L C, U.Nonempty → e ∈ U := by
    by_cases h : U.Nonempty
    · obtain ⟨e,he⟩ := h
      obtain ⟨C,hC⟩ := hUspec e he
      exact ⟨C,e,hC,fun _ => he⟩
    · obtain ⟨C,hC⟩ := card_pos.mp (by omega : 0 < B.card)
      obtain ⟨e,he⟩ := (hL ⟨C,hC⟩).2.1
      exact ⟨⟨C,hC⟩,e,he,fun hh => (h hh).elim⟩
  obtain ⟨a,e,heL,heU⟩ := hsel
  obtain ⟨b,hb,d,hl,hr⟩ := (hL a).2.2.2.2 e heL
  have hab : a.val ≠ b := (mem_erase.mp hb).1.symm
  have hb' : b ∈ B := mem_of_mem_erase hb
  let W := insert e U
  have heW : e ∈ W := mem_insert_self _ _
  have hWX : W ⊆ X := by
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact (hL a).1 heL
    · obtain ⟨C,hC⟩ := hUspec f hf
      exact (hL C).1 hC
  have hWsize : W.card ≤ max 1 (2*r) := by
    rcases U.eq_empty_or_nonempty with h | h
    · simp [W,h]
    · rw [show W = U from insert_eq_of_mem (heU h)]
      exact hUsize.trans (le_max_right _ _)
  have hWbank : W ⊆ G.internal W (B.biUnion id) := by
    intro f hf
    rcases mem_insert.mp hf with rfl | hf'
    · exact G.blockBank_of_attachments heW a.property hb' d hl hr
    · obtain ⟨C,hC⟩ := hUspec f hf'
      obtain ⟨D,hD,s,hf₁,hf₂⟩ := (hL C).2.2.2.2 f hC
      exact G.blockBank_of_attachments hf C.property (mem_of_mem_erase hD) s hf₁ hf₂
  have hExt {Y : Edges G} (hY : W ⊆ Y) (hcore : G.qBlockCore Y B) (C : Shore G) (hC : C ∈ B) :
      G.extremes P X Y C (B.erase C) := by
    by_cases h : C ∈ I
    · exact G.singleton_extremes hcore hC (hI C h)
    · let c : B := ⟨C,hC⟩
      have hc : c ∈ openNodes := mem_filter.mpr ⟨mem_univ _,h⟩
      exact G.extremes_mono ((subset_biUnion_of_mem L hc).trans ((subset_insert _ _).trans hY)) (hL c).2.2.2.1
  by_cases htwo : B.card = 2
  · have heq : ({a.val,b} : Groups G) = B := eq_of_subset_of_card_le
      (insert_subset a.property (singleton_subset_iff.mpr hb')) (by simp [htwo,card_pair hab])
    have hcore : G.qBlockCore W B := heq ▸ G.qBlockCore_pair ⟨hab,e,heW,d,hl,hr⟩
    have hbudget : max 1 (2*r) ≤ 2*(B.card-1)+2*(r-1) := by omega
    by_cases hsmall : 2 ≤ (G.internal X (B.biUnion id)).card ∧ W.card < 2
    · have hOne : W.card = 1 := by
        have := card_pos.mpr (show W.Nonempty from ⟨e,heW⟩)
        omega
      obtain ⟨f,hf,hnot⟩ := not_subset.mp (show ¬ G.internal X (B.biUnion id) ⊆ W from
        fun h => by have := card_le_card h; omega)
      let Y := insert f W
      have hWY : W ⊆ Y := subset_insert _ _
      have hsize : Y.card = 2 := by rw [show Y = insert f W from rfl,card_insert_of_notMem hnot,hOne]
      have hcore' : G.qBlockCore Y B := ⟨hcore.1,G.qConnected_mono hWY hcore.2.1,
        fun C hC => G.qConnected_mono hWY (hcore.2.2 C hC)⟩
      have hsub : Y ⊆ G.internal Y (B.biUnion id) := by
        intro g hg
        rcases mem_insert.mp hg with rfl | hg
        · exact mem_filter.mpr ⟨mem_insert_self _ _,(mem_filter.mp hf).2⟩
        · exact filter_subset_filter _ hWY (hWbank hg)
      exact ⟨Y,insert_subset (mem_filter.mp hf).1 hWX,by omega,hcore',hExt hWY hcore',
        fun _ _ => hsize.symm ▸ card_le_card hsub⟩
    · exact ⟨W,hWX,hWsize.trans hbudget,hcore,hExt Subset.rfl hcore,
        fun _ h => (show 2 ≤ W.card by omega).trans (card_le_card hWbank)⟩
  · obtain ⟨R,hRX,heR,hcore,hRsize⟩ := G.exists_sparse_block_core hB.2.1 (hWX heW)
      a.property hb' hab ⟨d,hl,hr⟩
    have heq : W ∪ R = W ∪ R.erase e := by
      ext f
      by_cases h : f = e <;> simp [h,heW]
    have hsize : (W ∪ R).card ≤ W.card + (R.erase e).card := by rw [heq]; exact card_union_le _ _
    have hR' := card_erase_add_one heR
    have hcore' : G.qBlockCore (W ∪ R) B := ⟨hcore.1,G.qConnected_mono subset_union_right hcore.2.1,
      fun C hC => G.qConnected_mono subset_union_right (hcore.2.2 C hC)⟩
    exact ⟨W ∪ R,union_subset hWX hRX,by omega,hcore',hExt subset_union_left hcore',fun h => (htwo h).elim⟩

end WeightedECSS.Graph
