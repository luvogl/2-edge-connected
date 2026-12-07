module

public import Model
import Mathlib.Data.Finset.Card

/-! Two valid truncations of a bank retain the same multiset of prices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

variable {A : Type} [DecidableEq A]

@[expose] def isBankSelection (bank kept : Finset A) (c : A → ℚ) : Prop :=
  kept ⊆ bank ∧ kept.card ≤ 2 ∧
    ∀ e ∈ bank \ kept, kept.card = 2 ∧ ∀ f ∈ kept, c f ≤ c e

lemma bank_selection_card {bank S T : Finset A} {c : A → ℚ}
    (hS : isBankSelection bank S c) (hT : isBankSelection bank T c) : S.card = T.card := by
  have half {R U : Finset A} (hR : isBankSelection bank R c) (hU : isBankSelection bank U c) : R.card ≤ U.card := by
    by_cases h : R ⊆ U
    · exact card_le_card h
    · obtain ⟨e,heR,heU⟩ := not_subset.mp h
      exact hR.2.1.trans_eq (hU.2.2 e (mem_sdiff.mpr ⟨hR.1 heR,heU⟩)).1.symm
  exact le_antisymm (half hS hT) (half hT hS)

theorem bank_selection_price_card {bank S T : Finset A} {c : A → ℚ}
    (hS : isBankSelection bank S c) (hT : isBankSelection bank T c) (v : ℚ) :
    (S.filter fun e => c e = v).card = (T.filter fun e => c e = v).card := by
  let X := S \ T
  let Y := T \ S
  let U := S ∩ T
  have hS' : X ∪ U = S := sdiff_union_inter S T
  have hT' : Y ∪ U = T := by rw [show U = T ∩ S from inter_comm _ _,sdiff_union_inter]
  have hXU : Disjoint X U := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_inter.mp h₂).2
  have hYU : Disjoint Y U := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_inter.mp h₂).1
  have hXcard := card_union_of_disjoint hXU
  have hYcard := card_union_of_disjoint hYU
  rw [hS'] at hXcard
  rw [hT'] at hYcard
  have hCard := bank_selection_card hS hT
  have hXY : X.card = Y.card := by omega
  have hTie (e : A) (he : e ∈ X) (f : A) (hf : f ∈ Y) : c e = c f := by
    obtain ⟨hes,het⟩ := mem_sdiff.mp he
    obtain ⟨hft,hfs⟩ := mem_sdiff.mp hf
    exact le_antisymm
      ((hS.2.2 f (mem_sdiff.mpr ⟨hT.1 hft,hfs⟩)).2 e hes)
      ((hT.2.2 e (mem_sdiff.mpr ⟨hS.1 hes,het⟩)).2 f hft)
  have hFilter : (X.filter fun e => c e = v).card = (Y.filter fun e => c e = v).card := by
    rcases X.eq_empty_or_nonempty with h | ⟨e,he⟩
    · have h' : Y = ∅ := card_eq_zero.mp (hXY.symm.trans (card_eq_zero.mpr h))
      simp only [h,h',filter_empty]
    · have hy : Y.Nonempty := card_pos.mp (hXY ▸ card_pos.mpr ⟨e,he⟩)
      obtain ⟨f,hf⟩ := hy
      have hx (j : A) (hj : j ∈ X) : c j = c e := (hTie j hj f hf).trans (hTie e he f hf).symm
      have hy' (j : A) (hj : j ∈ Y) : c j = c e := (hTie e he j hj).symm
      have heq (Z : Finset A) (hZ : ∀ j ∈ Z, c j = c e) :
          Z.filter (fun j => c j = v) = if c e = v then Z else ∅ := by
        ext j
        by_cases hv : c e = v
        · rw [ite_eq_left hv,mem_filter]
          exact ⟨And.left,fun hj => ⟨hj,(hZ j hj).trans hv⟩⟩
        · rw [ite_eq_right hv,mem_filter]
          exact iff_of_false (fun h => hv ((hZ j h.1).symm.trans h.2)) (notMem_empty _)
      rw [heq X hx,heq Y hy']
      split <;> simp [hXY]
  let pred (e : A) := c e = v
  change (S.filter pred).card = (T.filter pred).card
  rw [← hS',← hT',filter_union,filter_union,card_union_of_disjoint (hXU.mono (filter_subset _ _) (filter_subset _ _)),
    card_union_of_disjoint (hYU.mono (filter_subset _ _) (filter_subset _ _)),hFilter]

end BoundedWeights
