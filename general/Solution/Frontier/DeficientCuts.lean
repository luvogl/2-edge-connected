module

public import Solution.Frontier.SplitMass
import Mathlib.Tactic

/-! Capacity bounds and uniqueness of a deficient cut in a cluster. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

structure DeficientSplit (G : Graph) (u : Point G) (C F : Shore G) where
  left : Shore G
  right : Shore G
  left_nonempty : left.Nonempty
  right_nonempty : right.Nonempty
  disjoint : Disjoint left right
  covers : left ∪ right = C \ F
  thin : crossingMass G u left right < 1/100

namespace DeficientSplit

variable {G : Graph} {u : Point G} {C F : Shore G}
variable (a : DeficientSplit G u C F)

lemma left_subset : a.left ⊆ C \ F := a.covers ▸ subset_union_left
lemma right_subset : a.right ⊆ C \ F := a.covers ▸ subset_union_right
lemma left_disjoint_deleted : Disjoint a.left F := disjoint_left.mpr fun _ h hF => (mem_sdiff.mp (a.left_subset h)).2 hF
lemma right_disjoint_deleted : Disjoint a.right F := disjoint_left.mpr fun _ h hF => (mem_sdiff.mp (a.right_subset h)).2 hF
lemma left_proper : G.proper a.left := by
  refine ⟨a.left_nonempty,fun he => ?_⟩
  obtain ⟨x,hx⟩ := a.right_nonempty
  exact disjoint_left.mp a.disjoint (he.symm ▸ mem_univ x) hx
lemma right_proper : G.proper a.right := by
  refine ⟨a.right_nonempty,fun he => ?_⟩
  obtain ⟨x,hx⟩ := a.left_nonempty
  exact disjoint_left.mp a.disjoint hx (he.symm ▸ mem_univ x)

@[expose] def swap : DeficientSplit G u C F :=
  ⟨a.right,a.left,a.right_nonempty,a.left_nonempty,a.disjoint.symm,
    (union_comm _ _).trans a.covers,(crossingMass_comm G u a.right a.left).trans_lt a.thin⟩

private lemma mass_le_border {X Y : Shore G} (h : ∀ e, 0 ≤ u e) (hd : Disjoint X Y) :
    crossingMass G u X Y ≤ borderMass G u Y := by
  rw [crossingMass_comm G u X Y,borderMass_as_crossing]
  exact crossingMass_mono h Subset.rfl (fun _ hx => mem_sdiff.mpr ⟨mem_univ _,fun hy => disjoint_left.mp hd hx hy⟩)

private lemma checkCell {A B C D : Shore G} (hAB : A ∪ B = C ∪ D) {x : V G} (hx : x ∈ A) :
    x ∈ C ∨ x ∈ D := mem_union.mp (hAB ▸ mem_union_left _ hx)

private lemma row_decomposition {A B C D : Shore G} (hAB : A ∪ B = C ∪ D) (hCD : Disjoint C D) :
    A = (A ∩ C) ∪ (A ∩ D) ∧ Disjoint (A ∩ C) (A ∩ D) := by
  refine ⟨?_,hCD.mono inter_subset_right inter_subset_right⟩
  ext x
  simp only [mem_union,mem_inter]
  have hf (hx : x ∈ A) := checkCell hAB hx
  tauto

private lemma third_nonempty {A B C D : Shore G} (hAB : A ∪ B = C ∪ D)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (hd : D.Nonempty)
    (h₁ : Disjoint A B) (h₂ : Disjoint C D) (hn₁ : A ≠ C) (hn₂ : A ≠ D) :
    (if (A ∩ C).Nonempty then 1 else 0) + (if (A ∩ D).Nonempty then 1 else 0) +
      (if (B ∩ C).Nonempty then 1 else 0) + (if (B ∩ D).Nonempty then 1 else 0) ≥ (3 : ℕ) := by
  have hrowA : (A ∩ C).Nonempty ∨ (A ∩ D).Nonempty := by
    obtain ⟨v,hv⟩ := ha
    exact (checkCell hAB hv).elim (fun h => Or.inl ⟨v,mem_inter.mpr ⟨hv,h⟩⟩)
      (fun h => Or.inr ⟨v,mem_inter.mpr ⟨hv,h⟩⟩)
  have hrowB : (B ∩ C).Nonempty ∨ (B ∩ D).Nonempty := by
    obtain ⟨v,hv⟩ := hb
    exact (checkCell ((union_comm B A).trans hAB) hv).elim (fun h => Or.inl ⟨v,mem_inter.mpr ⟨hv,h⟩⟩)
      (fun h => Or.inr ⟨v,mem_inter.mpr ⟨hv,h⟩⟩)
  have hcolC : (A ∩ C).Nonempty ∨ (B ∩ C).Nonempty := by
    obtain ⟨v,hv⟩ := hc
    exact (checkCell hAB.symm hv).elim (fun h => Or.inl ⟨v,mem_inter.mpr ⟨h,hv⟩⟩)
      (fun h => Or.inr ⟨v,mem_inter.mpr ⟨h,hv⟩⟩)
  have hcolD : (A ∩ D).Nonempty ∨ (B ∩ D).Nonempty := by
    obtain ⟨v,hv⟩ := hd
    exact (checkCell ((union_comm D C).trans hAB.symm) hv).elim (fun h => Or.inl ⟨v,mem_inter.mpr ⟨h,hv⟩⟩)
      (fun h => Or.inr ⟨v,mem_inter.mpr ⟨h,hv⟩⟩)
  have hDiag : (A ∩ D).Nonempty ∨ (B ∩ C).Nonempty := by
    by_contra h'
    have h := not_or.mp h'
    apply hn₁
    apply Subset.antisymm
    · intro v hv
      exact (checkCell hAB hv).resolve_right (fun he => h.1 ⟨v,mem_inter.mpr ⟨hv,he⟩⟩)
    · intro v hv
      exact (checkCell hAB.symm hv).resolve_right (fun he => h.2 ⟨v,mem_inter.mpr ⟨he,hv⟩⟩)
  have hOff : (A ∩ C).Nonempty ∨ (B ∩ D).Nonempty := by
    by_contra h'
    have h := not_or.mp h'
    apply hn₂
    apply Subset.antisymm
    · intro v hv
      exact (checkCell hAB hv).resolve_left (fun he => h.1 ⟨v,mem_inter.mpr ⟨hv,he⟩⟩)
    · intro v hv
      exact (checkCell ((union_comm D C).trans hAB.symm) hv).resolve_right (fun he => h.2 ⟨v,mem_inter.mpr ⟨he,hv⟩⟩)
  by_cases hAC : (A ∩ C).Nonempty <;> by_cases hAD : (A ∩ D).Nonempty <;>
    by_cases hBC : (B ∩ C).Nonempty <;> by_cases hBD : (B ∩ D).Nonempty <;>
    simp_all

private lemma part_complement_eq {S T R : Shore G} (h : S ∪ T = R) (hd : Disjoint S T) : T = R \ S := by
  ext v
  rw [← h,mem_sdiff,mem_union]
  have hn : ¬ (v ∈ S ∧ v ∈ T) := fun hv => disjoint_left.mp hd hv.1 hv.2
  tauto

theorem unique_left {b : DeficientSplit G u C F} (hFC : F ⊆ C) (hu : ∀ e, 0 ≤ u e)
    (hCuts : ∀ S, G.proper S → 196/100 ≤ borderMass G u S)
    (hC : borderMass G u C ≤ 201/100) (hF : borderMass G u F ≤ 201/100) :
    a.left = b.left ∨ a.left = b.right := by
  by_contra! hn
  let S := a.left
  let T := a.right
  let B := b.left
  let D := b.right
  have hCover : S ∪ T = B ∪ D := a.covers.trans b.covers.symm
  have hCount := third_nonempty hCover a.left_nonempty a.right_nonempty b.left_nonempty b.right_nonempty
    a.disjoint b.disjoint hn.1 hn.2
  have hCell (X : Shore G) (hX : X ⊆ a.left ∨ X ⊆ a.right) :
      (if X.Nonempty then (196/100:ℝ) else 0) ≤ borderMass G u X := by
    by_cases hne : X.Nonempty
    · rw [ite_eq_left hne]
      refine hCuts X ⟨hne,?_⟩
      intro he
      rcases hX with ha | hb
      · exact a.left_proper.2 (univ_subset_iff.mp (he ▸ ha))
      · exact a.right_proper.2 (univ_subset_iff.mp (he ▸ hb))
    · rw [ite_eq_right hne]
      exact sum_nonneg fun e _ => hu e
  have hLower : (3:ℝ)*(196/100) ≤
      borderMass G u (S ∩ B) + borderMass G u (S ∩ D) + borderMass G u (T ∩ B) + borderMass G u (T ∩ D) := by
    have hSB := hCell (S ∩ B) (Or.inl inter_subset_left)
    have hSD := hCell (S ∩ D) (Or.inl inter_subset_left)
    have hTB := hCell (T ∩ B) (Or.inr inter_subset_left)
    have hTD := hCell (T ∩ D) (Or.inr inter_subset_left)
    by_cases h₁ : (S ∩ B).Nonempty <;> by_cases h₂ : (S ∩ D).Nonempty <;>
      by_cases h₃ : (T ∩ B).Nonempty <;> by_cases h₄ : (T ∩ D).Nonempty <;>
      simp only [h₁,h₂,h₃,h₄,ite_true,ite_false] at hCount hSB hSD hTB hTD <;>
      first | omega | linarith only [hSB,hSD,hTB,hTD]
  have hR : borderMass G u (C \ F) ≤ borderMass G u C + borderMass G u F := by
    have hDis : Disjoint (C \ F) F := disjoint_sdiff.symm
    have he := borderMass_union G u hDis
    rw [sdiff_union_of_subset hFC] at he
    linarith only [he,mass_le_border hu hDis]
  obtain ⟨ha,hda⟩ := row_decomposition hCover b.disjoint
  obtain ⟨ht,hdt⟩ := row_decomposition ((union_comm T S).trans hCover) b.disjoint
  have hm₁ := borderMass_union G u hda
  have hm₂ := borderMass_union G u hdt
  rw [← ha] at hm₁
  rw [← ht] at hm₂
  have hm₃ := borderMass_union G u a.disjoint
  rw [a.covers] at hm₃
  have hPaid : crossingMass G u (S ∩ B) (S ∩ D) + crossingMass G u (T ∩ B) (T ∩ D) ≤
      crossingMass G u B D :=
    crossingMass_pair_le hu inter_subset_right inter_subset_right inter_subset_right inter_subset_right
      (a.disjoint.mono inter_subset_left inter_subset_left) (a.disjoint.mono inter_subset_left inter_subset_left)
  linarith only [hLower,hR,hm₁,hm₂,hm₃,hPaid,a.thin,b.thin,hC,hF]

theorem unique_pair {b : DeficientSplit G u C F} (hFC : F ⊆ C) (hu : ∀ e, 0 ≤ u e)
    (hCuts : ∀ S, G.proper S → 196/100 ≤ borderMass G u S)
    (hC : borderMass G u C ≤ 201/100) (hF : borderMass G u F ≤ 201/100) :
    (a.left = b.left ∧ a.right = b.right) ∨ (a.left = b.right ∧ a.right = b.left) := by
  have ha := part_complement_eq a.covers a.disjoint
  have hb := part_complement_eq b.covers b.disjoint
  have hb' := part_complement_eq b.swap.covers b.swap.disjoint
  rcases a.unique_left hFC hu hCuts hC hF with h | h
  · exact Or.inl ⟨h,(ha.trans (congrArg (fun s : Shore G => (C \ F) \ s) h)).trans hb.symm⟩
  · exact Or.inr ⟨h,(ha.trans (congrArg (fun s : Shore G => (C \ F) \ s) h)).trans hb'.symm⟩

end DeficientSplit
end WeightedECSS.Frontier
