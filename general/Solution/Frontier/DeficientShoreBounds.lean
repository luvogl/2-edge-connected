module

public import Solution.Frontier.DeficientCuts
import Mathlib.Tactic

/-! A deficient cut leaves two shores with substantial mass to the exterior. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

variable {G : Graph} {u : Point G} {C F : Shore G}
variable (a : DeficientSplit G u C F)

namespace DeficientSplit

lemma cover_with_deleted (hFC : F ⊆ C) : a.left ∪ a.right ∪ F = C := by
  rw [a.covers,sdiff_union_of_subset hFC]

lemma mem_cluster (hFC : F ⊆ C) (v : V G) : v ∈ C ↔ (v ∈ a.left ∨ v ∈ a.right) ∨ v ∈ F := by
  have h := congrArg (fun S : Shore G => v ∈ S) (a.cover_with_deleted hFC).symm
  simpa only [mem_union] using (Iff.of_eq h)

lemma shore_complement (hFC : F ⊆ C) : (univ \ a.left : Shore G) = a.right ∪ F ∪ (univ \ C) := by
  ext v
  simp only [mem_sdiff,mem_univ,true_and,mem_union]
  have he := a.mem_cluster hFC v
  have hD₁ : ¬ (v ∈ a.left ∧ v ∈ a.right) := fun h => disjoint_left.mp a.disjoint h.1 h.2
  have hD₂ : ¬ (v ∈ a.left ∧ v ∈ F) := fun h => disjoint_left.mp a.left_disjoint_deleted h.1 h.2
  tauto

lemma deleted_complement (hFC : F ⊆ C) : (univ \ F : Shore G) = a.left ∪ a.right ∪ (univ \ C) := by
  ext v
  simp only [mem_sdiff,mem_univ,true_and,mem_union]
  have he := a.mem_cluster hFC v
  have hD₁ : ¬ (v ∈ F ∧ v ∈ a.right) := fun h => disjoint_left.mp a.right_disjoint_deleted h.2 h.1
  have hD₂ : ¬ (v ∈ F ∧ v ∈ a.left) := fun h => disjoint_left.mp a.left_disjoint_deleted h.2 h.1
  tauto

lemma side_deleted_complement (hFC : F ⊆ C) : (univ \ (a.left ∪ F) : Shore G) = a.right ∪ (univ \ C) := by
  ext v
  simp only [mem_sdiff,mem_univ,true_and,mem_union]
  have he := a.mem_cluster hFC v
  have hD₁ : ¬ (v ∈ a.left ∧ v ∈ a.right) := fun h => disjoint_left.mp a.disjoint h.1 h.2
  have hD₂ : ¬ (v ∈ F ∧ v ∈ a.right) := fun h => disjoint_left.mp a.right_disjoint_deleted h.2 h.1
  tauto

private lemma disjoint_exterior {S : Shore G} (h : S ⊆ C) : Disjoint S (univ \ C) :=
  disjoint_left.mpr fun _ hS hD => (mem_sdiff.mp hD).2 (h hS)

lemma left_in_cluster : a.left ⊆ C := a.left_subset.trans sdiff_subset
lemma right_in_cluster : a.right ⊆ C := a.right_subset.trans sdiff_subset

lemma exterior_mass_cluster (hFC : F ⊆ C) :
    borderMass G u C = crossingMass G u a.left (univ \ C) +
      crossingMass G u a.right (univ \ C) + crossingMass G u F (univ \ C) := by
  rw [borderMass_as_crossing]
  have he : crossingMass G u C (univ \ C) = crossingMass G u (a.left ∪ a.right ∪ F) (univ \ C) :=
    congrArg (fun S : Shore G => crossingMass G u S (univ \ C)) (a.cover_with_deleted hFC).symm
  rw [he,crossingMass_union G u (disjoint_union_left.mpr ⟨a.left_disjoint_deleted,a.right_disjoint_deleted⟩)
    (disjoint_exterior (union_subset a.left_in_cluster a.right_in_cluster)),
    crossingMass_union G u a.disjoint (disjoint_exterior a.left_in_cluster)]

lemma exterior_mass_left (hFC : F ⊆ C) :
    borderMass G u a.left = crossingMass G u a.left a.right + crossingMass G u a.left F +
      crossingMass G u a.left (univ \ C) := by
  rw [borderMass_as_crossing,a.shore_complement hFC,
    crossingMass_union_right G u (disjoint_exterior (union_subset a.right_in_cluster hFC))
      (disjoint_union_right.mpr ⟨a.disjoint,a.left_disjoint_deleted⟩),
    crossingMass_union_right G u a.right_disjoint_deleted a.disjoint]

lemma exterior_mass_right (hFC : F ⊆ C) :
    borderMass G u a.right = crossingMass G u a.left a.right + crossingMass G u a.right F +
      crossingMass G u a.right (univ \ C) := by
  have he := a.swap.exterior_mass_left hFC
  change borderMass G u a.right = crossingMass G u a.right a.left + crossingMass G u a.right F +
    crossingMass G u a.right (univ \ C) at he
  rwa [crossingMass_comm G u a.right a.left] at he

lemma exterior_mass_deleted (hFC : F ⊆ C) :
    borderMass G u F = crossingMass G u a.left F + crossingMass G u a.right F +
      crossingMass G u F (univ \ C) := by
  rw [borderMass_as_crossing,a.deleted_complement hFC,
    crossingMass_union_right G u (disjoint_exterior (union_subset a.left_in_cluster a.right_in_cluster))
      (disjoint_union_right.mpr ⟨a.left_disjoint_deleted.symm,a.right_disjoint_deleted.symm⟩),
    crossingMass_union_right G u a.disjoint a.left_disjoint_deleted.symm,
    crossingMass_comm G u F a.left,crossingMass_comm G u F a.right]

lemma exterior_mass_left_deleted (hFC : F ⊆ C) :
    borderMass G u (a.left ∪ F) = crossingMass G u a.left a.right + crossingMass G u a.right F +
      crossingMass G u a.left (univ \ C) + crossingMass G u F (univ \ C) := by
  have he := borderMass_union G u a.left_disjoint_deleted
  rw [a.exterior_mass_left hFC,a.exterior_mass_deleted hFC] at he
  linarith only [he]

lemma left_deleted_proper : G.proper (a.left ∪ F) := by
  refine ⟨a.left_nonempty.mono subset_union_left,fun he => ?_⟩
  obtain ⟨v,hv⟩ := a.right_nonempty
  have hv' : v ∈ a.left ∪ F := he.symm ▸ mem_univ v
  exact (mem_union.mp hv').elim (fun h => disjoint_left.mp a.disjoint h hv)
    (fun h => disjoint_left.mp a.right_disjoint_deleted hv h)

theorem left_exterior_lower (hFC : F ⊆ C) (hCuts : ∀ S, G.proper S → 196/100 ≤ borderMass G u S)
    (hF : borderMass G u F ≤ 201/100) : (85/100:ℝ) ≤ crossingMass G u a.left (univ \ C) := by
  linarith only [hCuts _ a.left_proper,hCuts _ a.left_deleted_proper,a.exterior_mass_left hFC,
    a.exterior_mass_left_deleted hFC,a.exterior_mass_deleted hFC,a.thin,hF]

theorem shore_masses (hFC : F ⊆ C) (hNon : ∀ e, 0 ≤ u e)
    (hCuts : ∀ S, G.proper S → 196/100 ≤ borderMass G u S)
    (hC : borderMass G u C ≤ 201/100) (hF : borderMass G u F ≤ 201/100) :
    crossingMass G u F (univ \ C) ≤ 1/5 ∧
    (85/100 ≤ crossingMass G u a.left (univ \ C) ∧ crossingMass G u a.left (univ \ C) ≤ 125/100) ∧
    (85/100 ≤ crossingMass G u a.right (univ \ C) ∧ crossingMass G u a.right (univ \ C) ≤ 125/100) ∧
    borderMass G u a.left ≤ 24/10 ∧ borderMass G u a.right ≤ 24/10 := by
  have ha := a.exterior_mass_left hFC
  have hb := a.exterior_mass_right hFC
  have hc := a.exterior_mass_cluster hFC
  have hf := a.exterior_mass_deleted hFC
  have hL := hCuts _ a.left_proper
  have hR := hCuts _ a.right_proper
  have hF0 := crossingMass_nonneg hNon F (univ \ C)
  have hLD := a.left_exterior_lower hFC hCuts hF
  have hRD : 85/100 ≤ crossingMass G u a.right (univ \ C) := a.swap.left_exterior_lower hFC hCuts hF
  refine ⟨?_,⟨hLD,?_⟩,⟨hRD,?_⟩,?_,?_⟩ <;>
    linarith only [ha,hb,hc,hf,hL,hR,hF0,hLD,hRD,hC,hF,a.thin]

lemma no_straddle {H : Shore G} (hH : H ⊆ C) (hHF : Disjoint H F)
    (hCut : ∀ S, G.proper S → 196/100 ≤ borderMass G u S)
    (hB : H.card = 1 ∨ borderMass G u H ≤ 201/100)
    (hNon : ∀ e, 0 ≤ u e) : H ⊆ a.left ∨ H ⊆ a.right := by
  have hC : H = H ∩ a.left ∪ H ∩ a.right := by
    ext v
    simp only [mem_union,mem_inter]
    have he (hv : v ∈ H) : v ∈ a.left ∨ v ∈ a.right := by
      apply mem_union.mp
      rw [a.covers]
      exact mem_sdiff.mpr ⟨hH hv,fun h => disjoint_left.mp hHF hv h⟩
    tauto
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h.1
  obtain ⟨y,hy,hy'⟩ := not_subset.mp h.2
  have hY : y ∈ a.left := by
    have he : y ∈ H ∩ a.left ∪ H ∩ a.right := hC ▸ hy
    exact (mem_inter.mp ((mem_union.mp he).resolve_right (fun hs => hy' (mem_inter.mp hs).2))).2
  have hX : x ∈ a.right := by
    have he : x ∈ H ∩ a.left ∪ H ∩ a.right := hC ▸ hx
    exact (mem_inter.mp ((mem_union.mp he).resolve_left (fun hs => hx' (mem_inter.mp hs).2))).2
  have hxy : x ≠ y := fun he => hx' (he.symm ▸ hY)
  have hCard : 1 < H.card := one_lt_card.mpr ⟨x,hx,y,hy,hxy⟩
  have hBH := hB.resolve_left (by omega)
  have hLt : G.proper (H ∩ a.left) :=
    ⟨⟨y,mem_inter.mpr ⟨hy,hY⟩⟩,fun he => hx' ((mem_inter.mp (he.symm ▸ mem_univ x)).2)⟩
  have hRt : G.proper (H ∩ a.right) :=
    ⟨⟨x,mem_inter.mpr ⟨hx,hX⟩⟩,fun he => hy' ((mem_inter.mp (he.symm ▸ mem_univ y)).2)⟩
  have hI := borderMass_union G u (a.disjoint.mono (inter_subset_right (s₁ := H)) (inter_subset_right (s₁ := H)))
  rw [← hC] at hI
  have hMass := crossingMass_mono hNon (inter_subset_right (s₁ := H) (s₂ := a.left))
    (inter_subset_right (s₁ := H) (s₂ := a.right))
  linarith only [hCut _ hLt,hCut _ hRt,hI,hBH,hMass,a.thin]

end DeficientSplit
end WeightedECSS.Frontier
