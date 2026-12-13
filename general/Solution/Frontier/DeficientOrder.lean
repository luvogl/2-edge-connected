module

public import Solution.Frontier.DeficientShoreBounds
import Mathlib.Tactic

/-! Opposite shores of disjoint deficient members are strictly nested.
This orders the bypass demands by nested shores. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.DeficientSplit
open Graph

variable {G : Graph} {u : Point G} {C F J : Shore G}
variable (a : DeficientSplit G u C F) (b : DeficientSplit G u C J)

lemma shore_mem_cases (hF : F ⊆ C) {v : V G} (hv : v ∈ C) : v ∈ a.left ∨ v ∈ a.right ∨ v ∈ F := by
  have h := (a.mem_cluster hF v).mp hv
  tauto

lemma overlap_crossing_bound (hF : F ⊆ C) (hJ : J ⊆ C) (hJr : J ⊆ a.right) (hFl : F ⊆ b.left)
    (hu : ∀ e, 0 ≤ u e) : crossingMass G u (a.left ∩ b.right) (C \ (a.left ∩ b.right)) ≤
      crossingMass G u a.left a.right + crossingMass G u b.left b.right := by
  have h (x y : V G) (hx : x ∈ a.left ∩ b.right) (hy : y ∈ C \ (a.left ∩ b.right)) :
      y ∈ a.right ∨ y ∈ b.left := by
    obtain ⟨hyC,hn⟩ := mem_sdiff.mp hy
    have h₁ := a.shore_mem_cases hF hyC
    have h₂ := b.shore_mem_cases hJ hyC
    have h₃ : ¬ (y ∈ a.left ∧ y ∈ b.right) := fun h => hn (mem_inter.mpr h)
    have h₄ : y ∈ F → y ∈ b.left := fun h => hFl h
    have h₅ : y ∈ J → y ∈ a.right := fun h => hJr h
    tauto
  have hSub : linksBetween G (a.left ∩ b.right) (C \ (a.left ∩ b.right)) ⊆
      linksBetween G a.left a.right ∪ linksBetween G b.left b.right := by
    intro e he
    apply mem_union.mpr
    rcases mem_linksBetween.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact (h _ _ hx hy).elim (fun h => Or.inl (mem_linksBetween.mpr (Or.inl ⟨(mem_inter.mp hx).1,h⟩)))
        (fun h => Or.inr (mem_linksBetween.mpr (Or.inr ⟨h,(mem_inter.mp hx).2⟩)))
    · exact (h _ _ hx hy).elim (fun h => Or.inl (mem_linksBetween.mpr (Or.inr ⟨(mem_inter.mp hx).1,h⟩)))
        (fun h => Or.inr (mem_linksBetween.mpr (Or.inl ⟨h,(mem_inter.mp hx).2⟩)))
  apply (sum_le_sum_of_subset_of_nonneg hSub fun e _ _ => hu e).trans
  have h := sum_union_inter (s₁ := linksBetween G a.left a.right) (s₂ := linksBetween G b.left b.right) (f := u)
  have hNon : 0 ≤ ∑ e ∈ linksBetween G a.left a.right ∩ linksBetween G b.left b.right, u e :=
    sum_nonneg fun e _ => hu e
  exact (le_add_of_nonneg_right hNon).trans_eq h

lemma opposite_shores_disjoint (hF : F ⊆ C) (hJ : J ⊆ C) (hJr : J ⊆ a.right) (hFl : F ⊆ b.left)
    (hu : ∀ e, 0 ≤ u e) (hCut : ∀ S, G.proper S → 196/100 ≤ borderMass G u S)
    (hC : borderMass G u C ≤ 201/100) (hB : borderMass G u F ≤ 201/100) :
    Disjoint a.left b.right := by
  rw [disjoint_iff_inter_eq_empty]
  by_contra hn
  let X := a.left ∩ b.right
  have hXC : X ⊆ C := inter_subset_left.trans a.left_in_cluster
  have hX : G.proper X := ⟨nonempty_iff_ne_empty.mpr hn,fun h =>
    a.left_proper.2 (univ_subset_iff.mp (h ▸ (inter_subset_left : X ⊆ a.left)))⟩
  have he : (univ \ X : Shore G) = (C \ X) ∪ (univ \ C) := by
    ext v
    simp only [mem_sdiff,mem_univ,true_and,mem_union]
    have h (hv : v ∈ X) := hXC hv
    tauto
  have h₁ : Disjoint (C \ X) (univ \ C) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_sdiff.mp h).1
  have h₂ : Disjoint X (C \ X) := disjoint_sdiff
  have hδ := borderMass_as_crossing G u X
  rw [he,crossingMass_union_right G u h₁ h₂] at hδ
  have hBound := a.overlap_crossing_bound b hF hJ hJr hFl hu
  have hExt := crossingMass_mono hu (inter_subset_left : X ⊆ a.left) (Subset.rfl : (univ \ C : Shore G) ⊆ univ \ C)
  have hUpper := (a.shore_masses hF hu hCut hC hB).2.1.2
  linarith only [hδ,hBound,hExt,hUpper,a.thin,b.thin,hCut X hX]

theorem ordered_shores (hF : F ⊆ C) (hJ : J ⊆ C) (hJr : J ⊆ a.right) (hFl : F ⊆ b.left)
    (hFn : F.Nonempty) (hJn : J.Nonempty)
    (hu : ∀ e, 0 ≤ u e) (hCut : ∀ S, G.proper S → 196/100 ≤ borderMass G u S)
    (hC : borderMass G u C ≤ 201/100) (hB : borderMass G u F ≤ 201/100) :
    a.left ⊂ b.left ∧ b.right ⊂ a.right := by
  have hDis := a.opposite_shores_disjoint b hF hJ hJr hFl hu hCut hC hB
  have hLeft : a.left ⊆ b.left := by
    intro v hv
    rcases b.shore_mem_cases hJ (a.left_in_cluster hv) with he | he | he
    · exact he
    · exact (disjoint_left.mp hDis hv he).elim
    · exact (disjoint_left.mp a.disjoint hv (hJr he)).elim
  have hRight : b.right ⊆ a.right := by
    intro v hv
    rcases a.shore_mem_cases hF (b.right_in_cluster hv) with he | he | he
    · exact (disjoint_left.mp hDis he hv).elim
    · exact he
    · exact (disjoint_left.mp b.disjoint (hFl he) hv).elim
  refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hLeft,?_⟩,Finset.ssubset_iff_subset_ne.mpr ⟨hRight,?_⟩⟩
  · intro h
    obtain ⟨v,hv⟩ := hFn
    exact disjoint_left.mp a.left_disjoint_deleted (h.symm ▸ hFl hv) hv
  · intro h
    obtain ⟨v,hv⟩ := hJn
    exact disjoint_left.mp b.right_disjoint_deleted (h.symm ▸ hJr hv) hv

lemma restricted_to_ancestor {H : Shore G} (hFH : F ⊆ H) (hHC : H ⊆ C)
    (hF : F ⊆ C) (hu : ∀ e, 0 ≤ u e) (hCut : ∀ S, G.proper S → 196/100 ≤ borderMass G u S)
    (hB : borderMass G u F ≤ 201/100) (hH : crossingMass G u H (univ \ C) < 8/10) :
    ∃ b : DeficientSplit G u C H, b.left = a.left \ H ∧ b.right = a.right \ H := by
  have hNot (X : Shore G) (hMass : 85/100 ≤ crossingMass G u X (univ \ C)) : (X \ H).Nonempty := by
    by_contra hn
    have he : X ⊆ H := fun v hv => by
      by_contra h
      exact hn ⟨v,mem_sdiff.mpr ⟨hv,h⟩⟩
    have hLE := crossingMass_mono hu he (Subset.rfl : (univ \ C : Shore G) ⊆ univ \ C)
    linarith only [hMass,hLE,hH]
  have hL := hNot a.left (a.left_exterior_lower hF hCut hB)
  have hR := hNot a.right (a.swap.left_exterior_lower hF hCut hB)
  refine ⟨⟨a.left \ H,a.right \ H,hL,hR,a.disjoint.mono sdiff_subset sdiff_subset,?_,?_⟩,rfl,rfl⟩
  · ext v
    simp only [mem_union,mem_sdiff]
    have hC := a.mem_cluster hF v
    have hH' : v ∈ F → v ∈ H := fun h => hFH h
    tauto
  · exact (crossingMass_mono hu sdiff_subset sdiff_subset).trans_lt a.thin

end WeightedECSS.Frontier.DeficientSplit
