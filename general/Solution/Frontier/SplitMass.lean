module

public import Solution.Graph.CutSums
import Mathlib.Tactic

/-! Capacity identities for disjoint shores in the frontier calculation. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

variable {G : Graph}

@[expose] def linksBetween (G : Graph) (A B : Shore G) : Edges G :=
  univ.filter fun e => ((G.ends e).1 ∈ A ∧ (G.ends e).2 ∈ B) ∨ ((G.ends e).2 ∈ A ∧ (G.ends e).1 ∈ B)

abbrev crossingMass (G : Graph) (u : Point G) (A B : Shore G) := G.mass u (linksBetween G A B)

abbrev borderMass (G : Graph) (u : Point G) (S : Shore G) := G.mass u (G.cut univ S)

lemma mem_linksBetween {A B : Shore G} {e : E G} :
    e ∈ linksBetween G A B ↔ ((G.ends e).1 ∈ A ∧ (G.ends e).2 ∈ B) ∨
      ((G.ends e).2 ∈ A ∧ (G.ends e).1 ∈ B) := by simp [linksBetween]

lemma linksBetween_comm (G : Graph) (A B : Shore G) : linksBetween G A B = linksBetween G B A := by
  ext e
  simp only [mem_linksBetween]
  tauto

lemma crossingMass_comm (G : Graph) (u : Point G) (A B : Shore G) :
    crossingMass G u A B = crossingMass G u B A := congrArg (G.mass u) (linksBetween_comm G A B)

lemma crossingMass_nonneg {u : Point G} (h : ∀ e, 0 ≤ u e) (A B : Shore G) :
    0 ≤ crossingMass G u A B := sum_nonneg fun e _ => h e

lemma linksBetween_mono {A B C D : Shore G} (hA : A ⊆ C) (hB : B ⊆ D) :
    linksBetween G A B ⊆ linksBetween G C D := by
  intro e he
  rcases mem_linksBetween.mp he with h | h
  · exact mem_linksBetween.mpr (Or.inl ⟨hA h.1,hB h.2⟩)
  · exact mem_linksBetween.mpr (Or.inr ⟨hA h.1,hB h.2⟩)

lemma crossingMass_mono {u : Point G} (h : ∀ e, 0 ≤ u e) {A B C D : Shore G} (hA : A ⊆ C) (hB : B ⊆ D) :
    crossingMass G u A B ≤ crossingMass G u C D :=
  sum_le_sum_of_subset_of_nonneg (linksBetween_mono hA hB) fun e _ _ => h e

lemma linksBetween_union (G : Graph) (A B C : Shore G) :
    linksBetween G (A ∪ B) C = linksBetween G A C ∪ linksBetween G B C := by
  ext e
  simp only [mem_linksBetween,mem_union]
  tauto

lemma disjoint_linksBetween {A B C : Shore G} (h : Disjoint A B) (ha : Disjoint A C) :
    Disjoint (linksBetween G A C) (linksBetween G B C) := by
  apply disjoint_left.mpr
  intro e h₁ h₂
  rcases mem_linksBetween.mp h₁ with h₁ | h₁ <;> rcases mem_linksBetween.mp h₂ with h₂ | h₂
  · exact disjoint_left.mp h h₁.1 h₂.1
  · exact disjoint_left.mp ha h₁.1 h₂.2
  · exact disjoint_left.mp ha h₁.1 h₂.2
  · exact disjoint_left.mp h h₁.1 h₂.1

lemma crossingMass_union (G : Graph) (u : Point G) {A B C : Shore G}
    (h : Disjoint A B) (ha : Disjoint A C) :
    crossingMass G u (A ∪ B) C = crossingMass G u A C + crossingMass G u B C := by
  change G.mass u (linksBetween G (A ∪ B) C) = G.mass u (linksBetween G A C) + G.mass u (linksBetween G B C)
  unfold mass
  rw [linksBetween_union,sum_union (disjoint_linksBetween h ha)]

lemma crossingMass_union_right (G : Graph) (u : Point G) {A B C : Shore G}
    (h : Disjoint B C) (hb : Disjoint A B) :
    crossingMass G u A (B ∪ C) = crossingMass G u A B + crossingMass G u A C := by
  rw [crossingMass_comm G u A (B ∪ C),crossingMass_union G u h hb.symm,
    crossingMass_comm G u B A,crossingMass_comm G u C A]

lemma crossingMass_pair_le {u : Point G} (h : ∀ e, 0 ≤ u e) {A B C D S T : Shore G}
    (hA : A ⊆ S) (hB : B ⊆ S) (hC : C ⊆ T) (hD : D ⊆ T)
    (hab : Disjoint A B) (had : Disjoint A D) :
    crossingMass G u A C + crossingMass G u B D ≤ crossingMass G u S T := by
  have hdis : Disjoint (linksBetween G A C) (linksBetween G B D) := by
    apply disjoint_left.mpr
    intro e h₁ h₂
    rcases mem_linksBetween.mp h₁ with h₁ | h₁ <;> rcases mem_linksBetween.mp h₂ with h₂ | h₂
    · exact disjoint_left.mp hab h₁.1 h₂.1
    · exact disjoint_left.mp had h₁.1 h₂.2
    · exact disjoint_left.mp had h₁.1 h₂.2
    · exact disjoint_left.mp hab h₁.1 h₂.1
  change (∑ e ∈ linksBetween G A C,u e) + (∑ e ∈ linksBetween G B D,u e) ≤ ∑ e ∈ linksBetween G S T,u e
  rw [← sum_union hdis]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (linksBetween_mono hA hC) (linksBetween_mono hB hD))
    (fun e _ _ => h e)

lemma borderMass_as_crossing (G : Graph) (u : Point G) (A : Shore G) :
    borderMass G u A = crossingMass G u A (univ \ A) := by
  apply congrArg (G.mass u)
  ext e
  simp only [mem_linksBetween,mem_cut_iff,mem_univ,true_and,mem_sdiff]
  tauto

lemma borderMass_union (G : Graph) (u : Point G) {A B : Shore G} (h : Disjoint A B) :
    borderMass G u A + borderMass G u B = borderMass G u (A ∪ B) + 2*crossingMass G u A B := by
  have hd : (univ \ A : Shore G) = B ∪ (univ \ (A ∪ B)) := by
    ext v
    simp only [mem_sdiff,mem_univ,true_and,mem_union]
    have he : ¬ (v ∈ A ∧ v ∈ B) := fun hv => disjoint_left.mp h hv.1 hv.2
    tauto
  have he : (univ \ B : Shore G) = A ∪ (univ \ (A ∪ B)) := by
    ext v
    simp only [mem_sdiff,mem_univ,true_and,mem_union]
    have he : ¬ (v ∈ A ∧ v ∈ B) := fun hv => disjoint_left.mp h hv.1 hv.2
    tauto
  have hD (X : Shore G) (hX : X ⊆ A ∪ B) : Disjoint X (univ \ (A ∪ B)) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 (hX h₁)
  calc
    borderMass G u A + borderMass G u B =
        crossingMass G u (B ∪ (univ \ (A ∪ B))) A + crossingMass G u (A ∪ (univ \ (A ∪ B))) B := by
      rw [borderMass_as_crossing G u A,borderMass_as_crossing G u B,hd,he,
        crossingMass_comm G u A _,crossingMass_comm G u B _]
    _ = borderMass G u (A ∪ B) + 2*crossingMass G u A B := by
      rw [crossingMass_union G u (hD B subset_union_right) h.symm,
        crossingMass_union G u (hD A subset_union_left) h,borderMass_as_crossing G u (A ∪ B),
        crossingMass_union G u h (hD A subset_union_left),
        crossingMass_comm G u B A,crossingMass_comm G u (univ \ (A ∪ B)) A,
        crossingMass_comm G u (univ \ (A ∪ B)) B]
      ring

lemma crossing_to_partition (G : Graph) (u : Point G) {A B C D : Shore G}
    (hA : Disjoint A B) (hC : Disjoint C D) (h : A ∪ B = C ∪ D) :
    crossingMass G u A B = crossingMass G u (A ∩ C) (B ∩ C) +
      crossingMass G u (A ∩ D) (B ∩ D) +
      crossingMass G u (A ∩ C) (B ∩ D) + crossingMass G u (A ∩ D) (B ∩ C) := by
  have hSub (W : Shore G) (hW : W ⊆ A ∪ B) : W = (W ∩ C) ∪ (W ∩ D) := by
    ext v
    simp only [mem_union,mem_inter]
    have hv (hv : v ∈ W) : v ∈ C ∨ v ∈ D := mem_union.mp (h ▸ hW hv)
    tauto
  have ha := hSub A subset_union_left
  have hb := hSub B subset_union_right
  have hAct : Disjoint (A ∩ C) (A ∩ D) := hC.mono inter_subset_right inter_subset_right
  have hBct : Disjoint (B ∩ C) (B ∩ D) := hC.mono inter_subset_right inter_subset_right
  have hPiece (X : Shore G) (hx : X ⊆ A) : crossingMass G u X B =
      crossingMass G u X (B ∩ C) + crossingMass G u X (B ∩ D) := by
    calc
      crossingMass G u X B = crossingMass G u ((B ∩ C) ∪ (B ∩ D)) X := by
        exact (crossingMass_comm G u X B).trans (congrArg (fun Y => crossingMass G u Y X) hb)
      _ = _ := by
        rw [crossingMass_union G u hBct (hA.symm.mono inter_subset_left hx),
          crossingMass_comm G u (B ∩ C) X,crossingMass_comm G u (B ∩ D) X]
  calc
    crossingMass G u A B = crossingMass G u ((A ∩ C) ∪ (A ∩ D)) B := by nth_rw 1 [← ha]
    _ = crossingMass G u (A ∩ C) B + crossingMass G u (A ∩ D) B := by
      rw [crossingMass_union G u hAct (hA.mono_left inter_subset_left)]
    _ = _ := by
      rw [hPiece (A ∩ C) inter_subset_left,hPiece (A ∩ D) inter_subset_left]
      ring

end WeightedECSS.Frontier
