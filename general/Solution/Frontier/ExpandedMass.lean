module

public import Solution.Frontier.ExpandedFrontier
import all Solution.Frontier.Subdivision
import Mathlib.Tactic

/-! Exterior mass is unchanged by expanding a physical cluster. Each
subdivision singleton has boundary mass twice that of its label. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

variable {G : Graph} (J : Edges G) (u : Point G)

lemma middle_border (e : E G) (he : e ∈ J) :
    borderMass (subdivided G J) (subdividedPoint G J u) {middleVertex G J e he} = 2*u e := by
  rw [borderMass_by_label]
  have h (f : E G) : labelContribution G J u {middleVertex G J e he} (f,false) +
      labelContribution G J u {middleVertex G J e he} (f,true) = if f = e then 2*u e else 0 := by
    rw [label_case]
    dsimp only
    have hOrig (v : V G) : originalVertex G J v ∉ ({middleVertex G J e he} : Shore (subdivided G J)) := by
      rw [mem_singleton]
      exact (middleVertex_not_original G J e he v).symm
    by_cases hF : f ∈ J
    · have hMid : middleVertex G J f hF ∈ ({middleVertex G J e he} : Shore (subdivided G J)) ↔ f = e := by
        rw [mem_singleton]
        exact ⟨middleVertex_injective G J hF he,fun hEq => by subst f; rfl⟩
      simp only [dite_eq_left hF,hOrig,hMid,iff_false,false_iff,not_not]
      by_cases hEq : f = e <;> simp [hEq,two_mul]
    · have hNe : f ≠ e := fun hEq => hF (hEq.symm ▸ he)
      simp [hF,hNe,hOrig]
  simp [h]

lemma expanded_complement {C : Shore G} (hJ : J ⊆ G.internal univ C) :
    extendedShore G J (univ \ C) = univ \ extendedShore G J C := by
  ext v
  rcases expanded_vertex_cases G J v with ⟨w,rfl⟩ | ⟨e,he,rfl⟩
  · rw [original_mem_extended G J (univ \ C) w,mem_sdiff,mem_sdiff,original_mem_extended G J C w]
    simp
  · rw [middle_mem_extended G J (univ \ C) e he,mem_sdiff,middle_mem_extended G J C e he]
    refine iff_of_false ?_ (fun h => h.2 (hJ he))
    exact fun h => (mem_sdiff.mp (mem_filter.mp h).2.1).2 (mem_filter.mp (hJ he)).2.1

private lemma expanded_with_exterior {C F : Shore G} (hJ : J ⊆ G.internal univ C) :
    extendedShore G J (F ∪ (univ \ C)) = extendedShore G J F ∪ extendedShore G J (univ \ C) := by
  ext v
  rcases expanded_vertex_cases G J v with ⟨w,rfl⟩ | ⟨e,he,rfl⟩
  · rw [original_mem_extended G J (F ∪ (univ \ C)) w,mem_union,mem_union,
      original_mem_extended G J F w,original_mem_extended G J (univ \ C) w]
  · have hIn := (mem_filter.mp (hJ he)).2
    rw [mem_union,middle_mem_extended G J _ e he,middle_mem_extended G J _ e he,middle_mem_extended G J _ e he]
    simp only [internal,mem_filter,mem_union,mem_sdiff,mem_univ,true_and,hIn.1,hIn.2,not_true_eq_false,or_false,and_false]

theorem exterior_unchanged {C F : Shore G} (hJ : J ⊆ G.internal univ C) (hFC : F ⊆ C) :
    crossingMass (subdivided G J) (subdividedPoint G J u) (extendedShore G J F) (univ \ extendedShore G J C) =
      crossingMass G u F (univ \ C) := by
  have hd : Disjoint F (univ \ C) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (hFC h)
  have he := borderMass_union (subdivided G J) (subdividedPoint G J u) (extendedShore_disjoint G J hd)
  rw [← expanded_with_exterior J hJ,extended_border,extended_border,extended_border] at he
  rw [← expanded_complement J hJ]
  linarith only [he,borderMass_union G u hd]

private lemma cross_disjoint_union (G : Graph) (u : Point G) {F : Finset (Shore G)} {D : Shore G}
    (hd : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) (hD : ∀ A ∈ F, Disjoint A D) :
    crossingMass G u (F.biUnion id) D = ∑ A ∈ F, crossingMass G u A D := by
  induction F using Finset.induction_on with
  | empty => simp [linksBetween,mass,crossingMass]
  | insert A F hA ih =>
    rw [biUnion_insert,sum_insert hA]
    simp only [id_eq]
    have hAF : Disjoint A (F.biUnion id) := by
      apply disjoint_left.mpr
      intro v hv h
      obtain ⟨B,hB,hvB⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (hd A (mem_insert_self _ _) B (mem_insert_of_mem hB)
        (fun hEq => hA (hEq.symm ▸ hB))) hv hvB
    rw [crossingMass_union G u hAF (hD A (mem_insert_self _ _))]
    rw [ih (fun B hB E hE => hd B (mem_insert_of_mem hB) E (mem_insert_of_mem hE))
      (fun B hB => hD B (mem_insert_of_mem hB))]

theorem at_most_two_exposed {F : Finset (Shore G)} {C : Shore G} (hC : borderMass G u C ≤ 201/100)
    (hu : ∀ e, 0 ≤ u e) (hIn : ∀ A ∈ F, A ⊆ C)
    (hd : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B)
    (hExposed : ∀ A ∈ F, (8 : ℝ)/10 ≤ crossingMass G u A (univ \ C)) : F.card ≤ 2 := by
  have hD (A : Shore G) (hA : A ∈ F) : Disjoint A (univ \ C) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (hIn A hA h)
  have hLower : (F.card : ℝ)*(8/10) ≤ ∑ A ∈ F,crossingMass G u A (univ \ C) := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := F) (fun A hA => hExposed A hA)
  rw [← cross_disjoint_union G u hd hD] at hLower
  have hUpper : crossingMass G u (F.biUnion id) (univ \ C) ≤ borderMass G u C := by
    rw [borderMass_as_crossing]
    apply crossingMass_mono hu _ Subset.rfl
    intro v hv
    obtain ⟨A,hA,hvA⟩ := mem_biUnion.mp hv
    exact hIn A hA hvA
  by_contra! h
  have hc : (3:ℝ) ≤ F.card := by exact_mod_cast h
  linarith only [hLower,hUpper,hc,hC]

end WeightedECSS.Frontier
