module

public import Solution.Frontier.DecodedRoute
import Mathlib.Tactic

/-! Sum the charges of the physical stops and the distinct bypasses.
Subdivision singleton stops carry no local purchase price. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierRoutes
open Graph

variable (p : FrontierRoutes)

theorem base_sum (S : Finset p.Column) (F : Finset (Shore p.a.G))
    (hF : p.a.G.frontier p.a.d p.a.C p.a.X p.a.table F) (B : Edges p.a.G)
    (hS : S.image p.ranks.shore = expandedMembers p.a.G p.a.heavyLabels p.a.C F) :
    let f : ChosenFrontier := ⟨p.a,F,hF,B⟩
    (∑ i ∈ S,p.score i) = ∑ F ∈ f.members, (f.stopScore F + 200*f.fractionalCost F) := by
  let f : ChosenFrontier := ⟨p.a,F,hF,B⟩
  let I := S.filter (fun i => (p.physical i).Nonempty)
  have hImage : I.image p.physical = F := by
    ext D
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have hI := mem_filter.mp hi
      have hSh : p.ranks.shore i ∈ expandedMembers p.a.G p.a.heavyLabels p.a.C F := hS ▸ mem_image_of_mem _ hI.1
      rcases expanded_mem_iff.mp hSh with ⟨W,hW,hEq⟩ | ⟨e,he,_,hEq⟩
      · have hh : p.physical i = W := by
          unfold physical
          rw [← hEq,originalPart_extended]
        rwa [hh]
      · have hh : p.physical i = ∅ := by
          unfold physical
          rw [← hEq,originalPart_middle e he]
        exact (hI.2.ne_empty hh).elim
    · intro hD
      have hExt : extendedShore p.a.G p.a.heavyLabels D ∈ expandedMembers p.a.G p.a.heavyLabels p.a.C F := expanded_mem_iff.mpr (Or.inl ⟨D,hD,rfl⟩)
      have hm : extendedShore p.a.G p.a.heavyLabels D ∈ S.image p.ranks.shore := hS.symm ▸ hExt
      obtain ⟨i,hi,hEq⟩ := mem_image.mp hm
      have hPhys : p.physical i = D := by
        unfold physical
        rw [hEq,originalPart_extended]
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hPhys.symm ▸ f.partition.nonempty D hD⟩,hPhys⟩
  have hEmb (i : p.Column) (hi : i ∈ I) : extendedShore p.a.G p.a.heavyLabels (p.physical i) = p.ranks.shore i := by
    have hI := mem_filter.mp hi
    have hSh : p.ranks.shore i ∈ expandedMembers p.a.G p.a.heavyLabels p.a.C F := hS ▸ mem_image_of_mem _ hI.1
    rcases expanded_mem_iff.mp hSh with ⟨W,_,hEq⟩ | ⟨e,he,_,hEq⟩
    · unfold physical
      rw [← hEq,originalPart_extended]
    · have hEmpty : p.physical i = ∅ := by
        unfold physical
        rw [← hEq,originalPart_middle e he]
      exact (hI.2.ne_empty hEmpty).elim
  have hInj : Set.InjOn p.physical (I : Set p.Column) := by
    intro i hi j hj h
    apply familyMember_injective _
    have hl := hEmb i hi
    have hr := hEmb j hj
    exact hl.symm.trans ((congrArg (extendedShore p.a.G p.a.heavyLabels) h).trans hr)
  change _ = ∑ D ∈ F, (f.stopScore D + 200*f.fractionalCost D)
  rw [← hImage,sum_image hInj]
  have hSum : (∑ i ∈ I,p.score i) = ∑ i ∈ S,p.score i := by
    unfold I
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : (p.physical i).Nonempty <;> simp [h,score]
  rw [← hSum]
  apply sum_congr rfl
  intro i hi
  rw [score,ite_eq_left (mem_filter.mp hi).2]
  rfl

theorem decoded_budget_le (R : p.RouteResult) :
    (p.decoded R).budget ≤ ∑ j ∈ R.mask, p.routes.network.spend j := by
  have hCharge := p.routes.selected_charges R.noFallback R.walk R.enabled
  have hBase := p.base_sum (p.routes.visited R.mask) (p.decoded R).members (p.decoded R).front
    (p.decoded R).boughtBypasses (p.decoded_expanded R)
  have hSub : (p.selectedBypasses R.mask).image (fun e => e.castSucc) ⊆ p.routes.installed R.mask := by
    intro e he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hj).2
  have hPaid : p.a.G.cost p.a.d (p.selectedBypasses R.mask) ≤
      ∑ e ∈ p.routes.installed R.mask,p.routes.label e := by
    have hEq : (∑ e ∈ (p.selectedBypasses R.mask).image (fun e => e.castSucc),p.routes.label e) =
        p.a.G.cost p.a.d (p.selectedBypasses R.mask) := by
      rw [sum_image (Fin.castSucc_injective _).injOn]
      apply sum_congr rfl
      intro e _
      change p.memoryPrice e.castSucc = p.a.d e
      rw [memoryPrice,Fin.lastCases_castSucc]
    rw [← hEq]
    exact sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => p.routes.label_nonneg e)
  unfold ChosenFrontier.budget
  rw [← hBase]
  exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hPaid (by norm_num))).trans hCharge

end WeightedECSS.Frontier.FrontierRoutes
