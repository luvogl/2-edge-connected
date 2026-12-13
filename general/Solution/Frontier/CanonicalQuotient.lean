module

public import Solution.Frontier.QuotientEncoding
public import Solution.Frontier.PhysicalFrontier
public import Solution.Frontier.FrontierInput
public import Solution.Machines.FamilyEncoding
import Solution.Machines.Determinism
import Mathlib.Tactic

/-! Give quotient vertices the order of the encoded member masks and
choose the virtual endpoints in physical label order. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

namespace FrontierInput
variable (a : FrontierInput)

lemma clusters_card : 2 ≤ a.C.card := a.stateIndex.2.1
lemma cluster_nonempty : a.C.Nonempty := card_pos.mp (by have := a.clusters_card; omega)

lemma cluster_border : borderMass a.G (realPoint a.g) a.C ≤ 201/100 := by
  by_cases h : a.C = univ
  · rw [h]
    norm_num [Graph.cut,Graph.mass]
  · have hIndex := a.stateIndex.2.2
    rw [ite_eq_right h] at hIndex
    exact hIndex.1

lemma exits_cut : a.X ⊆ a.G.cut univ a.C := by
  by_cases h : a.C = univ
  · have hs := a.stateIndex.2.2
    rw [ite_eq_left h] at hs
    simpa only [hs] using empty_subset (a.G.cut univ a.C)
  · have hs := a.stateIndex.2.2
    rw [ite_eq_right h] at hs
    exact hs.2.1

lemma exits_two (h : a.X ≠ ∅) : a.X.card = 2 := by
  have hs := a.stateIndex.2.2
  split at hs
  · exact (h hs).elim
  · exact hs.2.2

@[expose] def canonicalExits : QuotientExits a.G a.C a.X := by
  by_cases hX : a.X.Nonempty
  · let e := a.X.min' hX
    let f := a.X.max' hX
    have hX2 := a.exits_two hX.ne_empty
    have he : e ∈ a.X := min'_mem _ _
    have hf : f ∈ a.X := max'_mem _ _
    have hNe : e ≠ f := by
      intro h
      have hAll : a.X ⊆ {e} := by
        intro j hj
        have h₁ : e ≤ j := min'_le _ _ hj
        have h₂ : j ≤ f := le_max' _ _ hj
        exact mem_singleton.mpr (le_antisymm (h.symm ▸ h₂) h₁)
      have := card_le_card hAll
      simp [hX2] at this
    have hPair : a.X = {e,f} :=
      (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨he,singleton_subset_iff.mpr hf⟩) (by rw [hX2,card_pair hNe])).symm
    exact .pair e f hNe hPair (a.exits_cut he) (a.exits_cut hf)
  · exact .empty (not_nonempty_iff_eq_empty.mp hX)

end FrontierInput

section EncodedFamily

variable {G : Graph} (members : Finset (Shore G))

@[expose] def familyRow (i : Fin members.card) : Word :=
  (familyMasks members).get (i.cast (familyMasks_length members).symm)

lemma familyRow_exists (i : Fin members.card) : ∃ F ∈ members, setWord F = familyRow members i :=
  (mem_familyMasks _ _).mp (List.get_mem _ _)

@[expose] def familyMember (i : Fin members.card) : Shore G := Classical.choose (familyRow_exists members i)

lemma familyMember_mem (i : Fin members.card) : familyMember members i ∈ members :=
  (Classical.choose_spec (familyRow_exists members i)).1

lemma familyMember_word (i : Fin members.card) : setWord (familyMember members i) = familyRow members i :=
  (Classical.choose_spec (familyRow_exists members i)).2

lemma familyMember_exists {F : Shore G} (hF : F ∈ members) : ∃ i, familyMember members i = F := by
  have h := (mem_familyMasks members (setWord F)).mpr ⟨F,hF,rfl⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp h
  refine ⟨i.cast (familyMasks_length members),setWord_injective ?_⟩
  rwa [familyMember_word,familyRow,Fin.cast_cast]

lemma familyMember_injective : Function.Injective (familyMember members) := by
  intro i j h
  have hh := congrArg setWord h
  rw [familyMember_word,familyMember_word,familyRow,familyRow] at hh
  have hN : (familyMasks members).Nodup := by
    apply Multiset.coe_nodup.mp
    rw [familyMasks,Multiset.sort_eq]
    exact members.nodup.map setWord_injective
  have hEq := hN.get_inj_iff.mp hh
  exact Fin.ext (congrArg (fun k : Fin (familyMasks members).length => k.val) hEq)

lemma familyRows_word : (List.ofFn fun i => setWord (familyMember members i)) = familyMasks members := by
  apply List.ext_getElem
  · rw [List.length_ofFn,familyMasks_length]
  · intro i hi hj
    simp only [List.getElem_ofFn,familyMember_word,familyRow,List.get_eq_getElem,Fin.val_cast]

end EncodedFamily

lemma owner_exists (a : FrontierInput) (F : Finset (Shore a.G)) (h : Partition a.C F)
    (v : V a.G) (hv : v ∈ a.C) : ∃ i, v ∈ familyMember F i := by
  obtain ⟨S,hs,hvS⟩ := h.owner hv
  obtain ⟨i,rfl⟩ := familyMember_exists F hs
  exact ⟨i,hvS⟩

@[reducible, expose] def FrontierInput.canonicalQuotient (a : FrontierInput) (F : Finset (Shore a.G)) (h : Partition a.C F)
    (hTwo : 2 ≤ F.card) : QuotientData where
  G := a.G
  C := a.C
  X := a.X
  members := F
  part := h
  enough := hTwo
  member := familyMember F
  member_injective := familyMember_injective F
  member_mem := familyMember_mem F
  member_exists := fun _ hF => familyMember_exists F hF
  route v := if hv : v ∈ a.C then Classical.choose (owner_exists a F h v hv) else ⟨0,by omega⟩
  route_mem v hv := by
    rw [dite_eq_left hv]
    exact Classical.choose_spec (owner_exists a F h v hv)
  exits := a.canonicalExits

end WeightedECSS.Frontier
