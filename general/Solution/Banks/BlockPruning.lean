module

public import Solution.Banks.BlockIncidence
public import Solution.Banks.ForestDegrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Remove blocks at the ends and branches of the incidence forest. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

variable {V : Type} (G : SimpleGraph V)

@[expose] def Articulation (v : V) : Prop :=
  ∃ S T : Block G, S ≠ T ∧ v ∈ S.val ∧ v ∈ T.val

@[expose] def blockSpine : SimpleGraph (V ⊕ Block G) where
  Adj u v := match u,v with
    | .inl a,.inr S => a ∈ S.val ∧ Articulation G a
    | .inr S,.inl a => a ∈ S.val ∧ Articulation G a
    | _,_ => False
  symm := ⟨by intro u v; cases u <;> cases v <;> exact id⟩
  loopless := ⟨by intro u; cases u <;> exact id⟩

theorem blockSpine_acyclic (hG : NoLongCycles G) : (blockSpine G).IsAcyclic := by
  apply (block_incidence_acyclic G hG).anti
  intro u v h
  cases u <;> cases v <;> first | exact h.1 | exact h.elim

section Finite

variable [Fintype V]

local instance : DecidableRel (blockSpine G).Adj := fun _ _ => Classical.propDecidable _

@[expose] def leafBlocks : Finset (Block G) :=
  univ.filter fun S => (blockSpine G).degree (Sum.inr S) ≤ 1

@[expose] def removedBlocks : Finset (Block G) :=
  univ.filter fun S => (blockSpine G).degree (Sum.inr S) ≠ 2 ∨
    ∃ v, (blockSpine G).Adj (Sum.inl v) (Sum.inr S) ∧ 3 ≤ (blockSpine G).degree (Sum.inl v)

theorem blockSpine_degree_of_articulation {v : V} (hv : Articulation G v) :
    2 ≤ (blockSpine G).degree (Sum.inl v) := by
  classical
  obtain ⟨S,T,hne,hS,hT⟩ := hv
  have hh : ({Sum.inr S,Sum.inr T} : Finset (V ⊕ Block G)) ⊆ (blockSpine G).neighborFinset (Sum.inl v) :=
    insert_subset (((blockSpine G).mem_neighborFinset _ _).mpr ⟨hS,⟨S,T,hne,hS,hT⟩⟩)
      (singleton_subset_iff.mpr (((blockSpine G).mem_neighborFinset _ _).mpr ⟨hT,⟨S,T,hne,hS,hT⟩⟩))
  have he := card_le_card hh
  have hne' : Sum.inr S ∉ ({Sum.inr T} : Finset (V ⊕ Block G)) := by
    simpa only [mem_singleton,Sum.inr.injEq] using hne
  simpa only [SimpleGraph.card_neighborFinset_eq_degree,card_insert_of_notMem hne',card_singleton] using he

theorem blockSpine_degree_of_private {v : V} (hv : ¬ Articulation G v) :
    (blockSpine G).degree (Sum.inl v) = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨u,hu⟩ := ((blockSpine G).degree_pos_iff_exists_adj _).mp h
  cases u with
  | inl u => exact hu.elim
  | inr S => exact hv hu.2

theorem blockSpine_right_degree {S : Block G} :
    (blockSpine G).degree (Sum.inr S) = (S.val.filter (Articulation G)).card := by
  let l : V ↪ V ⊕ Block G := ⟨Sum.inl,Sum.inl_injective⟩
  have h : (blockSpine G).neighborFinset (Sum.inr S) = (S.val.filter (Articulation G)).map l := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x <;> simp [l,blockSpine]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,h,card_map]

private theorem branches_charged_to_blocks (hG : NoLongCycles G) :
    (∑ z ∈ univ with 3 ≤ (blockSpine G).degree z, (blockSpine G).degree z) ≤ 3*(leafBlocks G).card := by
  let l : Block G ↪ V ⊕ Block G := ⟨Sum.inr,Sum.inr_injective⟩
  have h := forest_branch_degree (blockSpine G) (blockSpine_acyclic G hG)
  have he : (univ.filter fun z => (blockSpine G).degree z = 1) ⊆ (leafBlocks G).map l := by
    intro z hz
    have hd := (mem_filter.mp hz).2
    cases z with
    | inl v =>
      by_cases hv : Articulation G v
      · have hh := blockSpine_degree_of_articulation G hv
        omega
      · have hh := blockSpine_degree_of_private G hv
        omega
    | inr S => exact mem_map.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,hd.le⟩,rfl⟩
  have hCard := card_le_card he
  rw [card_map] at hCard
  exact h.trans (Nat.mul_le_mul_left _ hCard)

theorem removed_block_count (hG : NoLongCycles G) :
    (removedBlocks G).card ≤ 5*(leafBlocks G).card := by
  classical
  let b : Block G ↪ V ⊕ Block G := ⟨Sum.inr,Sum.inr_injective⟩
  let T : Finset (V ⊕ Block G) := univ.filter fun z => 3 ≤ (blockSpine G).degree z
  let B : Finset (V ⊕ Block G) := (leafBlocks G).map b
  let M := (removedBlocks G).map b
  let N := T.biUnion fun v => (blockSpine G).neighborFinset v
  let C := T.filter fun z => z.isRight
  have hSub : M ⊆ (B ∪ C) ∪ N := by
    intro z hz
    obtain ⟨S,hS,rfl⟩ := mem_map.mp hz
    rcases (mem_filter.mp hS).2 with hd | ⟨v,hv,hvD⟩
    · by_cases hs : (blockSpine G).degree (Sum.inr S) ≤ 1
      · exact mem_union_left _ (mem_union_left _ (mem_map.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩))
      · have hThree : 3 ≤ (blockSpine G).degree (Sum.inr S) := by omega
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hThree⟩,rfl⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨Sum.inl v,mem_filter.mpr ⟨mem_univ _,hvD⟩,
        ((blockSpine G).mem_neighborFinset _ _).mpr hv⟩)
  have hSum : (∑ v ∈ T, (blockSpine G).degree v) ≤ 3*(leafBlocks G).card := branches_charged_to_blocks G hG
  have hN : N.card ≤ ∑ v ∈ T, (blockSpine G).degree v := by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using (card_biUnion_le : N.card ≤ ∑ v ∈ T, _)
  have hC : 3*C.card ≤ ∑ v ∈ T, (blockSpine G).degree v := by
    have hh : (∑ _ ∈ C, (3 : ℕ)) ≤ ∑ v ∈ C, (blockSpine G).degree v :=
      sum_le_sum (fun _ hv => (mem_filter.mp (mem_filter.mp hv).1).2)
    rw [sum_const,nsmul_eq_mul,Nat.mul_comm] at hh
    exact hh.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  have hM := (card_le_card hSub).trans (card_union_le _ _)
  have hBC := card_union_le B C
  have hB : B.card = (leafBlocks G).card := card_map _
  have hCount : M.card = (removedBlocks G).card := card_map _
  omega

end Finite

end WeightedECSS.Bank
