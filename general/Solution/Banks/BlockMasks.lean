module

public import Solution.Banks.BlockIncidence
public import Solution.Banks.PhysicalSeeds
public import Solution.Machines.MaskMinimum
import Mathlib.Tactic

/-! A bridge or triangle is represented by the least physical label in its block. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

open Bank
variable (G : Graph)

@[expose] def commonNeighbors (A : Edges G) (u v : V G) : Shore G :=
  univ.filter fun w => (G.simpleMask A).Adj u w ∧ (G.simpleMask A).Adj v w

@[expose] def bankBlockMask (A : Edges G) (e : E G) : Shore G :=
  {(G.ends e).1,(G.ends e).2} ∪ G.commonNeighbors A (G.ends e).1 (G.ends e).2

theorem bankBlockMask_ends (A : Edges G) (e : E G) :
    (G.ends e).1 ∈ G.bankBlockMask A e ∧ (G.ends e).2 ∈ G.bankBlockMask A e :=
  ⟨mem_union_left _ (mem_insert_self _ _),mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))⟩

theorem bankBlockMask_eq (A : Edges G) (hShort : NoLongCycles (G.simpleMask A))
    {e : E G} (hLoop : (G.ends e).1 ≠ (G.ends e).2) {S : Shore G}
    (hS : IsBlock (G.simpleMask A) S) (hU : (G.ends e).1 ∈ S) (hV : (G.ends e).2 ∈ S) :
    G.bankBlockMask A e = S := by
  let u := (G.ends e).1
  let v := (G.ends e).2
  have huv := hS.clique hU hV hLoop
  ext w
  rw [bankBlockMask,mem_union,mem_insert,mem_singleton]
  constructor
  · rintro ((rfl | rfl) | he)
    · exact hU
    · exact hV
    · obtain ⟨huw,hvw⟩ := (mem_filter.mp he).2
      have hh : IsBlock (G.simpleMask A) ({u,v,w} : Shore G) :=
        triangle_is_block _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv,huw,hvw⟩)
      have hEq := blocks_eq_of_shared_pair _ hShort hh hS hLoop
        (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hU hV
      exact hEq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  · intro hw
    by_cases h0 : w = u
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : w = v
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _,hS.clique hU hw (fun h => h0 h.symm),
          hS.clique hV hw (fun h => h1 h.symm)⟩)

theorem isBankBlockMask (A : Edges G) (hShort : NoLongCycles (G.simpleMask A))
    {e : E G} (he : e ∈ A) (hLoop : (G.ends e).1 ≠ (G.ends e).2) :
    IsBlock (G.simpleMask A) (G.bankBlockMask A e) := by
  obtain ⟨S,hS,hU,hV⟩ := adjacent_in_block _ (G.simpleMask_label_adj he hLoop)
  rwa [G.bankBlockMask_eq A hShort hLoop hS hU hV]

@[expose] def blockOwnerLabels (A : Edges G) : Edges G :=
  A.filter fun e => firstSelected (G.induceEdges A (G.bankBlockMask A e)) e

theorem blockOwnerLabels_subset (A : Edges G) : G.blockOwnerLabels A ⊆ A :=
  filter_subset _ _

theorem bankBlockMask_owner_unique (A : Edges G) {e f : E G}
    (he : e ∈ G.blockOwnerLabels A) (hf : f ∈ G.blockOwnerLabels A)
    (hEq : G.bankBlockMask A e = G.bankBlockMask A f) : e = f := by
  have h := (mem_filter.mp he).2
  rw [hEq] at h
  have hh := (mem_filter.mp hf).2
  rcases lt_trichotomy e f with hlt | hEq | hgt
  · exact (hh.2 ⟨e,h.1,hlt⟩).elim
  · exact hEq
  · exact (h.2 ⟨f,hh.1,hgt⟩).elim

private theorem bankBlock_has_label (A : Edges G) {S : Shore G} (hS : IsBlock (G.simpleMask A) S) :
    (G.induceEdges A S).Nonempty := by
  have hMore := hS.card_two_or_three
  obtain ⟨u,v,hu,hv,hn⟩ := one_lt_card_iff.mp (by omega : 1 < S.card)
  obtain ⟨_,e,he,hEnds⟩ := hS.clique hu hv hn
  refine ⟨e,mem_filter.mpr ⟨he,?_⟩⟩
  rcases (G.simpleMask_ends_iff _ _ _).mp hEnds with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · exact ⟨h0.symm ▸ hu,h1.symm ▸ hv⟩
  · exact ⟨h0.symm ▸ hv,h1.symm ▸ hu⟩

theorem bankBlock_has_owner (A : Edges G) (hShort : NoLongCycles (G.simpleMask A))
    (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) {S : Shore G} (hS : IsBlock (G.simpleMask A) S) :
    ∃ e ∈ G.blockOwnerLabels A, G.bankBlockMask A e = S := by
  let B := G.induceEdges A S
  let hB := G.bankBlock_has_label A hS
  let e := B.min' hB
  have he : e ∈ B := B.min'_mem hB
  obtain ⟨heA,hU,hV⟩ := mem_filter.mp he
  have hEq := G.bankBlockMask_eq A hShort (hLoop e heA) hS hU hV
  refine ⟨e,mem_filter.mpr ⟨heA,?_⟩,hEq⟩
  rw [hEq]
  exact ⟨he,fun ⟨f,hf,hlt⟩ => (not_lt_of_ge (B.min'_le f hf)) hlt⟩

@[expose] def bankBlockOwnersEquiv (A : Edges G) (hShort : NoLongCycles (G.simpleMask A))
    (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) :
    ↥(G.blockOwnerLabels A) ≃ Block (G.simpleMask A) :=
  Equiv.ofBijective
    (fun e => ⟨G.bankBlockMask A e.val,G.isBankBlockMask A hShort
      (G.blockOwnerLabels_subset A e.property) (hLoop e.val (G.blockOwnerLabels_subset A e.property))⟩)
    ⟨fun e f h => Subtype.ext (G.bankBlockMask_owner_unique A e.property f.property (congrArg Subtype.val h)),
      fun S => by
        obtain ⟨e,he,h⟩ := G.bankBlock_has_owner A hShort hLoop S.property
        exact ⟨⟨e,he⟩,Subtype.ext h⟩⟩

end WeightedECSS.Graph
