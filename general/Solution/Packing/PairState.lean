module

public import Solution.Flow.PairExtensionCheck
import all Solution.Flow.RootedPair

/-! Invariants of the deterministic greedy extension of two rooted trees. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace WeightedECSS

abbrev Pair (G : Graph) := Arcs G × Arcs G

@[expose] def Graph.packedPair (G : Graph) (r : V G) (P : Pair G) : Prop :=
  G.outTree r P.1 ∧ G.outTree r P.2 ∧ Disjoint P.1 P.2

@[expose] def Graph.packedUnionWord (G : Graph) (P : Pair G) : Word :=
  G.arcsWord (P.1 ∪ P.2)

structure PairState (G : Graph) where
  remaining : Arcs G
  firstShore : Shore G
  secondShore : Shore G
  firstTree : Arcs G
  secondTree : Arcs G

namespace PairState

variable {G : Graph}

@[expose] def initial (r : V G) (D : Arcs G) : PairState G := ⟨D,{r},{r},∅,∅⟩

@[expose] def word (q : PairState G) : Word :=
  frameWord (G.arcsWord q.remaining) (frameWord (setWord q.firstShore) (frameWord (setWord q.secondShore)
    (frameWord (G.arcsWord q.firstTree) (G.arcsWord q.secondTree))))

@[expose] def growFirst (q : PairState G) (a : Arc G) : PairState G :=
  ⟨q.remaining.erase a,insert (G.arcEnds a).2 q.firstShore,q.secondShore,insert a q.firstTree,q.secondTree⟩

@[expose] def swap (q : PairState G) : PairState G :=
  ⟨q.remaining,q.secondShore,q.firstShore,q.secondTree,q.firstTree⟩

@[simp] lemma swap_swap (q : PairState G) : q.swap.swap = q := by cases q; rfl

@[expose] def canGrowFirst (q : PairState G) (a : Arc G) : Prop :=
  a ∈ q.remaining ∧ (G.arcEnds a).1 ∈ q.firstShore ∧ (G.arcEnds a).2 ∉ q.firstShore ∧
    CanExtendRootedPair G (q.growFirst a).remaining (q.growFirst a).firstShore (q.growFirst a).secondShore

def valid (q : PairState G) (r : V G) (D : Arcs G) : Prop :=
  PartialOutTree G r q.firstShore q.firstTree ∧ PartialOutTree G r q.secondShore q.secondTree ∧
    Disjoint q.firstTree q.secondTree ∧ Disjoint q.remaining q.firstTree ∧ Disjoint q.remaining q.secondTree ∧
    (q.firstTree ∪ q.secondTree) ∪ q.remaining ⊆ D ∧ CanExtendRootedPair G q.remaining q.firstShore q.secondShore

lemma initial_valid (r : V G) (D : Arcs G)
    (hD : ∀ U : Shore G, U.Nonempty → r ∉ U → 2 ≤ (enteringArcs G D U).card) :
    (initial r D).valid r D := by
  have hT : PartialOutTree G r {r} ∅ := by
    refine ⟨mem_singleton_self _,by simp,?_⟩
    intro U hU hr
    obtain ⟨v,hv⟩ := hU
    simp only [mem_inter,mem_singleton] at hv
    exact (hr (hv.2 ▸ hv.1)).elim
  have hCan : CanExtendRootedPair G D {r} {r} := by
    intro U hU
    by_cases hr : r ∈ U
    · simp [missedTree,hr]
    · simpa only [missedTree,disjoint_singleton_left,ite_eq_left hr] using hD U hU hr
  exact ⟨hT,hT,by simp [initial],by simp [initial],by simp [initial],by simp [initial],hCan⟩

lemma exists_growFirst (q : PairState G) (r : V G) (D : Arcs G) (hq : q.valid r D) (hr : q.firstShore ≠ univ) :
    ∃ a, q.canGrowFirst a :=
  extend_rooted_pair G q.remaining q.firstShore q.secondShore ⟨r,hq.1.1⟩ ⟨r,hq.2.1.1⟩ hr hq.2.2.2.2.2.2

lemma growFirst_valid (q : PairState G) (r : V G) (D : Arcs G) (hq : q.valid r D) (a : Arc G)
    (ha : q.canGrowFirst a) :
    (q.growFirst a).valid r D := by
  obtain ⟨hT,hS,hDis,hD1,hD2,hSub,_⟩ := hq
  obtain ⟨haD,haTail,haHead,hCan⟩ := ha
  have hnot1 : a ∉ q.firstTree := fun h => disjoint_left.mp hD1 haD h
  have hnot2 : a ∉ q.secondTree := fun h => disjoint_left.mp hD2 haD h
  refine ⟨partialOutTree_insert G r q.firstShore q.firstTree hT a hnot1 haTail haHead,hS,?_,?_,?_,?_,hCan⟩
  · simpa only [growFirst,disjoint_insert_left] using And.intro hnot2 hDis
  · rw [growFirst,disjoint_left]
    intro b hb hs
    rcases mem_insert.mp hs with rfl | hv
    · exact (mem_erase.mp hb).1 rfl
    · exact disjoint_left.mp hD1 (mem_erase.mp hb).2 hv
  · exact hD2.mono_left (erase_subset _ _)
  · apply Subset.trans _ hSub
    intro b hb
    simp only [growFirst,mem_union,mem_insert,mem_erase] at hb ⊢
    rcases hb with ((rfl | h) | h) | h
    · exact Or.inr haD
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h.2

lemma swap_valid (q : PairState G) (r : V G) (D : Arcs G) (hq : q.valid r D) : q.swap.valid r D := by
  obtain ⟨hT,hS,hDis,hD1,hD2,hSub,hCan⟩ := hq
  refine ⟨hS,hT,hDis.symm,hD2,hD1,?_,?_⟩
  · simpa only [swap,union_comm q.secondTree q.firstTree] using hSub
  · intro U hU
    simpa only [swap,add_comm (missedTree G q.secondShore U)] using hCan U hU

@[expose] def deficit (q : PairState G) : ℕ := (G.n-q.firstShore.card)+(G.n-q.secondShore.card)

lemma deficit_swap (q : PairState G) : q.swap.deficit = q.deficit := by simp only [deficit,swap,add_comm]

lemma deficit_growFirst (q : PairState G) (a : Arc G) (ha : q.canGrowFirst a) :
    (q.growFirst a).deficit+1 = q.deficit := by
  have h := card_le_univ (insert (G.arcEnds a).2 q.firstShore)
  simp only [Fintype.card_fin,card_insert_of_notMem ha.2.2.1] at h
  simp only [deficit,growFirst,card_insert_of_notMem ha.2.2.1]
  omega

lemma deficit_eq_zero_iff (q : PairState G) : q.deficit = 0 ↔ q.firstShore = univ ∧ q.secondShore = univ := by
  have h₁ : q.firstShore.card ≤ G.n := by simpa only [Fintype.card_fin] using card_le_univ q.firstShore
  have h₂ : q.secondShore.card ≤ G.n := by simpa only [Fintype.card_fin] using card_le_univ q.secondShore
  constructor
  · intro h
    change (G.n-q.firstShore.card)+(G.n-q.secondShore.card) = 0 at h
    exact ⟨eq_of_subset_of_card_le (subset_univ _) (by simp only [card_univ,Fintype.card_fin]; omega),
      eq_of_subset_of_card_le (subset_univ _) (by simp only [card_univ,Fintype.card_fin]; omega)⟩
  · rintro ⟨h,h'⟩
    simp only [deficit,h,h',card_univ,Fintype.card_fin,Nat.sub_self,add_zero]

lemma packed_of_complete (q : PairState G) (r : V G) (D : Arcs G) (hq : q.valid r D) (h : q.deficit = 0) :
    G.packedPair r (q.firstTree,q.secondTree) ∧ q.firstTree ∪ q.secondTree ⊆ D := by
  obtain ⟨hR,hS⟩ := q.deficit_eq_zero_iff.mp h
  obtain ⟨hT,hU,hDis,_,_,hSub,_⟩ := hq
  rw [hR] at hT
  rw [hS] at hU
  exact ⟨⟨partialOutTree_complete G r q.firstTree hT,partialOutTree_complete G r q.secondTree hU,hDis⟩,
    subset_union_left.trans hSub⟩

end PairState
end WeightedECSS
