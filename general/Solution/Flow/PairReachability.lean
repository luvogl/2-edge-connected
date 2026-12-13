module

public import Solution.Flow.RootedPair
import Solution.Graph.Connectivity

/-! Test whether a partial pair can be extended using directed reachability and single-arc deletions. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace WeightedECSS

private theorem inflationary_finset_iteration_fixed {V : Type*} [Fintype V] [DecidableEq V]
    (step : Finset V → Finset V) (hstep : ∀ A, A ⊆ step A)
    (fuel : ℕ) (A : Finset V) (hfuel : Fintype.card V ≤ A.card + fuel) :
    step (step^[fuel] A) = step^[fuel] A := by
  induction fuel generalizing A with
  | zero =>
    change step A = A
    exact (eq_of_subset_of_card_le (hstep A) ((card_le_univ _).trans (by simpa using hfuel))).symm
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    by_cases he : step A = A
    · have hiter (k : ℕ) : step^[k] A = A := by
        induction k with
        | zero => rfl
        | succ k ih => simpa only [Function.iterate_succ_apply, he] using ih
      rw [he, hiter, he]
    · have hstrict := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hstep A, Ne.symm he⟩)
      exact ih _ (by omega)

@[expose] def Graph.growDirected (G : Graph) (D : Arcs G) (A : Shore G) : Shore G :=
  A ∪ ((D.filter fun a => (G.arcEnds a).1 ∈ A).image fun a => (G.arcEnds a).2)

@[expose] def Graph.directedReach (G : Graph) (D : Arcs G) (A : Shore G) : Shore G :=
  (G.growDirected D)^[G.n] A

private lemma directedReach_seed (G : Graph) (D : Arcs G) (A : Shore G) : A ⊆ G.directedReach D A := by
  have h (k : ℕ) : A ⊆ (G.growDirected D)^[k] A := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans subset_union_left
  exact h G.n

private lemma directedReach_closed (G : Graph) (D : Arcs G) (A : Shore G) (a : Arc G)
    (hD : a ∈ D) (ht : (G.arcEnds a).1 ∈ G.directedReach D A) :
    (G.arcEnds a).2 ∈ G.directedReach D A := by
  have hFix : G.growDirected D (G.directedReach D A) = G.directedReach D A :=
    inflationary_finset_iteration_fixed (G.growDirected D) (fun _ => subset_union_left) G.n A (by simp)
  rw [← hFix]
  exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hD,ht⟩))

lemma Graph.directedReach_all_iff (G : Graph) (D : Arcs G) (A : Shore G) :
    G.directedReach D A = univ ↔
      ∀ U : Shore G, U.Nonempty → Disjoint A U → (enteringArcs G D U).Nonempty := by
  constructor
  · intro hAll U hU hDis
    by_contra hEmpty
    have hSep (k : ℕ) : Disjoint ((G.growDirected D)^[k] A) U := by
      induction k with
      | zero => exact hDis
      | succ k ih =>
        rw [Function.iterate_succ_apply',Graph.growDirected,disjoint_union_left]
        refine ⟨ih,disjoint_left.mpr ?_⟩
        intro v hv hvU
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
        obtain ⟨haD,haT⟩ := mem_filter.mp ha
        exact hEmpty ⟨a,(mem_enteringArcs G D U a).mpr ⟨haD,fun h => disjoint_left.mp ih haT h,hvU⟩⟩
    have h := hSep G.n
    change Disjoint (G.directedReach D A) U at h
    obtain ⟨v,hv⟩ := hU
    exact disjoint_left.mp h (hAll.symm ▸ mem_univ v) hv
  · intro h
    by_contra hn
    let B := G.directedReach D A
    let U := univ \ B
    have hU : U.Nonempty := sdiff_nonempty.mpr (fun he => hn (Subset.antisymm (subset_univ _) he))
    have hDis : Disjoint A U := disjoint_left.mpr fun a ha hu =>
      (mem_sdiff.mp hu).2 (directedReach_seed G D A ha)
    obtain ⟨a,ha⟩ := h U hU hDis
    obtain ⟨haD,ht,hh⟩ := (mem_enteringArcs G D U a).mp ha
    have ht' : (G.arcEnds a).1 ∈ B := by simpa [U] using ht
    exact (mem_sdiff.mp hh).2 (directedReach_closed G D A a haD ht')

lemma enteringArcs_erase (G : Graph) (D : Arcs G) (U : Shore G) (a : Arc G) :
    enteringArcs G (D.erase a) U = (enteringArcs G D U).erase a := by
  ext b
  simp only [mem_enteringArcs,mem_erase]
  tauto

lemma Graph.canExtend_iff_reach (G : Graph) (D : Arcs G) (R S : Shore G) :
    CanExtendRootedPair G D R S ↔
      G.directedReach D R = univ ∧ G.directedReach D S = univ ∧
        ∀ a : Arc G, G.directedReach (D.erase a) (R ∪ S) = univ := by
  constructor
  · intro h
    rw [G.directedReach_all_iff,G.directedReach_all_iff]
    refine ⟨?_,?_,?_⟩
    · intro U hU hd
      have hCut := h U hU
      simp only [missedTree,ite_eq_left hd] at hCut
      exact card_pos.mp (by omega)
    · intro U hU hd
      have hCut := h U hU
      simp only [missedTree,ite_eq_left hd] at hCut
      exact card_pos.mp (by omega)
    · intro a
      rw [G.directedReach_all_iff]
      intro U hU hd
      obtain ⟨hR,hS⟩ := disjoint_union_left.mp hd
      have hCut := h U hU
      simp only [missedTree,ite_eq_left hR,ite_eq_left hS] at hCut
      rw [enteringArcs_erase]
      by_cases ha : a ∈ enteringArcs G D U
      · rw [← card_pos,card_erase_of_mem ha]
        omega
      · rw [erase_eq_of_notMem ha]
        exact card_pos.mp (by omega)
  · rintro ⟨hR,hS,hBoth⟩ U hU
    have hR' := (G.directedReach_all_iff D R).mp hR U hU
    have hS' := (G.directedReach_all_iff D S).mp hS U hU
    by_cases hr : Disjoint R U <;> by_cases hs : Disjoint S U
    · have hDis := disjoint_union_left.mpr ⟨hr,hs⟩
      obtain ⟨a,ha⟩ := hR' hr
      have h := ((G.directedReach_all_iff (D.erase a) (R ∪ S)).mp (hBoth a) U hU hDis).card_pos
      rw [enteringArcs_erase,card_erase_of_mem ha] at h
      simp only [missedTree,ite_eq_left hr,ite_eq_left hs]
      omega
    · simpa only [missedTree,ite_eq_left hr,ite_eq_right hs,Nat.add_zero] using Nat.succ_le_of_lt (hR' hr).card_pos
    · simpa only [missedTree,ite_eq_left hs,ite_eq_right hr,Nat.zero_add] using Nat.succ_le_of_lt (hS' hs).card_pos
    · simp only [missedTree,ite_eq_right hr,ite_eq_right hs,Nat.zero_add,Nat.zero_le]

end WeightedECSS
