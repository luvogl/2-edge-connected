module

public import Solution.Frontier.DeficientOrder
import Mathlib.Tactic

/-! Orient an antichain of deficient members by its largest shore. The
cardinalities of the oriented left shores then order every bypass demand. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

structure DemandFamily (G : Graph) (u : Point G) (C : Shore G) (ι : Type) where
  member : ι → Shore G
  split : (i : ι) → DeficientSplit G u C (member i)
  nonempty : ∀ i, (member i).Nonempty
  inside : ∀ i, member i ⊆ C
  disjoint : ∀ {i j}, i ≠ j → Disjoint (member i) (member j)
  border : ∀ i, borderMass G u (member i) ≤ 201/100
  cluster_border : borderMass G u C ≤ 201/100
  nonneg : ∀ e, 0 ≤ u e
  cut_lower : ∀ S, G.proper S → 196/100 ≤ borderMass G u S

namespace DemandFamily

variable {G : Graph} {u : Point G} {C : Shore G} {ι : Type} (a : DemandFamily G u C ι)

@[expose] def choice (i : ι) (flip : Bool) : DeficientSplit G u C (a.member i) :=
  if flip then (a.split i).swap else a.split i

@[expose] def orient (pivot : ι) (flip : Bool) (i : ι) : DeficientSplit G u C (a.member i) :=
  if i = pivot then a.choice i flip
  else if a.member pivot ⊆ (a.split i).left then a.split i else (a.split i).swap

lemma pivot_left_everywhere {pivot i : ι} (h : i ≠ pivot) (flip : Bool) :
    a.member pivot ⊆ (a.orient pivot flip i).left := by
  by_cases hl : a.member pivot ⊆ (a.split i).left
  · simpa only [orient,ite_eq_right h,ite_eq_left hl] using hl
  · have hr := (a.split i).no_straddle (a.inside pivot) (a.disjoint h.symm) a.cut_lower
      (Or.inr (a.border pivot)) a.nonneg
    simpa only [orient,ite_eq_right h,ite_eq_right hl,DeficientSplit.swap] using hr.resolve_left hl

lemma pivot_right_contains {pivot i : ι} (h : i ≠ pivot) (flip : Bool)
    (hMax : ∀ j b, (a.choice j b).right.card ≤ (a.choice pivot flip).right.card) :
    a.member i ⊆ (a.orient pivot flip pivot).right := by
  let p := a.choice pivot flip
  change a.member i ⊆ (a.orient pivot flip pivot).right
  rw [orient,ite_eq_left rfl]
  have hSides := p.no_straddle (a.inside i) (a.disjoint h) a.cut_lower (Or.inr (a.border i)) a.nonneg
  refine hSides.resolve_left fun hl => ?_
  have hPivot := a.pivot_left_everywhere h flip
  have hlt := (p.swap.ordered_shores (a.orient pivot flip i) (a.inside pivot) (a.inside i) hl hPivot
    (a.nonempty pivot) (a.nonempty i) a.nonneg a.cut_lower a.cluster_border (a.border pivot)).1
  have hBig : p.right.card < (a.orient pivot flip i).left.card := card_lt_card hlt
  by_cases hStopped : a.member pivot ⊆ (a.split i).left
  · have hn := hMax i true
    simp only [choice,ite_true,DeficientSplit.swap] at hn
    simp only [orient,ite_eq_right h,ite_eq_left hStopped] at hBig
    exact (not_lt_of_ge hn) hBig
  · have hn := hMax i false
    simp only [choice,Bool.false_eq_true,ite_false] at hn
    simp only [orient,ite_eq_right h,ite_eq_right hStopped,DeficientSplit.swap] at hBig
    exact (not_lt_of_ge hn) hBig

private lemma exterior_three (hu : ∀ e, 0 ≤ u e) {A B D : Shore G} (hA : A ⊆ C) (hB : B ⊆ C) (hD : D ⊆ C)
    (hAB : Disjoint A B) (hAD : Disjoint A D) (hBD : Disjoint B D) :
    crossingMass G u A (univ \ C) + crossingMass G u B (univ \ C) + crossingMass G u D (univ \ C) ≤
      borderMass G u C := by
  have hDis (X : Shore G) (h : X ⊆ C) : Disjoint X (univ \ C) :=
    disjoint_left.mpr fun _ hX hO => (mem_sdiff.mp hO).2 (h hX)
  rw [← crossingMass_union G u hAB (hDis A hA),
    ← crossingMass_union G u (disjoint_union_left.mpr ⟨hAD,hBD⟩) (hDis (A ∪ B) (union_subset hA hB)),
    borderMass_as_crossing]
  exact crossingMass_mono hu (union_subset (union_subset hA hB) hD) Subset.rfl

theorem oriented_positions (pivot : ι) (flip : Bool)
    (hMax : ∀ j b, (a.choice j b).right.card ≤ (a.choice pivot flip).right.card)
    {i j : ι} (hij : i ≠ j) :
    (a.member i ⊆ (a.orient pivot flip j).left ∧ a.member j ⊆ (a.orient pivot flip i).right) ∨
    (a.member j ⊆ (a.orient pivot flip i).left ∧ a.member i ⊆ (a.orient pivot flip j).right) := by
  by_cases hi : i = pivot
  · subst i
    exact Or.inl ⟨a.pivot_left_everywhere hij.symm flip,a.pivot_right_contains hij.symm flip hMax⟩
  by_cases hj : j = pivot
  · subst j
    exact Or.inr ⟨a.pivot_left_everywhere hij flip,a.pivot_right_contains hij flip hMax⟩
  let p := a.orient pivot flip pivot
  let A := a.orient pivot flip i
  let B := a.orient pivot flip j
  have hAP := a.pivot_left_everywhere hi flip
  have hBP := a.pivot_left_everywhere hj flip
  have hPA := a.pivot_right_contains hi flip hMax
  have hPB := a.pivot_right_contains hj flip hMax
  have hPA' := p.opposite_shores_disjoint A (a.inside pivot) (a.inside i) hPA hAP a.nonneg
    a.cut_lower a.cluster_border (a.border pivot)
  have hPB' := p.opposite_shores_disjoint B (a.inside pivot) (a.inside j) hPB hBP a.nonneg
    a.cut_lower a.cluster_border (a.border pivot)
  have hIa := B.no_straddle (a.inside i) (a.disjoint hij) a.cut_lower (Or.inr (a.border i)) a.nonneg
  have hJb := A.no_straddle (a.inside j) (a.disjoint hij.symm) a.cut_lower (Or.inr (a.border j)) a.nonneg
  rcases hIa with hIL | hIR <;> rcases hJb with hJL | hJR
  · have hDis := A.swap.opposite_shores_disjoint B (a.inside i) (a.inside j) hJL hIL a.nonneg
      a.cut_lower a.cluster_border (a.border i)
    have ht := exterior_three a.nonneg p.left_in_cluster A.right_in_cluster B.right_in_cluster hPA' hPB'
      (show Disjoint A.right B.right from hDis)
    have h₁ := p.left_exterior_lower (a.inside pivot) a.cut_lower (a.border pivot)
    have h₂ : (85/100:ℝ) ≤ crossingMass G u A.right (univ \ C) :=
      A.swap.left_exterior_lower (a.inside i) a.cut_lower (a.border i)
    have h₃ : (85/100:ℝ) ≤ crossingMass G u B.right (univ \ C) :=
      B.swap.left_exterior_lower (a.inside j) a.cut_lower (a.border j)
    exact (by linarith only [ht,h₁,h₂,h₃,a.cluster_border] : False).elim
  · exact Or.inl ⟨hIL,hJR⟩
  · exact Or.inr ⟨hJL,hIR⟩
  · have hd := A.opposite_shores_disjoint B.swap (a.inside i) (a.inside j) hJR hIR a.nonneg
      a.cut_lower a.cluster_border (a.border i)
    obtain ⟨v,hv⟩ := a.nonempty pivot
    exact (disjoint_left.mp (show Disjoint A.left B.left from hd) (hAP hv) (hBP hv)).elim

theorem rank_order (pivot : ι) (flip : Bool)
    (hMax : ∀ j b, (a.choice j b).right.card ≤ (a.choice pivot flip).right.card)
    {i j : ι} (hlt : (a.orient pivot flip i).left.card < (a.orient pivot flip j).left.card) :
    a.member i ⊆ (a.orient pivot flip j).left ∧ a.member j ⊆ (a.orient pivot flip i).right ∧
      (a.orient pivot flip i).left ⊂ (a.orient pivot flip j).left ∧
      (a.orient pivot flip j).right ⊂ (a.orient pivot flip i).right := by
  have hn : i ≠ j := fun h =>
    hlt.ne (congrArg (fun x => (a.orient pivot flip x).left.card) h)
  let A := a.orient pivot flip i
  let B := a.orient pivot flip j
  rcases a.oriented_positions pivot flip hMax hn with ⟨hi,hj⟩ | ⟨hj,hi⟩
  · obtain ⟨hL,hR⟩ := A.ordered_shores B (a.inside i) (a.inside j) hj hi (a.nonempty i) (a.nonempty j)
      a.nonneg a.cut_lower a.cluster_border (a.border i)
    exact ⟨hi,hj,hL,hR⟩
  · have he := (B.ordered_shores A (a.inside j) (a.inside i) hi hj (a.nonempty j) (a.nonempty i)
      a.nonneg a.cut_lower a.cluster_border (a.border j)).1
    exact (hlt.asymm (card_lt_card he)).elim

lemma rank_injective (pivot : ι) (flip : Bool)
    (hMax : ∀ j b, (a.choice j b).right.card ≤ (a.choice pivot flip).right.card) :
    Function.Injective (fun i => (a.orient pivot flip i).left.card) := by
  intro i j h
  by_contra hn
  let A := a.orient pivot flip i
  let B := a.orient pivot flip j
  rcases a.oriented_positions pivot flip hMax hn with ⟨hi,hj⟩ | ⟨hj,hi⟩
  · have hl := (A.ordered_shores B (a.inside i) (a.inside j) hj hi (a.nonempty i) (a.nonempty j)
      a.nonneg a.cut_lower a.cluster_border (a.border i)).1
    exact (card_lt_card hl).ne h
  · have hl := (B.ordered_shores A (a.inside j) (a.inside i) hi hj (a.nonempty j) (a.nonempty i)
      a.nonneg a.cut_lower a.cluster_border (a.border j)).1
    exact (card_lt_card hl).ne h.symm

theorem consecutive_bypass (pivot : ι) (flip : Bool)
    (hMax : ∀ j b, (a.choice j b).right.card ≤ (a.choice pivot flip).right.card)
    {i j k : ι} (hij : (a.orient pivot flip i).left.card < (a.orient pivot flip j).left.card)
    (hjk : (a.orient pivot flip j).left.card < (a.orient pivot flip k).left.card)
    {e : E G}
    (hi : e ∈ linksBetween G (a.orient pivot flip i).left (a.orient pivot flip i).right)
    (hk : e ∈ linksBetween G (a.orient pivot flip k).left (a.orient pivot flip k).right) :
    e ∈ linksBetween G (a.orient pivot flip j).left (a.orient pivot flip j).right := by
  let B := a.orient pivot flip j
  have hL : (a.orient pivot flip i).left ⊆ B.left := (a.rank_order pivot flip hMax hij).2.2.1.le
  have hR : (a.orient pivot flip k).right ⊆ B.right := (a.rank_order pivot flip hMax hjk).2.2.2.le
  rcases mem_linksBetween.mp hi with h₁ | h₁ <;> rcases mem_linksBetween.mp hk with h₂ | h₂
  · exact mem_linksBetween.mpr (Or.inl ⟨hL h₁.1,hR h₂.2⟩)
  · exact (disjoint_left.mp B.disjoint (hL h₁.1) (hR h₂.2)).elim
  · exact (disjoint_left.mp B.disjoint (hL h₁.1) (hR h₂.2)).elim
  · exact mem_linksBetween.mpr (Or.inr ⟨hL h₁.1,hR h₂.2⟩)

end DemandFamily
end WeightedECSS.Frontier
