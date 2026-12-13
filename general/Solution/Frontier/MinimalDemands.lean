module

public import Solution.Frontier.DemandOrdering
public import Solution.Frontier.LaminarLeafOrder
import Mathlib.Tactic

/-! Order the minimal deficient candidates of a laminar hierarchy. Every
eligible node contains a block of representatives. A selected deficient
ancestor inherits the orientation from any representative it contains. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

structure CandidateDemands (G : Graph) (u : Point G) (C : Shore G) where
  columns : Finset (Shore G)
  tested : Finset (Shore G)
  tested_columns : tested ⊆ columns
  split : (F : Shore G) → F ∈ tested → DeficientSplit G u C F
  nonempty : ∀ F ∈ columns, F.Nonempty
  inside : ∀ F ∈ columns, F ⊆ C
  laminar : ∀ F ∈ columns, ∀ D ∈ columns, Disjoint F D ∨ F ⊆ D ∨ D ⊆ F
  column_bound : ∀ F ∈ columns, F.card = 1 ∨ borderMass G u F ≤ 201/100
  tested_bound : ∀ F ∈ tested, borderMass G u F ≤ 201/100
  lightly_exposed : ∀ F ∈ tested, ∀ D ∈ tested, D ⊂ F → crossingMass G u F (univ \ C) < 8/10
  cluster_border : borderMass G u C ≤ 201/100
  nonneg : ∀ e, 0 ≤ u e
  cut_lower : ∀ S, G.proper S → 196/100 ≤ borderMass G u S

namespace CandidateDemands

variable {G : Graph} {u : Point G} {C : Shore G} (A : CandidateDemands G u C)

@[expose] def minima : Finset (Shore G) := A.tested.filter (fun F => ¬ ∃ D ∈ A.tested, D ⊂ F)
abbrev Rep := {F // F ∈ A.minima}

lemma tested_of_minimal (r : A.Rep) : r.val ∈ A.tested := (mem_filter.mp r.property).1

lemma descendant_rep {F : Shore G} (hF : F ∈ A.tested) : ∃ r : A.Rep, r.val ⊆ F := by
  let subs := A.tested.filter (· ⊆ F)
  have hn : subs.Nonempty := ⟨F,mem_filter.mpr ⟨hF,Subset.rfl⟩⟩
  obtain ⟨D,hD,hMin⟩ := subs.exists_min_image Finset.card hn
  obtain ⟨hDT,hDF⟩ := mem_filter.mp hD
  have hm : D ∈ A.minima := mem_filter.mpr ⟨hDT,fun ⟨E,hE,hED⟩ =>
    (card_lt_card hED).not_ge (hMin E (mem_filter.mpr ⟨hE,hED.le.trans hDF⟩))⟩
  exact ⟨⟨D,hm⟩,hDF⟩

lemma rep_disjoint {r s : A.Rep} (h : r ≠ s) : Disjoint r.val s.val := by
  obtain ⟨hr,hr'⟩ := mem_filter.mp r.property
  obtain ⟨hs,hs'⟩ := mem_filter.mp s.property
  have hNe : r.val ≠ s.val := fun hEq => h (Subtype.ext hEq)
  rcases A.laminar _ (A.tested_columns hr) _ (A.tested_columns hs) with hd | he | he
  · exact hd
  · exact (hs' ⟨_,hr,Finset.ssubset_iff_subset_ne.mpr ⟨he,hNe⟩⟩).elim
  · exact (hr' ⟨_,hs,Finset.ssubset_iff_subset_ne.mpr ⟨he,hNe.symm⟩⟩).elim

@[expose] def family : DemandFamily G u C A.Rep where
  member r := r.val
  split r := A.split r.val (A.tested_of_minimal r)
  nonempty r := A.nonempty _ (A.tested_columns (A.tested_of_minimal r))
  inside r := A.inside _ (A.tested_columns (A.tested_of_minimal r))
  disjoint := A.rep_disjoint
  border r := A.tested_bound _ (A.tested_of_minimal r)
  cluster_border := A.cluster_border
  nonneg := A.nonneg
  cut_lower := A.cut_lower

variable (pivot : A.Rep) (flip : Bool)

@[expose] def oriented (r : A.Rep) : DeficientSplit G u C r.val := A.family.orient pivot flip r
@[expose] def rank (r : A.Rep) : ℕ := (A.oriented pivot flip r).left.card

variable (hMax : ∀ r b, (A.family.choice r b).right.card ≤ (A.family.choice pivot flip).right.card)

include hMax in
theorem block (F : Shore G) (hF : F ∈ A.columns) {r s t : A.Rep} (hrs : A.rank pivot flip r < A.rank pivot flip s)
    (hst : A.rank pivot flip s < A.rank pivot flip t) (hR : r.val ⊆ F) (hT : t.val ⊆ F) : s.val ⊆ F := by
  rcases A.laminar F hF s.val (A.tested_columns (A.tested_of_minimal s)) with hd | hs | hs
  · have hL : r.val ⊆ (A.oriented pivot flip s).left := (A.family.rank_order pivot flip hMax hrs).1
    have hR' : t.val ⊆ (A.oriented pivot flip s).right := (A.family.rank_order pivot flip hMax hst).2.1
    rcases (A.oriented pivot flip s).no_straddle (A.inside F hF) hd A.cut_lower
        (A.column_bound F hF) A.nonneg with h | h
    · obtain ⟨v,hv⟩ := A.family.nonempty t
      exact (disjoint_left.mp (A.oriented pivot flip s).disjoint (h (hT hv)) (hR' hv)).elim
    · obtain ⟨v,hv⟩ := A.family.nonempty r
      exact (disjoint_left.mp (A.oriented pivot flip s).disjoint (hL hv) (h (hR hv))).elim
  · obtain ⟨v,hv⟩ := A.family.nonempty r
    have hNe : r ≠ s := fun he => hrs.ne (congrArg (A.rank pivot flip) he)
    exact (disjoint_left.mp (A.rep_disjoint hNe) hv (hs (hR hv))).elim
  · exact hs

theorem oriented_ancestor {F : Shore G} (hF : F ∈ A.tested) {r : A.Rep} (hr : r.val ⊆ F) :
    ∃ b : DeficientSplit G u C F, b.left = (A.oriented pivot flip r).left \ F ∧
      b.right = (A.oriented pivot flip r).right \ F := by
  by_cases he : r.val = F
  · subst F
    exact ⟨A.oriented pivot flip r,
      (sdiff_eq_self_of_disjoint (A.oriented pivot flip r).left_disjoint_deleted).symm,
      (sdiff_eq_self_of_disjoint (A.oriented pivot flip r).right_disjoint_deleted).symm⟩
  · have h := A.lightly_exposed F hF r.val (A.tested_of_minimal r) (Finset.ssubset_iff_subset_ne.mpr ⟨hr,he⟩)
    exact (A.oriented pivot flip r).restricted_to_ancestor hr (A.inside F (A.tested_columns hF))
      (A.family.inside r) A.nonneg A.cut_lower (A.family.border r) h

include hMax in
/-- Distinct selected ancestors of ordered representatives face the same
way as their representatives. -/
theorem selected_positions {F D : Shore G} (hF : F ∈ A.tested) (hD : D ∈ A.tested) (hDis : Disjoint F D)
    {r s : A.Rep} (hr : r.val ⊆ F) (hs : s.val ⊆ D) (hRS : A.rank pivot flip r < A.rank pivot flip s)
    (f : DeficientSplit G u C F) (b : DeficientSplit G u C D)
    (hFL : f.left = (A.oriented pivot flip r).left \ F) (hBR : b.right = (A.oriented pivot flip s).right \ D) :
    F ⊆ b.left ∧ D ⊆ f.right ∧ f.left ⊂ b.left ∧ b.right ⊂ f.right := by
  have hPos := A.family.rank_order pivot flip hMax hRS
  have hFD : F ⊆ b.left := by
    refine (b.no_straddle (A.inside F (A.tested_columns hF)) hDis A.cut_lower (Or.inr (A.tested_bound F hF))
      A.nonneg).resolve_right ?_
    intro h
    obtain ⟨v,hv⟩ := A.family.nonempty r
    exact disjoint_left.mp (A.oriented pivot flip s).disjoint (hPos.1 hv)
      (mem_sdiff.mp (hBR ▸ h (hr hv))).1
  have hDF : D ⊆ f.right := by
    refine (f.no_straddle (A.inside D (A.tested_columns hD)) hDis.symm A.cut_lower (Or.inr (A.tested_bound D hD))
      A.nonneg).resolve_left ?_
    intro h
    obtain ⟨v,hv⟩ := A.family.nonempty s
    exact disjoint_left.mp (A.oriented pivot flip r).disjoint (mem_sdiff.mp (hFL ▸ h (hs hv))).1 (hPos.2.1 hv)
  have h := f.ordered_shores b (A.inside F (A.tested_columns hF)) (A.inside D (A.tested_columns hD)) hDF hFD
    (A.nonempty F (A.tested_columns hF)) (A.nonempty D (A.tested_columns hD)) A.nonneg A.cut_lower A.cluster_border
    (A.tested_bound F hF)
  exact ⟨hFD,hDF,h⟩

end CandidateDemands
end WeightedECSS.Frontier
