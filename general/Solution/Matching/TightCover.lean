module

public import Solution.Matching.OddRows
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Cover all unsaturated edge coordinates by disjoint tight odd sets. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def coversMissing (x p : Point G) (F : Finset (Shore G)) : Prop :=
  ∀ e, p e < x e → ∃ S ∈ F, e ∈ G.internal univ S

private theorem saturated_no_missing {p x : Point G} (hpx : ∀ e, p e ≤ x e)
    (hx : ∀ v, G.mass x (G.cut univ {v}) ≤ 1) (v : V G) (hV : G.mass p (G.cut univ {v}) = 1)
    (e : E G) (he : e ∈ G.cut univ {v}) : ¬ p e < x e := by
  intro hlt
  have h := sum_lt_sum (s := G.cut univ {v}) (fun k _ => hpx k) ⟨e,he,hlt⟩
  change G.mass p (G.cut univ {v}) < G.mass x (G.cut univ {v}) at h
  exact ((hx v).trans_eq hV.symm).not_gt h

private theorem missing_not_incident {p x : Point G} (hpx : ∀ e, p e ≤ x e)
    (hx : ∀ v, G.mass x (G.cut univ {v}) ≤ 1) (I : Shore G) (hI : ∀ v ∈ I, G.mass p (G.cut univ {v}) = 1)
    (e : E G) (hn : (G.ends e).1 ≠ (G.ends e).2) (he : p e < x e) :
    (G.ends e).1 ∉ I ∧ (G.ends e).2 ∉ I := by
  constructor
  · intro hm
    apply G.saturated_no_missing hpx hx _ (hI _ hm) e _ he
    simp [G.mem_cut_iff,hn.symm]
  · intro hm
    apply G.saturated_no_missing hpx hx _ (hI _ hm) e _ he
    simp [G.mem_cut_iff,hn]

private theorem sumCard_insert_le (A : Shore G) (F : Finset (Shore G)) :
    (∑ S ∈ insert A F, S.card) ≤ (∑ S ∈ F, S.card)+A.card := by
  by_cases h : A ∈ F
  · rw [insert_eq_of_mem h]
    exact Nat.le_add_right _ _
  · rw [sum_insert h,Nat.add_comm]

set_option maxHeartbeats 650000 in
theorem disjoint_tight_cover (x p : Point G) (hp : G.matchingPoint p) (hpx : ∀ e, p e ≤ x e)
    (hx : ∀ v, G.mass x (G.cut univ {v}) ≤ 1) (hn : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hcover : ∀ e, p e < x e → ∃ S, G.tightOdd p S ∧ e ∈ G.internal univ S) :
    ∃ F : Finset (Shore G), G.coversMissing x p F ∧ (∀ S ∈ F, G.tightOdd p S) ∧
      (↑F : Set (Shore G)).PairwiseDisjoint id := by
  let ok (F : Finset (Shore G)) := G.coversMissing x p F ∧ ∀ S ∈ F, G.tightOdd p S
  let choices : Finset (Finset (Shore G)) := univ.filter ok
  let rank (F : Finset (Shore G)) := ∑ S ∈ F, S.card
  have hChoices : choices.Nonempty := by
    refine ⟨univ.filter (G.tightOdd p),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    refine ⟨?_,fun S hS => (mem_filter.mp hS).2⟩
    intro e he
    obtain ⟨S,hS,hE⟩ := hcover e he
    exact ⟨S,mem_filter.mpr ⟨mem_univ _,hS⟩,hE⟩
  obtain ⟨F,hF,hmin⟩ := exists_min_image choices rank hChoices
  obtain ⟨hC,hT⟩ := (mem_filter.mp hF).2
  refine ⟨F,hC,hT,?_⟩
  intro A hA B hB hAB
  change A ∈ F at hA
  change B ∈ F at hB
  change Disjoint A B
  by_contra hd
  let V := (F.erase A).erase B
  have hB' : B ∈ F.erase A := mem_erase.mpr ⟨Ne.symm hAB,hB⟩
  have hCard : rank V + B.card + A.card = rank F := by
    unfold rank V
    rw [sum_erase_add _ _ hB',sum_erase_add _ _ hA]
  have hI : 0 < (A ∩ B).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hd)
  have hBase (S : Shore G) (hs : S ∈ V) : S ∈ F :=
    (mem_erase.mp (mem_erase.mp hs).2).2
  have hKeep (S : Shore G) (hs : S ∈ F) (hSA : S ≠ A) (hSB : S ≠ B) : S ∈ V :=
    mem_erase.mpr ⟨hSB,mem_erase.mpr ⟨hSA,hs⟩⟩
  by_cases hOdd : Odd (A ∩ B).card
  · let Q := insert (A ∪ B) V
    have hUnion := G.tightOdd_union p hp (hT A hA) (hT B hB) hOdd
    have hOk : ok Q := by
      refine ⟨?_,?_⟩
      · intro e he
        obtain ⟨S,hs,hE⟩ := hC e he
        by_cases hS : S = A ∨ S = B
        · refine ⟨A ∪ B,mem_insert_self _ _,?_⟩
          rcases hS with rfl | rfl <;> simp only [internal,mem_filter,mem_univ,true_and] at hE ⊢
          · exact ⟨mem_union_left _ hE.1,mem_union_left _ hE.2⟩
          · exact ⟨mem_union_right _ hE.1,mem_union_right _ hE.2⟩
        · push Not at hS
          exact ⟨S,mem_insert_of_mem (hKeep S hs hS.1 hS.2),hE⟩
      · intro S hs
        exact (mem_insert.mp hs).elim (fun h => h.symm ▸ hUnion) (fun h => hT S (hBase S h))
    have hQ : rank Q ≤ rank V + (A ∪ B).card := G.sumCard_insert_le (A ∪ B) V
    have hh := Nat.add_le_add_right (hmin Q (mem_filter.mpr ⟨mem_univ _,hOk⟩)) (A ∩ B).card
    have hSum := card_union_add_card_inter A B
    omega
  · let Q := insert (A \ B) (insert (B \ A) V)
    obtain ⟨hLeft,hRight,hDeg⟩ := G.tightOdd_diff p hp hn (hT A hA) (hT B hB) hOdd
    have hOk : ok Q := by
      refine ⟨?_,?_⟩
      · intro e he
        obtain ⟨S,hs,hE⟩ := hC e he
        by_cases hS : S = A ∨ S = B
        · have hv := G.missing_not_incident hpx hx (A ∩ B) hDeg e (hn e) he
          rcases hS with hS | hS
          · rw [hS] at hE
            refine ⟨A \ B,mem_insert_self _ _,?_⟩
            simp only [internal,mem_filter,mem_univ,true_and,mem_sdiff] at hE ⊢
            exact ⟨⟨hE.1,fun h => hv.1 (mem_inter.mpr ⟨hE.1,h⟩)⟩,⟨hE.2,fun h => hv.2 (mem_inter.mpr ⟨hE.2,h⟩)⟩⟩
          · rw [hS] at hE
            refine ⟨B \ A,mem_insert_of_mem (mem_insert_self _ _),?_⟩
            simp only [internal,mem_filter,mem_univ,true_and,mem_sdiff] at hE ⊢
            exact ⟨⟨hE.1,fun h => hv.1 (mem_inter.mpr ⟨h,hE.1⟩)⟩,⟨hE.2,fun h => hv.2 (mem_inter.mpr ⟨h,hE.2⟩)⟩⟩
        · push Not at hS
          exact ⟨S,mem_insert_of_mem (mem_insert_of_mem (hKeep S hs hS.1 hS.2)),hE⟩
      · intro S hs
        rcases mem_insert.mp hs with rfl | hs
        · exact hLeft
        rcases mem_insert.mp hs with rfl | hs
        · exact hRight
        · exact hT S (hBase S hs)
    have hQ : rank Q ≤ rank V+(B \ A).card+(A \ B).card :=
      (G.sumCard_insert_le _ _).trans (Nat.add_le_add_right (G.sumCard_insert_le _ _) _)
    have ha := card_sdiff_add_card_inter A B
    have hb := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at hb
    have hh := hmin Q (mem_filter.mpr ⟨mem_univ _,hOk⟩)
    omega

end WeightedECSS.Graph
