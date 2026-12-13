module

public import Solution.Banks.PrunedMasks
public import Solution.Banks.DeficitCounts
import Solution.Graph.Connectivity
import Solution.Graph.SpanningForest
import Solution.Optimization.SpanningTree
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! Count the edges lost when pruning the short-cycle bank graph. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Bank Finset
open scoped Sym2
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem retained_bank_compare (A : Edges G) (hShort : NoLongCycles (G.simpleMask A))
    (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) :
    G.simpleMask (G.retainedBankMask A) = retainedBlocks (G.simpleMask A) := by
  ext u v
  constructor
  · rintro ⟨hne,e,he,hEnds⟩
    obtain ⟨he,hKeep⟩ := mem_filter.mp he
    let B : Block (G.simpleMask A) := ⟨_,G.isBankBlockMask A hShort he (hLoop e he)⟩
    have hh := G.bankBlockMask_ends A e
    have hv : u ∈ B.val ∧ v ∈ B.val := by
      rcases (G.simpleMask_ends_iff _ _ _).mp hEnds with ⟨h0,h1⟩ | ⟨h0,h1⟩
      · exact ⟨h0 ▸ hh.1,h1 ▸ hh.2⟩
      · exact ⟨h1 ▸ hh.2,h0 ▸ hh.1⟩
    exact ⟨⟨hne,e,he,hEnds⟩,B,(G.kept_block_iff A hShort hLoop he rfl).mp hKeep,hv⟩
  · rintro ⟨⟨hne,e,he,hEnds⟩,B,hB,hu,hv⟩
    have heq : G.bankBlockMask A e = B.val := by
      apply G.bankBlockMask_eq A hShort (hLoop e he) B.property
      · rcases (G.simpleMask_ends_iff _ _ _).mp hEnds with ⟨h,_⟩ | ⟨h,_⟩
        · exact h.symm ▸ hu
        · exact h.symm ▸ hv
      · rcases (G.simpleMask_ends_iff _ _ _).mp hEnds with ⟨_,h⟩ | ⟨_,h⟩
        · exact h.symm ▸ hv
        · exact h.symm ▸ hu
    exact ⟨hne,e,mem_filter.mpr ⟨he,(G.kept_block_iff A hShort hLoop he heq).mpr hB⟩,hEnds⟩

theorem pruned_bank_joined (A : Edges G) (hShort : NoLongCycles (G.simpleMask A))
    (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) (u v : V G) :
    G.joined (G.prunedBanks A) u v ↔ G.joined (G.retainedBankMask A) u v := by
  rw [← G.simpleMask_joined,← G.simpleMask_joined,G.simpleMask_prunedBanks A hShort hLoop,
    G.retained_bank_compare A hShort hLoop]
  exact retainedPaths_connect _ _ _

private theorem bank_block_labels_count (A : Edges G)
    (hA : Set.InjOn G.unorderedEnds (A : Set (E G)))
    (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2)
    (B : Block (G.simpleMask A)) : (G.internal A B.val).card ≤ 3 := by
  let f (e : E G) : Shore G := {(G.ends e).1,(G.ends e).2}
  have hCard := card_le_card_of_injOn (s := G.internal A B.val) (t := B.val.powersetCard 2) f
    (by
      intro e he
      obtain ⟨heA,hL,hR⟩ := mem_filter.mp he
      exact mem_powersetCard.mpr ⟨insert_subset hL (singleton_subset_iff.mpr hR),card_pair (hLoop e heA)⟩)
    (by
      intro e he g hg h
      have hA₁ := (mem_filter.mp he).1
      have hA₂ := (mem_filter.mp hg).1
      have hL : (G.ends e).1 ∈ f g := h ▸ mem_insert_self _ _
      have hR : (G.ends e).2 ∈ f g := h ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [f,mem_insert,mem_singleton] at hL hR
      apply hA hA₁ hA₂
      apply (G.simpleMask_ends_iff _ _ _).mpr
      rcases hL with hl | hl <;> rcases hR with hr | hr
      · exact ((hLoop e hA₁) (hl.trans hr.symm)).elim
      · exact Or.inl ⟨hl,hr⟩
      · exact Or.inr ⟨hl,hr⟩
      · exact ((hLoop e hA₁) (hl.trans hr.symm)).elim)
  rw [card_powersetCard] at hCard
  rcases B.property.card_two_or_three with h | h <;> rw [h] at hCard <;> norm_num at hCard <;> omega

theorem removed_bank_bound (A : Edges G)
    (hA : Set.InjOn G.unorderedEnds (A : Set (E G)))
    (hShort : NoLongCycles (G.simpleMask A)) (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) :
    (A \ G.retainedBankMask A).card ≤ 15*(leafBlocks (G.simpleMask A)).card := by
  let D := removedBlocks (G.simpleMask A)
  have hSub : A \ G.retainedBankMask A ⊆ D.biUnion (fun B => G.internal A B.val) := by
    intro e he
    obtain ⟨he,hOut⟩ := mem_sdiff.mp he
    let B : Block (G.simpleMask A) := ⟨_,G.isBankBlockMask A hShort he (hLoop e he)⟩
    have hB : B ∈ D := by
      by_contra hn
      exact hOut (mem_filter.mpr ⟨he,(G.kept_block_iff A hShort hLoop he rfl).mpr hn⟩)
    have hEnds := G.bankBlockMask_ends A e
    exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨he,hEnds.1,hEnds.2⟩⟩
  calc
    _ ≤ (D.biUnion (fun B => G.internal A B.val)).card := card_le_card hSub
    _ ≤ ∑ B ∈ D, (G.internal A B.val).card := card_biUnion_le
    _ ≤ ∑ _ ∈ D, (3 : ℕ) := sum_le_sum fun B _ => G.bank_block_labels_count A hA hLoop B
    _ = 3*D.card := by simp [Nat.mul_comm]
    _ ≤ _ := by
      have h := removed_block_count (G.simpleMask A) hShort
      change D.card ≤ _ at h
      omega

theorem components_count_le_add_diff {A B : Edges G} (hAB : A ⊆ B) :
    (G.components A).card ≤ (G.components B).card + (B \ A).card := by
  have aux (D : Edges G) :
      (G.components A).card ≤ (G.components (A ∪ D)).card + D.card := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert e D he ih =>
      rw [union_insert,card_insert_of_notMem he]
      by_cases hj : G.joined (A ∪ D) (G.ends e).1 (G.ends e).2
      · have hh : G.components (insert e (A ∪ D)) = G.components (A ∪ D) :=
          (G.components_eq_of_spans (A := A ∪ D) (B := insert e (A ∪ D)) (subset_insert _ _) (fun f hf => by
            rcases mem_insert.mp hf with rfl | hf
            · exact hj
            · exact G.joined_of_mem hf)).symm
        rw [hh]
        omega
      · have hh := G.components_insert_card (A ∪ D) e hj
        omega
  have h := aux (B \ A)
  rwa [union_sdiff_of_subset hAB] at h

theorem degree_le_simpleMask (A : Edges G)
    (hA : Set.InjOn G.unorderedEnds (A : Set (E G))) (v : V G) :
    G.degree A v ≤ (G.simpleMask A).degree v := by
  let endOf (e : E G) := if (G.ends e).1 = v then (G.ends e).2 else (G.ends e).1
  have h (e : E G) (he : e ∈ G.cut A {v}) :
      G.unorderedEnds e = s(v,endOf e) ∧ v ≠ endOf e := by
    have hC := ((G.mem_cut_iff _ _ _).mp he).2
    simp only [mem_singleton] at hC
    by_cases hL : (G.ends e).1 = v
    · have hR : (G.ends e).2 ≠ v := fun h => hC (iff_of_true hL h)
      exact ⟨(G.simpleMask_ends_iff _ _ _).mpr (Or.inl ⟨hL,by simp [endOf,hL]⟩),
        by simpa only [endOf,hL,ite_true] using Ne.symm hR⟩
    · have hR : (G.ends e).2 = v := by
        by_contra hn
        exact hC (iff_of_false hL hn)
      exact ⟨(G.simpleMask_ends_iff _ _ _).mpr (Or.inr ⟨by simp [endOf,hL],hR⟩),
        by simpa only [endOf,hL,ite_false] using Ne.symm hL⟩
  rw [degree,← SimpleGraph.card_neighborFinset_eq_degree]
  exact card_le_card_of_injOn endOf
    (fun e he => ((G.simpleMask A).mem_neighborFinset _ _).mpr
      ⟨(h e he).2,e,((G.mem_cut_iff _ _ _).mp he).1,(h e he).1⟩)
    (fun e he f hf hEq => hA ((G.mem_cut_iff _ _ _).mp he).1 ((G.mem_cut_iff _ _ _).mp hf).1
      ((h e he).1.trans (hEq.symm ▸ (h f hf).1.symm)))

theorem pruned_banks_paths (A : Edges G)
    (hA : Set.InjOn G.unorderedEnds (A : Set (E G)))
    (hShort : NoLongCycles (G.simpleMask A)) (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) :
    G.paths (G.prunedBanks A) := by
  have hSub : G.prunedBanks A ⊆ A := filter_subset _ _
  have he := G.simpleMask_prunedBanks A hShort hLoop
  refine ⟨(G.simpleMask_acyclic _ (hA.mono hSub) (fun e he => hLoop e (hSub he))).mp ?_,fun v => ?_⟩
  · rw [he]
    exact retainedPaths_acyclic _ hShort
  · apply (G.degree_le_simpleMask _ (hA.mono hSub) v).trans
    rw [he]
    exact retainedPaths_degree _ v

end WeightedECSS.Graph
