module

public import Model
import Solution.Graph.Connectivity
import Solution.Paths.BlockAccounting
import Solution.Paths.BlockExtremes
import Solution.Paths.SparseBlockCore
import Solution.Paths.Retention

/-! Combine the spanning cores and the extreme attachments within the block budget. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

private def blockBank (A : Edges G) (B : Groups G) : Edges G := by
  classical
  exact A.filter fun e => (G.ends e).1 ∈ B.biUnion id ∧ (G.ends e).2 ∈ B.biUnion id

private lemma blockBank_mono {X Y : Edges G} (hXY : X ⊆ Y) (B : Groups G) :
    blockBank G X B ⊆ blockBank G Y B := by
  classical
  unfold blockBank
  exact filter_subset_filter _ hXY

private lemma blockBank_of_attachments {A : Edges G} {B : Groups G} {C D : Shore G}
    {e : E G} (he : e ∈ A) (hC : C ∈ B) (hD : D ∈ B) (b : Bool)
    (h₁ : (G.arcEnds (e,b)).1 ∈ C) (h₂ : (G.arcEnds (e,b)).2 ∈ D) :
    e ∈ blockBank G A B := by
  classical
  refine mem_filter.mpr ⟨he,?_⟩
  have hu : (G.arcEnds (e,b)).1 ∈ B.biUnion id := mem_biUnion.mpr ⟨C,hC,h₁⟩
  have hv : (G.arcEnds (e,b)).2 ∈ B.biUnion id := mem_biUnion.mpr ⟨D,hD,h₂⟩
  cases b
  · exact ⟨hu,hv⟩
  · exact ⟨hv,hu⟩

private lemma exists_retained_block {P X : Edges G} (hp : G.paths P)
    {B : Groups G}
    (hB : G.block P X B) :
    ∃ Y ⊆ X, Y.card ≤ 4*(B.card-1) ∧ G.qBlockCore Y B ∧
      (∀ v ∈ B, G.extremes P X Y v (B.erase v)) ∧
      (B.card = 2 → 2 ≤ (blockBank G X B).card → 2 ≤ (blockBank G Y B).card) := by
  classical
  choose L hL using fun C : B => exists_extreme_links G hp hB C.property
  let U := (univ : Finset B).biUnion L
  have hUspec (e : E G) (he : e ∈ U) :
      ∃ C ∈ B, ∃ D ∈ B, C ≠ D ∧ ∃ b : Bool,
        (G.arcEnds (e,b)).1 ∈ C ∧ (G.arcEnds (e,b)).2 ∈ D := by
    obtain ⟨C,_,heC⟩ := mem_biUnion.mp he
    obtain ⟨D,hD,b,h₁,h₂⟩ := (hL C).2.2.2.2 e heC
    exact ⟨C.val,C.property,D,mem_of_mem_erase hD,(mem_erase.mp hD).1.symm,b,h₁,h₂⟩
  have hUX : U ⊆ X := by
    intro e he
    obtain ⟨C,_,heC⟩ := mem_biUnion.mp he
    exact (hL C).1 heC
  have hUext (v : Shore G) (hv : v ∈ B) : G.extremes P X U v (B.erase v) :=
    extremes_mono G (subset_biUnion_of_mem L (mem_univ (⟨v,hv⟩ : B))) (hL ⟨v,hv⟩).2.2.2.1
  have hUsize : U.card ≤ 2*B.card := calc
    _ ≤ ∑ C : B, (L C).card := card_biUnion_le
    _ ≤ ∑ _C : B, 2 := sum_le_sum fun C _ => (hL C).2.2.1
    _ = _ := by simp [mul_comm]
  obtain ⟨C,hCB⟩ := card_pos.mp (show 0 < B.card from (by decide : 0 < 2).trans_le hB.2.1.1)
  obtain ⟨e,heL⟩ := (hL ⟨C,hCB⟩).2.1
  have heU : e ∈ U := mem_biUnion.mpr ⟨⟨C,hCB⟩,mem_univ _,heL⟩
  obtain ⟨a,ha,b,hb,hab,d,h₁,h₂⟩ := hUspec e heU
  by_cases hs : B.card = 2
  · have heq : ({a,b} : Groups G) = B :=
      eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [hs,card_pair hab])
    have hcore : G.qBlockCore U B := heq ▸ qBlockCore_pair G ⟨hab,e,heU,d,h₁,h₂⟩
    have hbank : U ⊆ blockBank G U B := by
      intro f hfU
      obtain ⟨a,ha,b,hb,_,d,h₁,h₂⟩ := hUspec f hfU
      exact blockBank_of_attachments G hfU ha hb d h₁ h₂
    by_cases htwo : 2 ≤ (blockBank G X B).card ∧ U.card < 2
    · have hone : U.card = 1 := by
        have := card_pos.mpr (show U.Nonempty from ⟨e,heU⟩)
        omega
      obtain ⟨f,hfB,hfU⟩ := not_subset.mp
        (show ¬ blockBank G X B ⊆ U from fun h => by have := card_le_card h; omega)
      have hfX : f ∈ X := (mem_filter.mp hfB).1
      let Y := insert f U
      have hUY : U ⊆ Y := subset_insert f U
      have hYsize : Y.card = 2 := by rw [show Y = insert f U from rfl,card_insert_of_notMem hfU,hone]
      have hsub : Y ⊆ blockBank G Y B := by
        intro g hg
        rcases mem_insert.mp hg with rfl | hg
        · exact mem_filter.mpr ⟨mem_insert_self _ _,(mem_filter.mp hfB).2⟩
        · exact blockBank_mono G hUY B (hbank hg)
      exact ⟨Y,insert_subset hfX hUX,by omega,
        ⟨hcore.1,qConnected_mono G hUY hcore.2.1,fun v hv => qConnected_mono G hUY (hcore.2.2 v hv)⟩,
        fun v hv => extremes_mono G hUY (hUext v hv),
        fun _ _ => hYsize.symm ▸ card_le_card hsub⟩
    · refine ⟨U,hUX,by omega,hcore,hUext,fun _ hb => ?_⟩
      have hh : 2 ≤ U.card := by
        by_contra hn
        exact htwo ⟨hb,lt_of_not_ge hn⟩
      exact hh.trans (card_le_card hbank)
  · obtain ⟨R,hRX,heR,hcore,hRsize⟩ := exists_sparse_block_core G hB.2.1 (hUX heU) ha hb hab ⟨d,h₁,h₂⟩
    have heq : U ∪ R = U ∪ R.erase e := by
      ext f
      simp only [mem_union, mem_erase]
      by_cases hf : f = e
      · simp [hf,heU]
      · simp [hf]
    have hsize : (U ∪ R).card ≤ U.card + (R.erase e).card := by
      rw [heq]
      exact card_union_le _ _
    have hR' := card_erase_add_one heR
    have hmin := hB.2.1.1
    refine ⟨U ∪ R,union_subset hUX hRX,by omega,?_,?_ ,fun h => (hs h).elim⟩
    · exact ⟨hcore.1,qConnected_mono G subset_union_right hcore.2.1,
        fun v hv => qConnected_mono G subset_union_right (hcore.2.2 v hv)⟩
    · exact fun v hv => extremes_mono G subset_union_left (hUext v hv)

/-- Sparse retention for any path forest, before encoding the algorithm. -/
theorem exists_sparse_links (P X : Edges G) (hp : G.paths P) (hx : X ⊆ G.exterior P)
    :
    ∃ Y, G.retained P X Y ∧ G.sparse P X Y := by
  classical
  let blocks := (G.components P).powerset.filter (G.block P X)
  choose keep hk using fun B : blocks => exists_retained_block G hp (mem_filter.mp B.property).2
  let Y := (univ : Finset blocks).biUnion keep
  have hsize : Y.card ≤ 4*(G.components P).card := calc
    _ ≤ ∑ B : blocks, (keep B).card := card_biUnion_le
    _ ≤ ∑ B : blocks, 4*(B.val.card-1) := sum_le_sum fun B _ => (hk B).2.1
    _ = 4 * ∑ B ∈ blocks, (B.card-1) := by
      rw [← mul_sum]
      exact congrArg (4 * ·) (sum_coe_sort blocks (fun B : Groups G => B.card-1))
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_block_sizes_le G P X)
  have hret : G.retained P X Y := by
    refine ⟨?_,?_⟩
    · intro e he
      obtain ⟨B,_,heB⟩ := mem_biUnion.mp he
      exact (hk B).1 heB
    · intro B hB
      let b : blocks := ⟨B,mem_filter.mpr ⟨mem_powerset.mpr hB.1,hB⟩⟩
      have hKY : keep b ⊆ Y := subset_biUnion_of_mem keep (mem_univ b)
      obtain ⟨hcore,hext,hbanks⟩ := (hk b).2.2
      refine ⟨⟨hcore.1,qConnected_mono G hKY hcore.2.1,
        fun v hv => qConnected_mono G hKY (hcore.2.2 v hv)⟩,
        fun v hv => extremes_mono G hKY (hext v hv),?_⟩
      intro h₂ hcard
      exact (hbanks h₂ hcard).trans (card_le_card (blockBank_mono G hKY B))
  exact ⟨Y,hret,sparse_of_retained G hp hx hret hsize⟩

end BoundedWeights
