module

public import Solution.Ascending.LocalCrossings
public import Solution.Ascending.WorkingSplits
import Solution.Relaxation.IntegralPoints
import Solution.Parameters
import Mathlib.Tactic

/-! A fresh deferral of an ordinary small purchase has a nonterminal
endpoint. Its incidence is charged after deducting the two leaf demands. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem mass_union_le {x : Point G} (hx : ∀ e, 0 ≤ x e) (A B : Edges G) :
    G.mass x (A ∪ B) ≤ G.mass x A + G.mass x B := by
  have he := sum_union_inter (f := x) (s₁ := A) (s₂ := B)
  have hn := G.mass_nonneg hx (A ∩ B)
  unfold mass at hn ⊢
  linarith only [he,hn]

theorem mass_biUnion_le {x : Point G} (hx : ∀ e, 0 ≤ x e) {ι : Type}
    (S : Finset ι) (A : ι → Edges G) :
    G.mass x (S.biUnion A) ≤ ∑ j ∈ S, G.mass x (A j) := by
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert j S hj ih =>
    rw [biUnion_insert,sum_insert hj]
    exact (G.mass_union_le hx _ _).trans (add_le_add_right ih _)

namespace Climb

variable {G : Graph} (a : Climb G)

@[expose] def nonterminalBlocks (i : ℕ) (A : Edges G) (v : Shore G) : Finset (Shore G) :=
  a.blocks i A v \ a.terminals i A v

theorem nonterminal_incidence {i : ℕ} (ha : a.valid) {A : Edges G} (hp : a.prefixOK i A)
    {j : ℕ} {flags : Finset (Shore G)} {origin : Shore G → Penalty G → Prop}
    (hinv : a.invariant i A j flags origin)
    {v : Shore G} (hv : v ∈ a.parts i) {b : ℝ} (hb : penaltyBound j (v ∈ flags) ≤ b)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    (∑ B ∈ a.nonterminalBlocks i A v, G.mass a.x (G.cut (a.rest i) B)) ≤ 2*b + 2*a.account i v := by
  let W := a.blocks i A v
  let F := a.nonterminalBlocks i A v
  let L := a.leaves i A v
  let f (B : Shore G) := G.mass a.x (G.cut (a.rest i) B)
  have hx (e : E G) : 0 ≤ a.x e := (ha.1.2.2.2.1.1.1 e).1
  by_cases hn : F.Nonempty
  · obtain ⟨B,hB⟩ := hn
    obtain ⟨hBW,hBT⟩ := mem_sdiff.mp hB
    have hd : 1 < (G.cut A B).card := by
      by_contra! h
      exact hBT (mem_filter.mpr ⟨hBW,h⟩)
    have hdeg := a.workingLabels_degree_sum hp hv
    have hnum := a.workingLabels_card hp hv
    have hD := single_le_sum (f := fun S => (G.cut A S).card) (fun _ _ => Nat.zero_le _) hBW
    have hW : 1 < W.card := by
      change _ + 1 = W.card at hnum
      change (∑ B ∈ W, (G.cut A B).card) = _ at hdeg
      change (G.cut A B).card ≤ ∑ B ∈ W, (G.cut A B).card at hD
      omega
    have hL : (2 : ℝ) ≤ L.card := by
      exact_mod_cast (show 2 ≤ L.card from (a.working_degree_balance hp hv hW).symm ▸ Nat.le_add_right _ _)
    have hsumL : 2*(1-b) ≤ ∑ B ∈ L, f B := by
      calc
        _ = (1-b) * 2 := mul_comm _ _
        _ ≤ (1-b) * (L.card : ℝ) := mul_le_mul_of_nonneg_left hL (by linarith)
        _ = ∑ _ ∈ L, (1-b) := by rw [sum_const,nsmul_eq_mul,mul_comm]
        _ ≤ _ := sum_le_sum fun B hB => a.leaf_unprocessed_of_bound ha hp hinv hv hB hb
    have hsub : F ∪ L ⊆ W := union_subset sdiff_subset (filter_subset _ _)
    have hdis : Disjoint F L := by
      apply disjoint_left.mpr
      intro B hf hl
      obtain ⟨hBlock,hLeaf⟩ := mem_filter.mp hl
      exact (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨hBlock,hLeaf.trans_le (by omega)⟩)
    have he := sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun B _ _ => G.mass_nonneg hx _)
    rw [sum_union hdis] at he
    have ht := a.blocks_total_incidence ha hp hv
    change (∑ B ∈ W, f B) ≤ _ at ht
    change (∑ B ∈ F, f B) ≤ _
    linarith only [he,hsumL,ht]
  · have hf : F = ∅ := not_nonempty_iff_eq_empty.mp hn
    change (∑ B ∈ F, f B) ≤ _
    rw [hf,sum_empty]
    have hn' := G.halfSlack_nonneg ha.1.2.2.2.1.1 v (G.components_nonempty _ hv)
    have hi' : 0 ≤ a.insideMass i v := G.mass_nonneg hx _
    unfold account
    linarith only [hb₀,hn',hi']

theorem small_deferral_budget {i : ℕ} (ha : a.valid) {A X D : Edges G} (hp : a.prefixOK i A)
    {j : ℕ} {flags : Finset (Shore G)} {origin : Shore G → Penalty G → Prop}
    (hinv : a.invariant i A j flags origin) {C : Shore G}
    (hC : C ∈ a.parts (i+1)) (hX : X = a.external i C) (hD : D ⊆ X)
    (hbad : Disjoint D (G.internal X (((a.kids i C).biUnion (a.terminals i A)).biUnion id)))
    {b : ℝ} (hb : ∀ v ∈ a.kids i C, penaltyBound j (v ∈ flags) ≤ b) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    G.mass a.x D ≤ 2*((a.kids i C).card : ℝ)*b + 2*a.U i C := by
  subst X
  let W := a.kids i C
  let A₀ := (univ : Edges G) \ a.rest i
  let A₁ := (univ : Edges G) \ a.rest (i+1)
  let cuts (B : Shore G) := G.cut (a.rest i) B
  let F (v : Shore G) := a.nonterminalBlocks i A v
  let sites := (W.biUnion (a.terminals i A)).biUnion id
  have hx (e : E G) : 0 ≤ a.x e := (ha.1.2.2.2.1.1.1 e).1
  have hv (v : Shore G) (hv : v ∈ W) : v ∈ a.parts i := (mem_filter.mp hv).1
  have hsub : A₀ ⊆ A₁ := fun e he => mem_sdiff.mpr ⟨mem_univ _,fun hh =>
    (mem_sdiff.mp he).2 (a.rest_succ_subset ha i hh)⟩
  have hcover : D ⊆ W.biUnion (fun v => (F v).biUnion cuts) := by
    intro e he
    have hX := hD he
    obtain ⟨hinside,_⟩ := mem_filter.mp hX
    obtain ⟨hnow,hleft,hright⟩ := mem_filter.mp hinside
    have hrest := hnow
    rw [a.band_eq_rest_diff] at hrest
    have hrest := (mem_sdiff.mp hrest).1
    have hnot : ¬ ((G.ends e).1 ∈ sites ∧ (G.ends e).2 ∈ sites) :=
      fun h => disjoint_left.mp hbad he (mem_filter.mpr ⟨hX,h⟩)
    have hconn := a.external_crosses_old hp hX
    have charge (u w : V G) (hu : u ∈ C) (hsite : u ∉ sites) (hJ : ¬ G.joined A u w)
        (hends : ∀ B : Shore G, u ∈ B → w ∉ B →
          ¬ ((G.ends e).1 ∈ B ↔ (G.ends e).2 ∈ B)) :
        e ∈ W.biUnion (fun v => (F v).biUnion cuts) := by
      let v := G.component A₀ u
      have hv' : v ∈ a.parts i := (mem_components_iff G _ _).mpr ⟨u,rfl⟩
      have hvc : v ⊆ C := G.component_subset_of_mem hsub hC hu
      have hvW : v ∈ W := mem_filter.mpr ⟨hv',hvc⟩
      have huv : u ∈ v := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
      have hwv : w ∉ v := by
        intro hw
        have h := G.joined_componentEdges_of_mem (hp.2.2.symm ▸ hv') huv hw
        exact hJ (joined_mono G (fun f hf => (G.mem_componentEdges.mp hf).1) h)
      have hub : u ∈ (a.blocks i A v).biUnion id := by rw [a.blocks_cover hp hv']; exact huv
      obtain ⟨B,hB,huB⟩ := mem_biUnion.mp hub
      have hBv := (mem_filter.mp hB).2
      have hBT : B ∉ a.terminals i A v :=
        fun h => hsite (mem_biUnion.mpr ⟨B,mem_biUnion.mpr ⟨v,hvW,h⟩,huB⟩)
      have heB := (mem_cut_iff G _ _ _).mpr ⟨hrest,hends B huB (fun hw => hwv (hBv hw))⟩
      exact mem_biUnion.mpr ⟨v,hvW,mem_biUnion.mpr ⟨B,mem_sdiff.mpr ⟨hB,hBT⟩,heB⟩⟩
    by_cases hL : (G.ends e).1 ∈ sites
    · exact charge _ _ hright (fun h => hnot ⟨hL,h⟩) (fun h => hconn (joined_symm G h))
        (fun _ hu hw h => hw (h.mpr hu))
    · exact charge _ _ hleft hL hconn (fun _ hu hw h => hw (h.mp hu))
  calc
    _ ≤ G.mass a.x (W.biUnion (fun v => (F v).biUnion cuts)) :=
      sum_le_sum_of_subset_of_nonneg hcover (fun e _ _ => hx e)
    _ ≤ ∑ v ∈ W, G.mass a.x ((F v).biUnion cuts) := G.mass_biUnion_le hx _ _
    _ ≤ ∑ v ∈ W, (2*b + 2*a.account i v) := by
      apply sum_le_sum
      intro v hV
      exact (G.mass_biUnion_le hx _ _).trans (a.nonterminal_incidence ha hp hinv (hv v hV) (hb v hV) hb₀ hb₁)
    _ = _ := by
      have h2 : (∑ v ∈ W, 2 * a.account i v) = 2*a.U i C := (mul_sum ..).symm
      rw [sum_add_distrib,h2,sum_const,nsmul_eq_mul]
      change (W.card : ℝ)*(2*b) + 2*a.U i C = 2*(W.card : ℝ)*b + 2*a.U i C
      ring

end Climb
end Graph
end WeightedECSS
