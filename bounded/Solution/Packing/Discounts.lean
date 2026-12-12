module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Graph.SpanningForest
import Solution.Packing.ArcExpectations
import Solution.Probability.FiniteMean

/-! Minimum connecting trees and the unit and fractional discounts. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

private theorem outTree_projection_joined {r : V G} {A : Arcs G} (hA : G.outTree r A) :
    ∀ u v, G.joined (A.image Prod.fst) u v := by
  classical
  have hroot (S : Shore G) (hs : S.Nonempty) (hc : G.cut (A.image Prod.fst) S = ∅) : r ∈ S := by
    by_contra hr
    obtain ⟨⟨e, b⟩, he, hsrc, hdst⟩ := hA.2 S hs hr
    have hm : e ∈ A.image Prod.fst := mem_image_of_mem Prod.fst he
    have heq := (cut_eq_empty_iff G _ S).mp hc e hm
    cases b
    · simp only [arcEnds, Bool.false_eq_true, ite_false] at hsrc hdst
      exact hsrc (heq.mpr hdst)
    · simp only [arcEnds, ite_true, Prod.fst_swap, Prod.snd_swap] at hsrc hdst
      exact hsrc (heq.mp hdst)
  intro u v
  rw [joined_iff]
  intro S hS
  have hC : G.cut (A.image Prod.fst) (univ \ S) = ∅ := by
    rw [cut_eq_empty_iff] at hS ⊢
    simpa using fun e he => not_congr (hS e he)
  by_contra hn
  have hne : S.Nonempty ∧ (univ \ S).Nonempty := by
    by_cases hu : u ∈ S
    · have hv : v ∉ S := fun hv => hn (iff_of_true hu hv)
      exact ⟨⟨u, hu⟩, ⟨v, by simp [hv]⟩⟩
    · have hv : v ∈ S := by by_contra hv; exact hn (iff_of_false hu hv)
      exact ⟨⟨v, hv⟩, ⟨u, by simp [hu]⟩⟩
  exact (mem_sdiff.mp (hroot _ hne.2 hC)).2 (hroot S hne.1 hS)

private theorem connectingTree_of_outTree {r : V G} {A : Arcs G} {D : Pair G}
    (hA : G.outTree r A) (hD : A ⊆ D.1 ∪ D.2) (hforest : G.forest G.free) :
    ∃ Q, G.connects D Q ∧ Q ⊆ A.image Prod.fst := by
  classical
  have hspan (u v : V G) : G.joined (G.free ∪ A.image Prod.fst) u v :=
    joined_mono G subset_union_right (outTree_projection_joined G hA u v)
  obtain ⟨T, hFT, hTS, ht⟩ := exists_tree_extension G hforest subset_union_left hspan
  let Q := T \ G.free
  have hQA : Q ⊆ A.image Prod.fst := by
    intro e he
    exact (mem_union.mp (hTS (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2
  have hQL : Q ⊆ G.lo := by
    intro e he
    have hen := mem_sdiff.mp he
    change e ∈ G.exterior G.free
    apply mem_filter.mpr
    refine ⟨mem_sdiff.mpr ⟨mem_univ _, hen.2⟩, fun hj => (ht.1 e hen.1).2 ?_⟩
    apply joined_mono G _ hj
    intro f hf
    exact mem_erase.mpr ⟨fun heq => hen.2 (heq ▸ hf), hFT hf⟩
  have hT : G.free ∪ Q = T := union_sdiff_of_subset hFT
  have hQsupport : Q ⊆ (D.1 ∪ D.2).image Prod.fst := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (hQA he)
    exact mem_image_of_mem Prod.fst (hD ha)
  exact ⟨Q, ⟨hQL, hQsupport, hT.symm ▸ ht⟩, hQA⟩

lemma exists_minimum_connecting_tree {r : V G} {D : Pair G} (hD : G.packedPair r D)
    (hforest : G.forest G.free) (w : E G → ℝ) : ∃ Q, G.minimumTree D Q w := by
  classical
  obtain ⟨Q,hQ,_⟩ := connectingTree_of_outTree G hD.1 subset_union_left hforest
  let candidates := (univ : Finset (Edges G)).filter (G.connects D)
  have hmem (P : Edges G) : P ∈ candidates ↔ G.connects D P := by simp [candidates]
  obtain ⟨P,hP,hmin⟩ := exists_min_image candidates (fun P => ∑ e ∈ P, w e) ⟨Q,(hmem Q).mpr hQ⟩
  exact ⟨P,(hmem P).mp hP,fun R hR => hmin R ((hmem R).mpr hR)⟩

private theorem connectingTree_card {D : Pair G} {Q : Edges G} (hQ : G.connects D Q)
    (hn : 0 < G.n) (hforest : G.forest G.free) : Q.card + 1 = G.k := by
  have hd : Disjoint G.free Q := disjoint_left.mpr fun _ hF hQ' =>
    (mem_sdiff.mp (lo_subset_links G (hQ.1 hQ'))).2 hF
  have ht := tree_card G hQ.2.2 hn
  rw [card_union_of_disjoint hd] at ht
  have hf := forest_card G G.free hforest
  change G.free.card + G.k = G.n at hf
  omega

private theorem minTree_arc_bound {r : V G} {D : Pair G} {Q : Edges G} {c : E G → ℝ}
    (hforest : G.forest G.free) (hD : G.packedPair r D) (hq : G.minimumTree D Q c)
    (hc : ∀ e ∈ G.lo, 0 ≤ c e) :
    ∑ e ∈ Q, c e ≤ (1/2 : ℝ) * ∑ a ∈ (D.1 ∪ D.2).filter (fun a => a.1 ∈ G.lo), c a.1 := by
  classical
  have hone {A : Arcs G} (hA : G.outTree r A) (hAs : A ⊆ D.1 ∪ D.2) :
      ∑ e ∈ Q, c e ≤ ∑ a ∈ A.filter (fun a => a.1 ∈ G.lo), c a.1 := by
    obtain ⟨P, hP, hPA⟩ := connectingTree_of_outTree G hA hAs hforest
    let B := A.filter (fun a => a.1 ∈ G.lo)
    have hPB : P ⊆ B.image Prod.fst := by
      intro e he
      obtain ⟨a, ha, rfl⟩ := mem_image.mp (hPA he)
      exact mem_image_of_mem Prod.fst (mem_filter.mpr ⟨ha, hP.1 he⟩)
    have hB (e : E G) (he : e ∈ B.image Prod.fst) : 0 ≤ c e := by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      exact hc _ (mem_filter.mp ha).2
    exact (hq.2 P hP).trans ((sum_le_sum_of_subset_of_nonneg hPB (fun e he _ => hB e he)).trans
      (sum_image_le_of_nonneg hB))
  have h₁ := hone hD.1 subset_union_left
  have h₂ := hone hD.2.1 subset_union_right
  have hdisj : Disjoint (D.1.filter (fun a => a.1 ∈ G.lo)) (D.2.filter (fun a => a.1 ∈ G.lo)) :=
    hD.2.2.mono (filter_subset _ _) (filter_subset _ _)
  rw [filter_union, sum_union hdisj]
  linarith only [h₁, h₂]

private theorem mean_minimumTree_le {x : Point G} {r : V G} {w : Mix (Pair G)}
    {Q : Pair G → Edges G} (hforest : G.forest G.free) (hw : G.packing x r w)
    {c : E G → ℝ} (hc : ∀ e ∈ G.lo, 0 ≤ c e)
    (hq : ∀ d ∈ w, G.minimumTree d.1 (Q d.1) c) :
    mean w (fun D => ∑ e ∈ Q D, c e) ≤ ∑ e ∈ G.lo, c e * x e := by
  classical
  let capCost := fun a : Arc G => if a.1 ∈ G.lo then c a.1 else 0
  have hcap (a : Arc G) : 0 ≤ capCost a := by
    by_cases ha : a.1 ∈ G.lo <;> simp [capCost, ha, hc]
  have hpoint (d : Pair G × ℚ) (hd : d ∈ w) :
      (∑ e ∈ Q d.1, c e) ≤ (1/2 : ℝ) * ∑ a ∈ d.1.1 ∪ d.1.2, capCost a := by
    exact (minTree_arc_bound G hforest (hw.2.1 d hd) (hq d hd) hc).trans_eq
      (congrArg (fun v : ℝ => (1/2 : ℝ) * v) (sum_filter _ _))
  have hterm (a : Arc G) : capCost a * (if a.1 ∈ G.free then 1 else x a.1) = capCost a * x a.1 := by
    by_cases ha : a.1 ∈ G.lo
    · have hn : a.1 ∉ G.free := (mem_sdiff.mp (lo_subset_links G ha)).2
      simp [hn]
    · simp [capCost, ha]
  calc
    mean w (fun D => ∑ e ∈ Q D, c e) ≤
        mean w (fun D => (1/2 : ℝ) * ∑ a ∈ D.1 ∪ D.2, capCost a) :=
      mean_mono w hw.1.1 hpoint
    _ ≤ (1/2 : ℝ) * ∑ a : Arc G, capCost a * x a.1 := by
      rw [mean_mul_left, ← show (∑ a : Arc G, capCost a * (if a.1 ∈ G.free then 1 else x a.1)) =
        ∑ a : Arc G, capCost a * x a.1 by simp only [hterm]]
      exact mul_le_mul_of_nonneg_left (mean_arc_weight_le G hw hcap) (by norm_num)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, capCost, ite_mul, zero_mul, ← two_mul, ← mul_sum,
        ← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
      rw [← sum_filter]
      congr 1
      ext e
      simp

section

variable (K : ℚ) (x : Point G) (hx : G.context K x)
    (r : V G) (w : Mix (Pair G)) (hw : G.packing x r w) (Q : Pair G → Edges G)
include hx hw

/-- lem:unit-discount -/
theorem unit_discount (hq : ∀ d ∈ w, G.minimumTree d.1 (Q d.1) (fun e => G.c e-1)) :
    mean w (fun D => G.price (Q D)) ≤ G.z x - G.slack x - 1 := by
  have hc (e : E G) (he : e ∈ G.lo) : 0 ≤ (G.c e : ℝ) - 1 := by
    exact sub_nonneg.mpr (by exact_mod_cast (hx.2.2.1.2.2.2 e (lo_subset_links G he)).1)
  have hforest := hx.2.2.1.1
  have hb := mean_minimumTree_le G hforest hw hc hq
  have hQ (d : Pair G × ℚ) (hd : d ∈ w) :
      (∑ e ∈ Q d.1, ((G.c e : ℝ) - 1)) = (G.price (Q d.1) : ℝ) - ((G.k : ℝ) - 1) := by
    have hcard := connectingTree_card G (hq d hd).1 (by have := hx.2.1; omega) hforest
    have hn : ((Q d.1).card : ℝ) + 1 = G.k := by exact_mod_cast hcard
    simp only [price, sum_sub_distrib, Rat.cast_sum, sum_const, nsmul_eq_mul, mul_one]
    linarith only [hn]
  rw [mean_congr w (g := fun D => (G.price (Q D) : ℝ) - ((G.k : ℝ) - 1)) hQ,
    mean_sub, mean_const w hw.1] at hb
  have hs : G.internalPrice x + G.spend x G.lo = G.z x := sum_sdiff (lo_subset_links G)
  have hm : (∑ e ∈ G.links \ G.lo, x e) + (∑ e ∈ G.lo, x e) = ∑ e ∈ G.links, x e :=
    sum_sdiff (lo_subset_links G)
  obtain ⟨_, _, _, _, _, _, _, _, hi, _, _⟩ := degree_accounting G K x hx
  simp only [sub_mul, one_mul, sum_sub_distrib] at hb
  change mean w (fun D => (G.price (Q D) : ℝ)) - ((G.k : ℝ) - 1) ≤
    G.spend x G.lo - ∑ e ∈ G.lo, x e at hb
  unfold slack
  linarith only [hb, hs, hm, hi]

/-- lem:frac-discount -/
theorem fractional_discount (hq : ∀ d ∈ w, G.minimumTree d.1 (Q d.1) (fun e => G.c e*(1-x e))) :
    let R := mean w fun D => G.price (Q D)
    let J := mean w fun D => G.spend x (Q D)
    let disc := ∑ e ∈ G.lo, G.c e*x e*(1-x e)
    R-J ≤ disc ∧ disc = (1-G.delta x)*G.z x := by
  dsimp only
  have hc (e : E G) (he : e ∈ G.lo) : 0 ≤ (G.c e : ℝ) * (1 - x e) :=
    mul_nonneg (by exact_mod_cast G.nonneg e) (sub_nonneg.mpr
      (cut_box G hx.2.2.2.2 (lo_subset_links G he)).2)
  have hb := mean_minimumTree_le G hx.2.2.1.1 hw hc hq
  have hQ (d : Pair G × ℚ) : (∑ e ∈ Q d.1, (G.c e : ℝ) * (1 - x e)) =
      (G.price (Q d.1) : ℝ) - G.spend x (Q d.1) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, spend, price, Rat.cast_sum]
  have hd : (∑ e ∈ G.lo, (G.c e : ℝ) * (1 - x e) * x e) =
      ∑ e ∈ G.lo, (G.c e : ℝ) * x e * (1 - x e) := by
    apply sum_congr rfl
    intro e _
    ring
  rw [mean_congr w (g := fun D => (G.price (Q D) : ℝ) - G.spend x (Q D)) (fun d _ => hQ d),
    mean_sub, hd] at hb
  refine ⟨hb, ?_⟩
  have hs : G.internalPrice x + G.spend x G.lo = G.z x := sum_sdiff (lo_subset_links G)
  obtain ⟨_, _, _, _, _, hk, hm, hz, _, _, _⟩ := degree_accounting G K x hx
  have hk' : (1 : ℝ) ≤ G.k := by exact_mod_cast hk
  have hz' : 0 < G.z x := by linarith only [hk', hm, hz]
  have hterm : (∑ e ∈ G.lo, (G.c e : ℝ) * x e * (1 - x e)) =
      G.spend x G.lo - ∑ e ∈ G.lo, (G.c e : ℝ) * (x e)^2 := by
    rw [spend, ← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    ring
  rw [hterm, delta, sub_mul, one_mul, div_mul_cancel₀ _ hz'.ne']
  linarith only [hs]

end
end BoundedWeights
