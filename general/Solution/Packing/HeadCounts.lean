module

public import Solution.Flow.EnteringArcs
public import Solution.Exchanges.RankDefect
import Mathlib.Tactic

/-! The head equations of rooted trees and their internal arc counts. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

@[expose] def headIn (S : Shore G) : Arcs G := univ.filter fun a => (G.arcEnds a).2 ∈ S

theorem heads_disjoint {u v : V G} (h : u ≠ v) : Disjoint (G.heads u) (G.heads v) := by
  apply disjoint_left.mpr
  intro a hu hv
  exact h ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)

theorem heads_biUnion (S : Shore G) : S.biUnion G.heads = G.headIn S := by
  ext a
  simp only [mem_biUnion,heads,headIn,mem_filter,mem_univ,true_and]
  simp

theorem sum_heads (y : Arc G → ℝ) (S : Shore G) :
    (∑ v ∈ S, ∑ a ∈ G.heads v, y a) = ∑ a ∈ G.headIn S, y a := by
  rw [← G.heads_biUnion S]
  symm
  apply sum_biUnion
  exact fun v _ w _ h => G.heads_disjoint h

theorem sum_all_heads (y : Arc G → ℝ) :
    (∑ v, ∑ a ∈ G.heads v, y a) = ∑ a, y a := by
  rw [G.sum_heads y univ]
  simp [headIn]

theorem card_headIn (A : Arcs G) (S : Shore G) :
    (A ∩ G.headIn S).card = ∑ v ∈ S, (A ∩ G.heads v).card := by
  have he : A ∩ G.headIn S = S.biUnion (fun v => A ∩ G.heads v) := by
    ext a
    simp only [mem_inter,mem_biUnion,heads,headIn,mem_filter,mem_univ,true_and]
    constructor
    · exact fun ⟨ha,hv⟩ => ⟨(G.arcEnds a).2,hv,ha,rfl⟩
    · rintro ⟨v,hv,ha,rfl⟩
      exact ⟨ha,hv⟩
  rw [he]
  apply card_biUnion
  intro u _ v _ h
  exact (G.heads_disjoint h).mono inter_subset_right inter_subset_right

theorem card_all_heads (A : Arcs G) :
    (∑ v, (A ∩ G.heads v).card) = A.card := by
  rw [← G.card_headIn A univ]
  simp [headIn]

theorem headIn_partition (A : Arcs G) (S : Shore G) :
    A ∩ G.headIn S = (A ∩ G.insideArcs S) ∪ enteringArcs G A S := by
  ext a
  simp only [headIn,insideArcs,mem_inter,mem_filter,mem_univ,true_and,mem_union,mem_enteringArcs]
  by_cases h : (G.arcEnds a).1 ∈ S <;> simp [h]

theorem card_headIn_partition (A : Arcs G) (S : Shore G) :
    (A ∩ G.headIn S).card = (A ∩ G.insideArcs S).card + (enteringArcs G A S).card := by
  rw [G.headIn_partition A S,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro a ha hb
  exact ((mem_enteringArcs G A S a).mp hb).2.1 (mem_filter.mp (mem_inter.mp ha).2).2.1

theorem headIn_sum_partition (y : Arc G → ℝ) (S : Shore G) :
    (∑ a ∈ G.headIn S, y a) =
      (∑ a ∈ G.insideArcs S, y a) +
        directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) y S := by
  have he := G.headIn_partition univ S
  rw [univ_inter,univ_inter] at he
  rw [he,sum_union]
  · unfold directedCutValue
    rw [← sum_filter]
    rfl
  · apply disjoint_left.mpr
    intro a ha hb
    exact ((mem_enteringArcs G univ S a).mp hb).2.1 (mem_filter.mp ha).2.1

theorem sum_arcIndicator (A B : Arcs G) :
    (∑ a ∈ B, G.arcIndicator A a) = ((A ∩ B).card : ℝ) := by
  unfold arcIndicator
  rw [← sum_filter]
  have h : B.filter (· ∈ A) = A ∩ B := by ext a; simp [and_comm]
  rw [h]
  simp

theorem sum_except_root {M : Type} [AddCommMonoid M] (S : Shore G) (r : V G) (k : M) :
    (∑ v ∈ S, if v = r then 0 else k) = (S.erase r).card • k := by
  calc
    _ = ∑ v ∈ S, if v ≠ r then k else 0 :=
      sum_congr rfl fun v _ => by by_cases h : v = r <;> simp [h]
    _ = _ := by
      rw [← sum_filter]
      have h : S.filter (· ≠ r) = S.erase r := by ext v; simp [and_comm]
      rw [h,sum_const]

private theorem outTree_head_lower {r : V G} {A : Arcs G} (hA : G.outTree r A) (v : V G) :
    (if v = r then 0 else 1) ≤ (A ∩ G.heads v).card := by
  by_cases hv : v = r
  · simp [hv]
  · rw [ite_eq_right hv]
    obtain ⟨a,ha,_,hhead⟩ := hA.2 {v} (singleton_nonempty v) (by simpa using Ne.symm hv)
    exact card_pos.mpr ⟨a,mem_inter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,mem_singleton.mp hhead⟩⟩⟩

theorem outTree_heads {r : V G} {A : Arcs G} (hA : G.outTree r A) (v : V G) :
    (A ∩ G.heads v).card = if v = r then 0 else 1 := by
  classical
  have he : (∑ v : V G, if v = r then (0 : ℕ) else 1) = G.n - 1 := by
    rw [G.sum_except_root univ r (1 : ℕ), card_erase_of_mem (mem_univ r)]
    simp
  refine le_antisymm ?_ (G.outTree_head_lower hA v)
  by_contra! h
  have hlt : (∑ v : V G, if v = r then (0 : ℕ) else 1) <
      ∑ v, (A ∩ G.heads v).card :=
    sum_lt_sum (fun w _ => G.outTree_head_lower hA w) ⟨v,mem_univ _,h⟩
  rw [G.card_all_heads A,hA.1,he] at hlt
  exact (lt_irrefl _ hlt)

theorem outTree_internal_card {r : V G} {A : Arcs G} (hA : G.outTree r A) :
    G.arcForest A := by
  intro S hs
  have hcount := G.card_headIn A S
  have hsplit := G.card_headIn_partition A S
  have he : (∑ v ∈ S, if v = r then (0 : ℕ) else 1) = (S.erase r).card := by
    rw [G.sum_except_root S r (1 : ℕ)]
    simp
  simp only [G.outTree_heads hA,he] at hcount
  by_cases hr : r ∈ S
  · rw [card_erase_of_mem hr] at hcount
    omega
  · rw [erase_eq_of_notMem hr] at hcount
    have hc : 0 < (enteringArcs G A S).card := by
      obtain ⟨a,ha,hl,hh⟩ := hA.2 S hs hr
      exact card_pos.mpr ⟨a,(mem_enteringArcs G A S a).mpr ⟨ha,hl,hh⟩⟩
    omega

theorem packing_heads {r : V G} {A : Arcs G} (hA : G.packing r A) (v : V G) :
    (A ∩ G.heads v).card = if v = r then 0 else 2 := by
  obtain ⟨P,Q,hP,hQ,hd,rfl⟩ := hA
  rw [union_inter_distrib_right,card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left),
    G.outTree_heads hP,G.outTree_heads hQ]
  split <;> simp_all

theorem packing_twoForests {r : V G} {A : Arcs G} (hA : G.packing r A) : G.twoForests A := by
  obtain ⟨P,Q,hP,hQ,hd,rfl⟩ := hA
  exact ⟨P,Q,G.outTree_internal_card hP,G.outTree_internal_card hQ,hd,rfl⟩

theorem twoForests_internal_card {A : Arcs G} (hA : G.twoForests A) (S : Shore G) (hs : S.Nonempty) :
    (A ∩ G.insideArcs S).card ≤ 2 * (S.card-1) := by
  obtain ⟨P,Q,hP,hQ,hd,rfl⟩ := hA
  rw [union_inter_distrib_right,card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
  have hp := hP S hs
  have hq := hQ S hs
  omega

end Graph
end WeightedECSS
