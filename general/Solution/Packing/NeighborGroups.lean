module

public import Solution.Packing.ExposedDirections
import Solution.Flow.BalancedCycle
import Mathlib.Tactic

/-! Any adjacent exchange removes at most one arc from each tight group. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem neighbor_removed_group_injective {r : V G} {D N : Arcs G} (h : G.neighbor r D N) :
    Set.InjOn (G.tightGroup h.1 h.1) (↑(D \ N) : Set (Arc G)) := by
  classical
  let grp := G.tightGroup h.1 h.2.1
  let hd (a : Arc G) := (G.arcEnds a).2
  let tail (a : Arc G) : Shore G ⊕ V G :=
    if a ∈ D then Sum.inl (grp a) else Sum.inr (hd a)
  let head (a : Arc G) : Shore G ⊕ V G :=
    if a ∈ D then Sum.inr (hd a) else Sum.inl (grp a)
  let F := (D \ N) ∪ (N \ D)
  let diff (C : Arcs G) (a : Arc G) := G.arcIndicator (C \ D) a - G.arcIndicator (C ∩ D) a
  have diff_all (a : Arc G) : diff F a = G.arcIndicator N a - G.arcIndicator D a := by
    by_cases hD : a ∈ D <;> by_cases hN : a ∈ N <;>
      simp [F,diff,arcIndicator,hD,hN]
  have sum_group (C : Arcs G) (S : Shore G) :
      (∑ a ∈ G.groupArcs h.1 h.2.1 S, diff C a) =
        ((C.filter (head · = Sum.inl S)).card : ℝ) - (C.filter (tail · = Sum.inl S)).card := by
    have hh : C.filter (head · = Sum.inl S) = (C \ D) ∩ G.groupArcs h.1 h.2.1 S := by
      ext a
      by_cases ha : a ∈ D <;> simp [head,groupArcs,grp,ha]
    have ht : C.filter (tail · = Sum.inl S) = (C ∩ D) ∩ G.groupArcs h.1 h.2.1 S := by
      ext a
      by_cases ha : a ∈ D <;> simp [tail,groupArcs,grp,ha]
    rw [hh,ht]
    simp only [diff,sum_sub_distrib,G.sum_arcIndicator]
  have sum_head (C : Arcs G) (v : V G) :
      (∑ a ∈ G.heads v, diff C a) =
        ((C.filter (tail · = Sum.inr v)).card : ℝ) - (C.filter (head · = Sum.inr v)).card := by
    have ht : C.filter (tail · = Sum.inr v) = (C \ D) ∩ G.heads v := by
      ext a
      by_cases ha : a ∈ D <;> simp [tail,heads,hd,ha]
    have hh : C.filter (head · = Sum.inr v) = (C ∩ D) ∩ G.heads v := by
      ext a
      by_cases ha : a ∈ D <;> simp [head,heads,hd,ha]
    rw [ht,hh]
    simp only [diff,sum_sub_distrib,G.sum_arcIndicator]
  have hgrp (S : Shore G) : ∑ a ∈ G.groupArcs h.1 h.2.1 S, diff F a = 0 := by
    apply G.group_sums_of_inside_sums h.1 h.2.1
    intro T hT
    have he := hT.1.2.trans hT.2.2.symm
    simp [diff_all,sum_sub_distrib,G.sum_arcIndicator,he]
  have hv (v : V G) : ∑ a ∈ G.heads v, diff F a = 0 := by
    simp only [diff_all,sum_sub_distrib,G.sum_arcIndicator,G.packing_heads h.1,
      G.packing_heads h.2.1,sub_self]
  have hbal (v : Shore G ⊕ V G) :
      (F.filter (tail · = v)).card = (F.filter (head · = v)).card := by
    rcases v with S | v
    · have he := hgrp S
      rw [sum_group] at he
      exact_mod_cast (sub_eq_zero.mp he).symm
    · have he := hv v
      rw [sum_head] at he
      exact_mod_cast (sub_eq_zero.mp he)
  have hF : F.Nonempty := by
    by_contra! hF
    apply h.2.2.1
    ext a
    have hnot : a ∉ F := by simp [hF]
    simp only [F,mem_union,mem_sdiff] at hnot
    tauto
  obtain ⟨C,hC,hne,hcycle⟩ := exists_balanced_cycle tail head F hF hbal
  have hbox (a : Arc G) (he : G.arcIndicator D a = G.arcIndicator N a) : diff C a = 0 := by
    have hnot : a ∉ C := by
      intro ha
      have ha' := hC ha
      simp only [F,mem_union,mem_sdiff] at ha'
      rcases ha' with ⟨hD,hN⟩ | ⟨hN,hD⟩ <;> norm_num [arcIndicator,hD,hN] at he
    simp [diff,arcIndicator,hnot]
  have hhead (v : V G) : ∑ a ∈ G.heads v, diff C a = 0 := by
    rw [sum_head,(hcycle (Sum.inr v)).1,sub_self]
  have hint (S : Shore G) (hS : G.commonTight D N S) :
      ∑ a ∈ G.insideArcs S, diff C a = 0 := by
    apply G.inside_sums_of_group_sums h.1 h.2.1 _ _ hS
    intro T
    rw [sum_group,(hcycle (Sum.inl T)).1,sub_self]
  obtain ⟨t,ht,hp,hm⟩ := G.midpoint_two_sided_rows h.1 h.2.1 (diff C) hbox hhead hint
  obtain ⟨k,hk⟩ := G.exposed_midpoint_direction h (diff C) ht hp hm
  have hkne : k ≠ 0 := by
    obtain ⟨a,ha⟩ := hne
    have he := hk a
    by_cases hD : a ∈ D <;> simp [diff,arcIndicator,ha,hD] at he <;>
      intro hzero <;> norm_num [hzero] at he
  have hFC : F ⊆ C := by
    intro a ha
    by_contra hnot
    have he := hk a
    simp only [F,mem_union,mem_sdiff] at ha
    rcases ha with ⟨hD,hN⟩ | ⟨hN,hD⟩ <;>
      simp [diff,arcIndicator,hnot,hD,hN,eq_comm (a := (0 : ℝ)),hkne] at he
  intro a ha b hb he
  change a ∈ D \ N at ha
  change b ∈ D \ N at hb
  have hh := G.tightGroup_refines h.1 h.2.1 he
  have ham : a ∈ C.filter (tail · = Sum.inl (grp a)) :=
    mem_filter.mpr ⟨hFC (mem_union_left _ ha),by simp [tail,(mem_sdiff.mp ha).1]⟩
  have hbm : b ∈ C.filter (tail · = Sum.inl (grp a)) :=
    mem_filter.mpr ⟨hFC (mem_union_left _ hb),by simpa [tail,(mem_sdiff.mp hb).1,grp] using hh.symm⟩
  exact card_le_one.mp (hcycle (Sum.inl (grp a))).2 a ham b hbm

end Graph
end WeightedECSS
