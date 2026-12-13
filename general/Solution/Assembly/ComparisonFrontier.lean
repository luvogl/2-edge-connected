module

public import Solution.Assembly.IntegralStates
public import Solution.Assembly.LabelOwners
import Solution.Frontier.PhysicalFrontier
import Mathlib.Tactic

/-! The first good cluster along each descending branch is a stop.
Singletons complete the partition, and all intervening owners are bad. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph Frontier

structure IntegralComparison where
  G : Graph
  d : Guide G
  u : Point G
  O : Edges G
  feasible : G.feasible O
  root : univ ∈ G.clusters d

namespace IntegralComparison
variable (a : IntegralComparison)

@[expose] def good (C : Shore a.G) : Prop := goodCluster a.G a.u a.O C

@[expose] def admissible (C : Shore a.G) : Finset (Shore a.G) :=
  (a.G.clusters a.d).filter fun F => F ⊂ C ∧ (F.card = 1 ∨ a.good F)

@[expose] def firstGood (C : Shore a.G) : Finset (Shore a.G) :=
  (a.admissible C).filter fun F => ¬ ∃ D ∈ a.admissible C, F ⊂ D

lemma firstGood_contains {C F : Shore a.G} (hF : F ∈ a.admissible C) :
    ∃ D ∈ a.firstGood C, F ⊆ D := by
  let S := (a.admissible C).filter fun D => F ⊆ D
  have hn : S.Nonempty := ⟨F,mem_filter.mpr ⟨hF,Subset.rfl⟩⟩
  obtain ⟨D,hD,hMax⟩ := S.exists_max_image Finset.card hn
  obtain ⟨hDA,hS⟩ := mem_filter.mp hD
  refine ⟨D,mem_filter.mpr ⟨hDA,?_⟩,hS⟩
  rintro ⟨W,hW,hDW⟩
  exact (card_lt_card hDW).not_ge (hMax W (mem_filter.mpr ⟨hW,hS.trans hDW.le⟩))

lemma firstGood_partition {C : Shore a.G} (hC : 2 ≤ C.card) : Partition C (a.firstGood C) := by
  refine ⟨?_,?_,?_⟩
  · ext v
    refine ⟨fun hm => ?_,fun hv => ?_⟩
    · obtain ⟨F,hF,hv⟩ := mem_biUnion.mp hm
      exact (mem_filter.mp (mem_filter.mp hF).1).2.1.le hv
    · have hL : ({v} : Shore a.G) ⊂ C := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hv,?_⟩
        intro hEq
        rw [← hEq,card_singleton] at hC
        omega
      obtain ⟨F,hF,hvF⟩ := a.firstGood_contains
        (mem_filter.mpr ⟨a.G.singleton_cluster a.d v,hL,Or.inl (card_singleton _)⟩)
      exact mem_biUnion.mpr ⟨F,hF,hvF (mem_singleton_self v)⟩
  · intro F hF D hD hNe
    obtain ⟨hF,hFM⟩ := mem_filter.mp hF
    obtain ⟨hD,hDM⟩ := mem_filter.mp hD
    rcases a.G.clusters_laminar (mem_filter.mp hF).1 (mem_filter.mp hD).1 with h | h | h
    · exact h
    · exact (hFM ⟨D,hD,Finset.ssubset_iff_subset_ne.mpr ⟨h,hNe⟩⟩).elim
    · exact (hDM ⟨F,hF,Finset.ssubset_iff_subset_ne.mpr ⟨h,hNe.symm⟩⟩).elim
  · intro F hF
    exact a.G.cluster_nonempty (mem_filter.mp (mem_filter.mp hF).1).1

lemma firstGood_frontier {C : Shore a.G} (hC : 2 ≤ C.card) (hGood : a.good C)
    (table : List (State a.G))
    (available : ∀ F ∈ a.admissible C, 1 < F.card → ∃ t ∈ table, t.cluster = F ∧ t.exits = a.G.cut a.O F) :
    a.G.frontier a.d C (a.G.cut a.O C) table (a.firstGood C) := by
  have P := a.firstGood_partition hC
  refine ⟨P.covers,P.disjoint,fun F hF => ?_⟩
  have hA := (mem_filter.mp hF).1
  obtain ⟨hc,hs,h⟩ := mem_filter.mp hA
  refine ⟨hs,hc,?_⟩
  by_cases hn : F.card = 1
  · exact Or.inl hn
  · have hN := (P.nonempty _ hF).card_pos
    obtain ⟨t,ht,hCl,hE⟩ := available F hA (by omega)
    exact Or.inr ⟨t,ht,comparison_can_stop a.feasible hGood hs hc (h.resolve_left hn) hCl hE⟩

lemma inter_owner {C : Shore a.G} (hC : C ∈ a.G.clusters a.d) (hN : 2 ≤ C.card)
    {e : E a.G} (he : e ∈ a.G.interCluster C (a.firstGood C)) :
    a.G.labelOwner a.d e = C ∨ ¬ a.good (a.G.labelOwner a.d e) := by
  let A := a.G.labelOwner a.d e
  have hC' := (mem_filter.mp he).1
  have hSub : A ⊆ C := (a.G.owner_spec a.d a.root e).2 C (mem_filter.mpr ⟨hC,hC'⟩)
  by_cases h : A = C
  · exact Or.inl h
  · refine Or.inr fun hG => ?_
    have hA : A ∈ a.admissible C := mem_filter.mpr
      ⟨a.G.owner_mem a.d a.root e,Finset.ssubset_iff_subset_ne.mpr ⟨hSub,h⟩,Or.inr hG⟩
    obtain ⟨F,hF,hAF⟩ := a.firstGood_contains hA
    have hIn := (cut_internal_mono (Subset.rfl : (univ : Edges a.G) ⊆ univ) hAF) (a.G.owner_internal a.d a.root e)
    exact ((a.firstGood_partition hN).inter_iff_no_containing hC').mp he ⟨F,hF,hIn⟩

end IntegralComparison
end WeightedECSS.Assembly
