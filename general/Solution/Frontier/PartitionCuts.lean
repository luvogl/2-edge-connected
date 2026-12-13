module

public import Solution.Graph.Connectivity
public import Solution.Frontier.AttachmentNetwork
import Mathlib.Tactic

/-! Lift cuts from a partition of a cluster and detect which members split. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

variable {G : Graph}

structure Partition (C : Shore G) (members : Finset (Shore G)) : Prop where
  covers : members.biUnion id = C
  disjoint : ∀ F ∈ members, ∀ D ∈ members, F ≠ D → Disjoint F D
  nonempty : ∀ F ∈ members, F.Nonempty

lemma Partition.inside {C : Shore G} {members : Finset (Shore G)} (h : Partition C members)
    {F : Shore G} (hF : F ∈ members) : F ⊆ C := by
  intro v hv
  have hm : v ∈ members.biUnion id := mem_biUnion.mpr ⟨F,hF,hv⟩
  rwa [h.covers] at hm

lemma Partition.owner {C : Shore G} {members : Finset (Shore G)} (h : Partition C members)
    {v : V G} (hv : v ∈ C) : ∃ F ∈ members, v ∈ F := by
  rw [← h.covers] at hv
  exact mem_biUnion.mp hv

lemma Partition.cut_owner {C : Shore G} {members : Finset (Shore G)} (h : Partition C members)
    {F : Shore G} (hF : F ∈ members) {U : Finset (Shore G)} (hU : U ⊆ members) {v : V G} (hv : v ∈ F) :
    v ∈ U.biUnion id ↔ F ∈ U := by
  refine ⟨?_,fun h => mem_biUnion.mpr ⟨F,h,hv⟩⟩
  intro hx
  obtain ⟨D,hD,hd⟩ := mem_biUnion.mp hx
  by_contra hn
  exact disjoint_left.mp (h.disjoint F hF D (hU hD) (fun he => hn (he.symm ▸ hD))) hv hd

@[expose] def splitMembers (members : Finset (Shore G)) (S : Shore G) : Finset (Shore G) :=
  members.filter fun F => (S ∩ F).Nonempty ∧ ¬ F ⊆ S

lemma split_card_member {members : Finset (Shore G)} {S F : Shore G} (h : F ∈ splitMembers members S) : 1 < F.card := by
  obtain ⟨⟨v,hv⟩,hne⟩ := (mem_filter.mp h).2
  obtain ⟨w,hw,hw'⟩ := not_subset.mp hne
  exact one_lt_card.mpr ⟨v,(mem_inter.mp hv).2,w,hw,fun he => hw' (he ▸ (mem_inter.mp hv).1)⟩

lemma not_split {members : Finset (Shore G)} {S F : Shore G} (hF : F ∈ members)
    (hn : F ∉ splitMembers members S) : F ⊆ S ∨ Disjoint F S := by
  by_contra! h
  apply hn
  have hI : (S ∩ F).Nonempty := by
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp h.2
    exact ⟨v,mem_inter.mpr ⟨hv',hv⟩⟩
  exact mem_filter.mpr ⟨hF,hI,h.1⟩

lemma split_shore {members : Finset (Shore G)} {S F : Shore G} (h : F ∈ splitMembers members S) :
    S ∩ F ⊂ F ∧ (S ∩ F).Nonempty := by
  have hS := (mem_filter.mp h).2
  exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,fun he => hS.2 (he ▸ inter_subset_left)⟩,hS.1⟩

lemma Partition.no_splits {C : Shore G} {members : Finset (Shore G)} (h : Partition C members)
    {S : Shore G} (hS : S ⊆ C) (hNone : splitMembers members S = ∅) :
    (members.filter fun F => F ⊆ S).biUnion id = S := by
  ext v
  simp only [mem_biUnion,mem_filter,id_eq]
  refine ⟨fun ⟨F,hF,hv⟩ => hF.2 hv,fun hv => ?_⟩
  obtain ⟨F,hF,hvF⟩ := h.owner (hS hv)
  have he := not_split hF (fun he => notMem_empty _ (hNone ▸ he))
  exact ⟨F,⟨hF,he.resolve_right fun he => disjoint_left.mp he hvF hv⟩,hvF⟩

lemma Partition.one_split {C : Shore G} {members : Finset (Shore G)} (h : Partition C members)
    {S F : Shore G} (hS : S ⊆ C) (hOnly : splitMembers members S = {F}) :
    ((members.erase F).filter fun D => D ⊆ S).biUnion id = S \ F := by
  have hF : F ∈ members := (mem_filter.mp (hOnly.symm ▸ mem_singleton_self F)).1
  ext v
  simp only [mem_biUnion,mem_filter,mem_erase,id_eq,mem_sdiff]
  refine ⟨fun ⟨D,hD,hv⟩ => ⟨hD.2 hv,fun hvF => disjoint_left.mp (h.disjoint D hD.1.2 F hF hD.1.1) hv hvF⟩,
    fun ⟨hv,hn⟩ => ?_⟩
  obtain ⟨D,hD,hvD⟩ := h.owner (hS hv)
  have hd : D ≠ F := fun he => hn (he ▸ hvD)
  have he := not_split hD (fun he => hd (mem_singleton.mp (hOnly ▸ he)))
  exact ⟨D,⟨⟨hd,hD⟩,he.resolve_right fun he => disjoint_left.mp he hvD hv⟩,hvD⟩

lemma cut_internal_inter (A : Edges G) {F S : Shore G} (h : A ⊆ G.internal univ F) :
    G.cut A (S ∩ F) = G.cut A S := by
  ext e
  simp only [mem_cut_iff,mem_inter]
  constructor <;> intro he
  all_goals
    have hEnds := (mem_filter.mp (h he.1)).2
    simpa only [hEnds.1,hEnds.2,and_true] using he

lemma member_purchases_disjoint {A B : Edges G} {F D : Shore G} (hd : Disjoint F D)
    (hA : A ⊆ G.internal univ F) (hB : B ⊆ G.internal univ D) : Disjoint A B :=
  disjoint_left.mpr fun _ he hf => disjoint_left.mp hd (mem_filter.mp (hA he)).2.1 (mem_filter.mp (hB hf)).2.1

lemma virtualCross_le_one (G : Graph) (X : Edges G) (S : Shore G) : G.virtualCross X S ≤ 1 := by
  simp only [virtualCross]
  split <;> omega

lemma cut_internal_mono {A B : Edges G} {C D : Shore G} (h : A ⊆ B) (hCD : C ⊆ D) :
    G.internal A C ⊆ G.internal B D := fun _ hE => by
  obtain ⟨he,h₁,h₂⟩ := mem_filter.mp hE
  exact mem_filter.mpr ⟨h he,hCD h₁,hCD h₂⟩

lemma cut_complement (G : Graph) (A : Edges G) (S : Shore G) : G.cut A (univ \ S) = G.cut A S := by
  ext e
  simp only [mem_cut_iff, mem_sdiff,mem_univ,true_and]
  tauto

end WeightedECSS.Frontier
