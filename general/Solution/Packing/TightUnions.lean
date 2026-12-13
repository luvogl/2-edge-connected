module

public import Solution.Packing.TightGroups
public import Solution.Exchanges.GraphicRank
import Solution.Graph.CutSums
import Mathlib.Tactic

/-! Any union of induced tight subgraphs has exactly twice its graphic rank
in arcs. Its components are themselves induced tight subgraphs. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem mem_insideArcs_iff (a : Arc G) (S : Shore G) :
    a ∈ G.insideArcs S ↔ (G.ends a.1).1 ∈ S ∧ (G.ends a.1).2 ∈ S := by
  obtain ⟨e,b⟩ := a
  cases b <;> simp only [insideArcs,mem_filter,mem_univ,true_and,arcEnds,Prod.swap,
    Bool.false_eq_true,ite_false,ite_true,and_comm]

theorem tight_joined {D : Arcs G} (hD : G.twoForests D) {S : Shore G} (hS : G.packingTight D S)
    {u v : V G} (hu : u ∈ S) (hv : v ∈ S) : G.joined (G.proj (D ∩ G.insideArcs S)) u v := by
  apply (joined_iff G _ _ _).mpr
  intro W hW
  have hc := (cut_eq_empty_iff G _ _).mp hW
  have hsplit : D ∩ G.insideArcs S =
      (D ∩ G.insideArcs (S ∩ W)) ∪ (D ∩ G.insideArcs (S \ W)) := by
    ext a
    simp only [mem_union,mem_inter,G.mem_insideArcs_iff,mem_sdiff]
    have he (ha : a ∈ D ∩ G.insideArcs S) :=
      hc a.1 (mem_image_of_mem Prod.fst ha)
    constructor
    · rintro ⟨ha,h₁,h₂⟩
      have hh := he (mem_inter.mpr ⟨ha,(G.mem_insideArcs_iff a S).mpr ⟨h₁,h₂⟩⟩)
      tauto
    · tauto
  have hdis : Disjoint (D ∩ G.insideArcs (S ∩ W)) (D ∩ G.insideArcs (S \ W)) := by
    rw [disjoint_left]
    intro a ha hb
    simp only [mem_inter,G.mem_insideArcs_iff,mem_sdiff] at ha hb
    exact hb.2.1.2 ha.2.1.2
  have hcS := hS.2
  rw [hsplit,card_union_of_disjoint hdis] at hcS
  have hsw : (S ∩ W).card + (S \ W).card = S.card := by
    exact card_inter_add_card_sdiff S W
  have noSplit {p q : V G} (hp : p ∈ S) (hq : q ∈ S) (hpW : p ∈ W) (hqW : q ∉ W) : False := by
    have h₁ : (S ∩ W).Nonempty := ⟨p,mem_inter.mpr ⟨hp,hpW⟩⟩
    have h₂ : (S \ W).Nonempty := ⟨q,mem_sdiff.mpr ⟨hq,hqW⟩⟩
    have hbound₁ := G.twoForests_internal_card hD (S ∩ W) h₁
    have hbound₂ := G.twoForests_internal_card hD (S \ W) h₂
    have hp₁ := card_pos.mpr h₁
    have hp₂ := card_pos.mpr h₂
    omega
  exact ⟨fun h => by_contra (noSplit hu hv h),fun h => by_contra (noSplit hv hu h)⟩

@[expose] def tightUnion (D : Arcs G) (U : Finset (Shore G)) : Arcs G :=
  U.biUnion fun S => D ∩ G.insideArcs S

theorem tightUnion_subset (D : Arcs G) (U : Finset (Shore G)) : G.tightUnion D U ⊆ D := by
  intro a ha
  obtain ⟨_,_,ha⟩ := mem_biUnion.mp ha
  exact (mem_inter.mp ha).1

theorem packingTight_singleton {D : Arcs G} (hD : G.twoForests D) (u : V G) :
    G.packingTight D {u} := by
  have h := G.twoForests_internal_card hD {u} (singleton_nonempty u)
  refine ⟨singleton_nonempty _,?_⟩
  rw [card_singleton,Nat.sub_self,Nat.mul_zero]
  exact Nat.eq_zero_of_le_zero (by simpa only [card_singleton,Nat.sub_self] using h)

theorem tightUnion_component {D : Arcs G} (hD : G.twoForests D) {U : Finset (Shore G)}
    (hU : ∀ S ∈ U, G.packingTight D S) (u : V G) :
    let A := G.tightUnion D U
    let C := G.component (G.proj A) u
    G.packingTight D C ∧ D ∩ G.insideArcs C ⊆ A := by
  classical
  dsimp only
  let A := G.tightUnion D U
  let C := G.component (G.proj A) u
  let cand := C.powerset.filter fun S =>
    u ∈ S ∧ G.packingTight D S ∧ D ∩ G.insideArcs S ⊆ A
  have hu : u ∈ C := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
  have hcand : cand.Nonempty := by
    have hs := G.packingTight_singleton hD u
    have he : D ∩ G.insideArcs {u} = ∅ := by simpa using hs.2
    exact ⟨{u},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hu),mem_singleton_self _,
      hs,by rw [he]; exact empty_subset _⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image cand Finset.card hcand
  obtain ⟨hSC,huS,hSt,hSA⟩ : S ⊆ C ∧ u ∈ S ∧ G.packingTight D S ∧ D ∩ G.insideArcs S ⊆ A :=
    ⟨mem_powerset.mp (mem_filter.mp hS).1,(mem_filter.mp hS).2⟩
  change G.packingTight D C ∧ D ∩ G.insideArcs C ⊆ A
  suffices he : S = C by exact ⟨he ▸ hSt,he ▸ hSA⟩
  apply Subset.antisymm hSC
  intro v hv
  by_contra hnv
  have hne : (G.cut (G.proj A) S).Nonempty := by
    by_contra! hcut
    exact hnv ((joined_iff G _ _ _).mp ((mem_component_iff G _ _ _).mp hv) _ hcut |>.mp huS)
  obtain ⟨e,he⟩ := hne
  obtain ⟨heA,hcross⟩ := (mem_cut_iff G _ _ _).mp he
  obtain ⟨a,ha,hae⟩ := mem_image.mp heA
  obtain ⟨T,hTU,haT⟩ := mem_biUnion.mp ha
  have heT : (G.ends e).1 ∈ T ∧ (G.ends e).2 ∈ T := by
    rw [← hae]
    exact (G.mem_insideArcs_iff a T).mp (mem_inter.mp haT).2
  have hside : ∃ p q : V G, p ∈ S ∧ p ∈ T ∧ q ∉ S ∧ q ∈ T := by
    by_cases hl : (G.ends e).1 ∈ S
    · exact ⟨_,_,hl,heT.1,fun h => hcross ⟨fun _ => h,fun _ => hl⟩,heT.2⟩
    · by_cases hr : (G.ends e).2 ∈ S
      · exact ⟨_,_,hr,heT.2,hl,heT.1⟩
      · exact False.elim (hcross ⟨fun h => (hl h).elim,fun h => (hr h).elim⟩)
  obtain ⟨p,q,hpS,hpT,hqS,hqT⟩ := hside
  have hTA : D ∩ G.insideArcs T ⊆ A := fun _ h => mem_biUnion.mpr ⟨T,hTU,h⟩
  have hTC : T ⊆ C := by
    intro w hw
    apply (mem_component_iff G _ _ _).mpr
    exact joined_trans G ((mem_component_iff G _ _ _).mp (hSC hpS))
      (joined_mono G (G.proj_mono hTA) (G.tight_joined hD (hU T hTU) hpT hw))
  obtain ⟨_,hWt,hW⟩ := G.packingTight_uncross hD hSt (hU T hTU) ⟨p,mem_inter.mpr ⟨hpS,hpT⟩⟩
  have hmax' := hmax (S ∪ T)
    (mem_filter.mpr ⟨mem_powerset.mpr (union_subset hSC hTC),mem_union_left _ huS,hWt,
      by rw [hW]; exact union_subset hSA hTA⟩)
  have heq := eq_of_subset_of_card_le subset_union_left hmax'
  exact hqS (heq.symm ▸ mem_union_right S hqT)

theorem tightUnion_card {r : V G} {D : Arcs G} (hD : G.packing r D)
    (U : Finset (Shore G)) (hU : ∀ S ∈ U, G.packingTight D S) :
    (G.tightUnion D U).card = 2 * G.graphicRank (G.tightUnion D U) := by
  let A := G.tightUnion D U
  let parts := G.components (G.proj A)
  have ht (C : Shore G) (hC : C ∈ parts) :
      G.packingTight D C ∧ D ∩ G.insideArcs C ⊆ A := by
    obtain ⟨u,rfl⟩ := (mem_components_iff G _ _).mp hC
    exact G.tightUnion_component (G.packing_twoForests hD) hU u
  have hpartition : parts.biUnion (fun C => D ∩ G.insideArcs C) = A := by
    ext a
    refine ⟨fun h => ?_,fun ha => ?_⟩
    · obtain ⟨C,hC,ha⟩ := mem_biUnion.mp h
      exact (ht C hC).2 ha
    · let u := (G.ends a.1).1
      refine mem_biUnion.mpr ⟨G.component (G.proj A) u,
        (mem_components_iff G _ _).mpr ⟨u,rfl⟩,mem_inter.mpr ⟨G.tightUnion_subset D U ha,?_⟩⟩
      exact (G.mem_insideArcs_iff a _).mpr ⟨(mem_component_iff G _ _ _).mpr (joined_refl G _ _),
        (mem_component_iff G _ _ _).mpr (joined_of_mem G (mem_image_of_mem Prod.fst ha))⟩
  have hd : (↑parts : Set (Shore G)).PairwiseDisjoint (fun C => D ∩ G.insideArcs C) := by
    intro X hX Y hY hne
    apply disjoint_left.mpr
    intro a ha hb
    exact disjoint_left.mp (G.components_disjoint _ X hX Y hY hne)
      ((G.mem_insideArcs_iff a X).mp (mem_inter.mp ha).2).1
      ((G.mem_insideArcs_iff a Y).mp (mem_inter.mp hb).2).1
  have hsize : ∑ C ∈ parts, C.card = G.n := by
    calc
      _ = (parts.biUnion id).card := (card_biUnion (t := id)
        (fun X hX Y hY hne => G.components_disjoint (G.proj A) X hX Y hY hne)).symm
      _ = G.n := by rw [G.components_biUnion]; simp
  have hsub : ∑ C ∈ parts, (C.card - 1) = G.n - parts.card := by
    have hs : (∑ C ∈ parts, (C.card - 1)) + parts.card = G.n := by
      calc
        _ = ∑ C ∈ parts, (C.card - 1 + 1) := by simp [sum_add_distrib]
        _ = ∑ C ∈ parts, C.card := sum_congr rfl fun C hC =>
          Nat.sub_add_cancel (card_pos.mpr (ht C hC).1.1)
        _ = G.n := hsize
    omega
  change A.card = 2 * (G.n - parts.card)
  rw [← hpartition,card_biUnion hd,← hsub,mul_sum]
  exact sum_congr rfl fun C hC => (ht C hC).1.2

end Graph
end WeightedECSS
