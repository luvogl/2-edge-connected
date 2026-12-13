module

public import Solution.Assembly.HierarchyTree
import Solution.Frontier.PartitionCuts
import Mathlib.Tactic

/-! The sum of the merge prices, each with multiplicity arity minus
one, is the minimum spanning tree cost at the guide prices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph Frontier

variable {G : Graph} {d : Guide G} (T : ThresholdTree G d)

lemma child_card_sum {C : Shore G} (P : Partition C (G.children d C)) :
    ∑ F ∈ G.children d C,F.card = C.card := by
  rw [← card_biUnion (fun _ hF _ hD hNe => P.disjoint _ hF _ hD hNe)]
  exact congrArg Finset.card P.covers

lemma tree_owned_card (hRoot : univ ∈ G.clusters d) (hLoop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    {C : Shore G} (hC : C ∈ G.clusters d) :
    (T.tree ∩ G.owned d C).card = (G.children d C).card-1 := by
  by_cases hn : 1 < C.card
  · let F := G.children d C
    let B := F.biUnion (G.internal T.tree)
    let A := T.tree ∩ G.owned d C
    have P := G.children_partition d hC hn
    have hSet : G.internal T.tree C = A ∪ B := by
      ext e
      refine ⟨?_,?_⟩
      · intro he
        have hI : e ∈ G.internal univ C := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
        by_cases h : ∃ U ∈ F, e ∈ G.internal univ U
        · obtain ⟨U,hU,hE⟩ := h
          exact mem_union_right _ (mem_biUnion.mpr ⟨U,hU,mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp hE).2⟩⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_filter.mp he).1,(G.owned_iff d hRoot hC).mpr ⟨hI,h⟩⟩)
      · intro he
        rcases mem_union.mp he with he | he
        · exact mem_filter.mpr ⟨(mem_inter.mp he).1,
            (mem_filter.mp (G.owned_internal d hRoot (mem_inter.mp he).2)).2⟩
        · obtain ⟨U,hU,hE⟩ := mem_biUnion.mp he
          exact cut_internal_mono Subset.rfl (P.inside hU) hE
    have hDis : Disjoint A B := by
      apply disjoint_left.mpr
      intro e he hf
      obtain ⟨U,hU,hE⟩ := mem_biUnion.mp hf
      exact ((G.owned_iff d hRoot hC).mp (mem_inter.mp he).2).2
        ⟨U,hU,cut_internal_mono (subset_univ T.tree) Subset.rfl hE⟩
    have hB : B.card = ∑ U ∈ F,(G.internal T.tree U).card :=
      card_biUnion (fun _ hU _ hW hNe => member_purchases_disjoint
        (P.disjoint _ hU _ hW hNe) (cut_internal_mono (subset_univ _) Subset.rfl)
          (cut_internal_mono (subset_univ _) Subset.rfl))
    have hSum : B.card + F.card = C.card := by
      have h : (∑ U ∈ F,((G.internal T.tree U).card+1)) = C.card := by
        rw [← child_card_sum P]
        apply sum_congr rfl
        intro U hU
        exact T.internal_card (mem_filter.mp hU).1
      rw [sum_add_distrib] at h
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,← hB] using h
    have h := T.internal_card hC
    rw [hSet,card_union_of_disjoint hDis] at h
    change A.card = F.card-1
    omega
  · have hEmpty : T.tree ∩ G.owned d C = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have h := G.owner_large d hRoot hLoop e
      have hEq : G.labelOwner d e = C := (mem_filter.mp (mem_inter.mp he).2).2
      rw [hEq] at h
      exact hn h
    simp [hEmpty,G.singleton_no_children d (Nat.le_of_not_gt hn)]

@[expose] def hierarchyWeight (G : Graph) (d : Guide G) : ℝ :=
  ∑ C ∈ G.clusters d,G.clusterPrice d C * ((G.children d C).card-1 : ℕ)

lemma sum_label_owners (hRoot : univ ∈ G.clusters d) (A : Edges G) (f : E G → ℝ) :
    (∑ e ∈ A,f e) = ∑ C ∈ G.clusters d,∑ e ∈ A ∩ G.owned d C,f e := by
  have he (C : Shore G) : A ∩ G.owned d C = A.filter (fun e => G.labelOwner d e = C) := by
    ext e
    simp only [Graph.owned,mem_inter,mem_filter,mem_univ,true_and]
  simp_rw [he,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_ite_eq]
  simp [G.owner_mem d hRoot e]

lemma tree_weight (hRoot : univ ∈ G.clusters d) (hLoop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) :
    G.mass (fun e => (d e : ℝ)) T.tree = hierarchyWeight G d := by
  unfold mass hierarchyWeight
  rw [sum_label_owners hRoot]
  apply sum_congr rfl
  intro C hC
  have hPrice (e : E G) (he : e ∈ T.tree ∩ G.owned d C) : (d e : ℝ) = G.clusterPrice d C :=
    (T.owned_at_birth hRoot hLoop (mem_inter.mp he).1).trans
      (congrArg (G.clusterPrice d) (mem_filter.mp (mem_inter.mp he).2).2)
  calc
    _ = ∑ _ ∈ T.tree ∩ G.owned d C,G.clusterPrice d C := sum_congr rfl hPrice
    _ = _ := by rw [sum_const,nsmul_eq_mul,tree_owned_card T hRoot hLoop hC,mul_comm]

include T in
lemma mst_weight (hn : 0 < G.n) (hd : ∀ e, 0 ≤ d e) (hRoot : univ ∈ G.clusters d)
    (hLoop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) :
    G.mst d = hierarchyWeight G d := by
  rw [← tree_weight T hRoot hLoop]
  unfold mst
  apply IsLeast.csInf_eq
  refine ⟨⟨T.tree,T.isTree,?_⟩,?_⟩
  · simp [mass,cost,Rat.cast_sum]
  · rintro w ⟨S,hS,rfl⟩
    simpa [mass,cost,Rat.cast_sum] using T.min_mass hn hd hS

end WeightedECSS.Assembly
