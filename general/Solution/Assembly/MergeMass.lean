module

public import Solution.Assembly.HierarchyWeights
import Solution.Frontier.PartitionCuts
import Mathlib.Tactic

/-! Sum the incidence identity at the children of a cluster. Boundary
labels contribute once and interchild labels contribute twice. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph Frontier

variable {G : Graph} {d : Guide G} (y : Point G)

@[expose] def cutSlack (G : Graph) (y : Point G) (C : Shore G) : ℝ :=
  G.mass y (G.cut univ C) / 2 - 1

@[expose] def ownMass (G : Graph) (d : Guide G) (y : Point G) (C : Shore G) : ℝ :=
  G.mass y (G.owned d C)

private def borderIndicator (e : E G) (C : Shore G) : ℝ := if e ∈ G.cut univ C then 1 else 0
private def insideIndicator (e : E G) (C : Shore G) : ℝ := if e ∈ G.internal univ C then 1 else 0
private def vertexIndicator (v : V G) (C : Shore G) : ℝ := if v ∈ C then 1 else 0

private lemma indicator_cut (e : E G) (C : Shore G) :
    borderIndicator e C = vertexIndicator (G.ends e).1 C + vertexIndicator (G.ends e).2 C -
      2 * insideIndicator e C := by
  by_cases h₁ : (G.ends e).1 ∈ C <;> by_cases h₂ : (G.ends e).2 ∈ C <;>
    simp [borderIndicator,insideIndicator,vertexIndicator,cut,internal,h₁,h₂] <;> norm_num

private lemma vertex_total {C : Shore G} {F : Finset (Shore G)} (P : Partition C F) (v : V G) :
    (∑ A ∈ F,vertexIndicator v A) = vertexIndicator v C := by
  by_cases h : v ∈ C
  · obtain ⟨A,hA,hv⟩ := P.owner h
    have hEq (B : Shore G) (hB : B ∈ F) : v ∈ B ↔ B = A := by
      refine ⟨fun hm => ?_,fun e => e.symm ▸ hv⟩
      by_contra hn
      exact disjoint_left.mp (P.disjoint B hB A hA hn) hm hv
    have hSum : (∑ B ∈ F,vertexIndicator v B) = ∑ B ∈ F,if B = A then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro B hB
      by_cases h : B = A
      · simp [vertexIndicator,h,hv]
      · simp [vertexIndicator,h,(hEq B hB).not.mpr h]
    rw [hSum,sum_ite_eq',if_pos hA,vertexIndicator,if_pos h]
  · have hs : ∀ B ∈ F, vertexIndicator v B = 0 := fun B hB =>
      if_neg (fun hm => h (P.inside hB hm))
    rw [sum_eq_zero hs,vertexIndicator,if_neg h]

private lemma inside_total {C : Shore G} {F : Finset (Shore G)} (P : Partition C F) (e : E G) :
    (∑ A ∈ F,insideIndicator e A) = insideIndicator e C -
      (if e ∈ G.interCluster C F then (1 : ℝ) else 0) := by
  by_cases hC : e ∈ G.internal univ C
  · by_cases hI : e ∈ G.interCluster C F
    · have hNo := (P.inter_iff_no_containing hC).mp hI
      have h : (∑ A ∈ F,insideIndicator e A) = 0 := sum_eq_zero
        (fun A hA => if_neg (fun h => hNo ⟨A,hA,h⟩))
      rw [h,insideIndicator,ite_eq_left hC,ite_eq_left hI,sub_self]
    · have hh := not_not.mp (fun h => hI ((P.inter_iff_no_containing hC).mpr h))
      obtain ⟨A,hA,hE⟩ := hh
      have hEq (B : Shore G) (hB : B ∈ F) : e ∈ G.internal univ B ↔ B = A := by
        refine ⟨fun hm => ?_,fun h => h.symm ▸ hE⟩
        by_contra hn
        exact disjoint_left.mp (P.disjoint B hB A hA hn) (mem_filter.mp hm).2.1 (mem_filter.mp hE).2.1
      have hSum : (∑ B ∈ F,insideIndicator e B) = ∑ B ∈ F,if B = A then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro B hB
        by_cases h : B = A
        · simp [insideIndicator,h,hE]
        · simp [insideIndicator,h,(hEq B hB).not.mpr h]
      rw [hSum,sum_ite_eq',if_pos hA,insideIndicator,if_pos hC,if_neg hI,sub_zero]
  · have hn : e ∉ G.interCluster C F := fun he => hC (mem_filter.mp he).1
    have hs : ∀ B ∈ F, insideIndicator e B = 0 := fun B hB =>
      if_neg (fun hm => hC (cut_internal_mono Subset.rfl (P.inside hB) hm))
    rw [sum_eq_zero hs,insideIndicator,if_neg hC,if_neg hn,sub_zero]

lemma boundary_sum {C : Shore G} {F : Finset (Shore G)} (P : Partition C F) :
    (∑ D ∈ F,G.mass y (G.cut univ D)) = G.mass y (G.cut univ C) + 2 * G.mass y (G.interCluster C F) := by
  have mass_eq (B : Edges G) : G.mass y B = ∑ e : E G, (if e ∈ B then (1 : ℝ) else 0) * y e := by
    have he : (univ : Edges G).filter (fun e => e ∈ B) = B := by ext e; simp
    rw [mass,← he,sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases h : e ∈ B <;> simp [h]
  simp_rw [mass_eq]
  rw [sum_comm,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  change (∑ D ∈ F,borderIndicator e D * y e) =
    borderIndicator e C * y e + 2 * ((if e ∈ G.interCluster C F then (1 : ℝ) else 0) * y e)
  rw [← sum_mul]
  have h : (∑ D ∈ F,borderIndicator e D) =
      borderIndicator e C + 2 * (if e ∈ G.interCluster C F then (1 : ℝ) else 0) := by
    simp_rw [indicator_cut]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,vertex_total P,vertex_total P,inside_total P]
    ring
  rw [h]
  ring

lemma owned_eq_inter (hRoot : univ ∈ G.clusters d) {C : Shore G} (hC : C ∈ G.clusters d)
    (hN : 1 < C.card) : G.owned d C = G.interCluster C (G.children d C) := by
  ext e
  have P := G.children_partition d hC hN
  rw [G.owned_iff d hRoot hC]
  exact ⟨fun ⟨hI,hNo⟩ => (P.inter_iff_no_containing hI).mpr hNo,
    fun h => ⟨(mem_filter.mp h).1,(P.inter_iff_no_containing (mem_filter.mp h).1).mp h⟩⟩

lemma owned_mass_eq (hRoot : univ ∈ G.clusters d) {C : Shore G} (hC : C ∈ G.clusters d)
    (hN : 1 < C.card) :
    ownMass G d y C = ((G.children d C).card-1 : ℕ) +
      (∑ F ∈ G.children d C,cutSlack G y F) - cutSlack G y C := by
  have hB := boundary_sum y (G.children_partition d hC hN)
  change G.mass y (G.owned d C) = _
  rw [owned_eq_inter hRoot hC hN]
  simp only [cutSlack,sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  rw [Nat.cast_sub ((Nat.succ_le_succ (Nat.zero_le _)).trans (G.children_card_ge_two d hC hN)),Nat.cast_one]
  linarith

end WeightedECSS.Assembly
