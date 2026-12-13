module

public import Solution.Assembly.FlaggedBudget
public import Solution.Assembly.ComparisonFrontier
import Solution.Graph.CutSums
import Mathlib.Tactic

/-! A frontier partitions the internal labels into its joining labels
and the interiors of its members. Cost can be charged only once. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph Frontier

variable {G : Graph} {C : Shore G} {F : Finset (Shore G)} (P : Partition C F)

include P

lemma label_partition (A : Edges G) :
    G.internal A C =
      (A ∩ G.interCluster C F) ∪ F.biUnion (G.internal A) := by
  ext e
  refine ⟨?_,?_⟩
  · intro hm
    obtain ⟨he,h1,h2⟩ := mem_filter.mp hm
    have hC : e ∈ G.internal univ C := mem_filter.mpr ⟨mem_univ _,h1,h2⟩
    by_cases h : ∃ U ∈ F, e ∈ G.internal univ U
    · obtain ⟨U,hU,hE⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨U,hU,mem_filter.mpr ⟨he,(mem_filter.mp hE).2⟩⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨he,(P.inter_iff_no_containing hC).mpr h⟩)
  · intro hm
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨hA,hE⟩ := mem_inter.mp hm
      exact mem_filter.mpr ⟨hA,(mem_filter.mp (mem_filter.mp hE).1).2⟩
    · obtain ⟨U,hU,hE⟩ := mem_biUnion.mp hm
      exact cut_internal_mono Subset.rfl (P.inside hU) hE

lemma parts_disjoint (A : Edges G) :
    Disjoint (A ∩ G.interCluster C F) (F.biUnion (G.internal A)) := by
  apply disjoint_left.mpr
  intro e he hf
  have hI := (mem_inter.mp he).2
  obtain ⟨U,hU,hE⟩ := mem_biUnion.mp hf
  exact ((P.inter_iff_no_containing (mem_filter.mp hI).1).mp hI)
    ⟨U,hU,cut_internal_mono (subset_univ A) Subset.rfl hE⟩

lemma interiors_disjoint (A : Edges G) :
    ∀ U ∈ F, ∀ D ∈ F, U ≠ D → Disjoint (G.internal A U) (G.internal A D) := by
  intro U hU D hD hn
  exact member_purchases_disjoint (P.disjoint U hU D hD hn)
    (cut_internal_mono (subset_univ A) Subset.rfl)
    (cut_internal_mono (subset_univ A) Subset.rfl)

lemma sum_internal (A : Edges G) {R : Type} [AddCommMonoid R] (w : E G → R) :
    (∑ e ∈ G.internal A C,w e) =
      (∑ e ∈ A ∩ G.interCluster C F,w e) + ∑ D ∈ F,∑ e ∈ G.internal A D,w e := by
  rw [label_partition P,sum_union (parts_disjoint P A),sum_biUnion (interiors_disjoint P A)]

omit P

lemma singleton_internal_empty (hLoop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    {A : Edges G} {D : Shore G} (h : D.card = 1) : G.internal A D = ∅ := by
  obtain ⟨v,rfl⟩ := card_eq_one.mp h
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp he
  exact hLoop e ((mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm)

lemma small_card (c : ChargeData) {C : Shore c.G} {F : Finset (Shore c.G)} (P : Partition C F)
    (h : ∀ A ∈ F,(c.G.cut c.O A).card = 2) :
    (c.O ∩ c.G.interCluster C F).card ≤ F.card := by
  have hMass := boundary_sum c.y P
  simp only [c.incidence_mass] at hMass
  have hOne (D : Shore c.G) (hD : D ∈ F) : (c.G.cut univ D ∩ c.O).card = 2 := by
    have he : c.G.cut univ D ∩ c.O = c.G.cut c.O D := by
      ext e
      simp only [c.G.mem_cut_iff,mem_inter,mem_univ,true_and,and_comm]
    rw [he,h D hD]
  have hSum : (∑ D ∈ F,((c.G.cut univ D ∩ c.O).card : ℝ)) = 2 * F.card := by
    rw [sum_congr rfl (fun D hD => congrArg (fun n : ℕ => (n : ℝ)) (hOne D hD)),sum_const,nsmul_eq_mul]
    ring
  rw [hSum,inter_comm (c.G.interCluster C F)] at hMass
  have hR : ((c.O ∩ c.G.interCluster C F).card : ℝ) ≤ F.card := by
    have he : (0 : ℝ) ≤ (c.G.cut univ C ∩ c.O).card := by positivity
    linarith
  exact_mod_cast hR

namespace ChargeData
variable (c : ChargeData)

@[expose] def penalty (e : E c.G) : ℝ :=
  if e ∈ c.activeLabels then (c.d e : ℝ) * (2500*c.u e + 2502*c.y e) else 0

@[expose] def limit (C : Shore c.G) : ℝ :=
  (c.G.cost c.d (c.G.internal c.O C) : ℝ) + ∑ e ∈ c.G.internal univ C,c.penalty e

lemma penalty_nonneg (e : E c.G) : 0 ≤ c.penalty e := by
  unfold penalty
  split
  · exact mul_nonneg (Rat.cast_nonneg.mpr (c.a.hD e))
      (add_nonneg (mul_nonneg (by norm_num) (c.boxed.1 e).1)
        (mul_nonneg (by norm_num) (c.boxed_comparison.1 e).1))
  · exact le_rfl

lemma limit_nonneg (C : Shore c.G) : 0 ≤ c.limit C :=
  add_nonneg (Rat.cast_nonneg.mpr (sum_nonneg fun e _ => c.a.hD e))
    (sum_nonneg fun e _ => c.penalty_nonneg e)

lemma limit_partition {C : Shore c.G} {F : Finset (Shore c.G)} (P : Partition C F) :
    c.limit C = (c.G.cost c.d (c.O ∩ c.G.interCluster C F) : ℝ) +
      (∑ e ∈ c.G.interCluster C F,c.penalty e) + ∑ D ∈ F,c.limit D := by
  have h := sum_internal P c.O (fun e => c.d e)
  unfold limit Graph.cost
  rw [h,Rat.cast_add,sum_internal P (univ : Edges c.G) c.penalty,univ_inter,sum_add_distrib]
  push_cast
  ring

lemma inter_charge {C : Shore c.G} {F : Finset (Shore c.G)}
    (hQ : c.G.interCluster C F ⊆ c.activeLabels) :
    (∑ e ∈ c.G.interCluster C F,c.penalty e) =
      2500 * (∑ e ∈ c.G.interCluster C F,(c.d e : ℝ)*c.u e) +
        2502 * (c.G.cost c.d (c.O ∩ c.G.interCluster C F) : ℝ) := by
  let Q := c.G.interCluster C F
  have hEq : (∑ e ∈ Q,(c.d e : ℝ)*c.y e) = (c.G.cost c.d (c.O ∩ Q) : ℝ) := by
    rw [cost,Rat.cast_sum,show c.O ∩ Q = Q.filter (· ∈ c.O) from by ext e; simp [and_comm],sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases h : e ∈ c.O <;> simp [incidence,h]
  rw [← hEq,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  rw [penalty,ite_eq_left (hQ he)]
  ring

lemma root_limit :
    c.limit univ =
      c.G.dot c.d c.y + 2500 * c.flaggedPrice c.u + 2502 * c.flaggedPrice c.y := by
  have hFull (A : Edges c.G) : c.G.internal A univ = A := by ext e; simp [internal]
  unfold limit flaggedPrice
  rw [hFull,hFull]
  have hCost : (c.G.cost c.d c.O : ℝ) = c.G.dot c.d c.y := by
    unfold cost dot
    rw [Rat.cast_sum]
    have hEq : (univ : Edges c.G).filter (· ∈ c.O) = c.O := by ext e; simp
    rw [← hEq,sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases h : e ∈ c.O <;> simp [incidence,h]
  rw [hCost]
  have hMass : (∑ e,c.penalty e) =
      2500 * (∑ e ∈ c.activeLabels,(c.d e : ℝ)*c.u e) +
        2502 * (∑ e ∈ c.activeLabels,(c.d e : ℝ)*c.y e) := by
    unfold activeLabels
    rw [sum_filter,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have h : e ∈ c.activeLabels ↔ c.G.labelOwner c.d e ∈ c.activeNodes := by simp [activeLabels]
    by_cases hE : c.G.labelOwner c.d e ∈ c.activeNodes
    · rw [penalty,ite_eq_left (h.mpr hE),ite_eq_left hE,ite_eq_left hE]
      ring
    · rw [penalty,ite_eq_right (h.not.mpr hE),ite_eq_right hE,ite_eq_right hE]
      ring
  rw [hMass]
  ring

end ChargeData
end WeightedECSS.Assembly
