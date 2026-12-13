module

public import Solution.Assembly.MergeMass
import Mathlib.Tactic

/-! The merge slack telescopes over the hierarchy. The price gaps and
all proper-cluster slacks are nonnegative on a boxed point. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph

structure PricedHierarchy where
  G : Graph
  d : Guide G
  hN : 0 < G.n
  hRoot : univ ∈ G.clusters d
  hD : ∀ e, 0 ≤ d e
  hLoop : ∀ e, (G.ends e).1 ≠ (G.ends e).2
  T : ThresholdTree G d

namespace PricedHierarchy
variable (a : PricedHierarchy)

@[expose] def properNodes : Finset (Shore a.G) := (a.G.clusters a.d).erase univ

@[expose] def nodeGap (C : Shore a.G) : ℝ :=
  a.G.clusterPrice a.d (a.G.parent a.d C) - a.G.clusterPrice a.d C

@[expose] def labelGap (e : E a.G) : ℝ :=
  (a.d e : ℝ) - a.G.clusterPrice a.d (a.G.labelOwner a.d e)

@[expose] def defect (y : Point a.G) : ℝ := a.G.dot a.d y - a.G.mst a.d

lemma label_gap_nonneg (e : E a.G) : 0 ≤ a.labelGap e :=
  sub_nonneg.mpr (a.G.owned_price_le a.d a.hRoot a.hLoop e)

lemma proper_node {C : Shore a.G} (hC : C ∈ a.properNodes) : a.G.proper C :=
  ⟨a.G.cluster_nonempty (mem_erase.mp hC).2,(mem_erase.mp hC).1⟩

lemma proper_subset {C : Shore a.G} (hC : C ∈ a.properNodes) : C ⊂ (univ : Shore a.G) :=
  Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,(mem_erase.mp hC).1⟩

lemma parent_node {C : Shore a.G} (hC : C ∈ a.properNodes) : a.G.parent a.d C ∈ a.G.clusters a.d :=
  (mem_filter.mp (a.G.parent_mem a.d a.hRoot (a.proper_subset hC))).1

lemma slack_nonneg {y : Point a.G} (hy : a.G.boxed y) {C : Shore a.G} (hC : C ∈ a.properNodes) :
    0 ≤ cutSlack a.G y C := by
  have h := hy.2 C (a.proper_node hC)
  unfold cutSlack
  linarith

lemma root_slack (y : Point a.G) : cutSlack a.G y univ = -1 := by
  simp [cutSlack,Graph.cut,Graph.mass]

lemma children_as_parents {C : Shore a.G} (hc : C ∈ a.G.clusters a.d) :
    a.G.children a.d C = a.properNodes.filter (fun F => a.G.parent a.d F = C) := by
  ext F
  refine ⟨?_,?_⟩
  · intro hm
    have h := mem_filter.mp hm
    have hP : F ∈ a.properNodes := mem_erase.mpr ⟨(h.2.1.trans_le (subset_univ _)).ne,h.1⟩
    exact mem_filter.mpr ⟨hP,a.G.parent_of_child a.d hc a.hRoot hm⟩
  · intro h
    obtain ⟨hF,he⟩ := mem_filter.mp h
    exact he ▸ a.G.parent_child a.d a.hRoot (mem_erase.mp hF).2 (a.proper_subset hF)

lemma sum_parent (w : Shore a.G → ℝ) :
    (∑ A ∈ a.G.clusters a.d,a.G.clusterPrice a.d A * ∑ C ∈ a.G.children a.d A,w C) =
      ∑ C ∈ a.properNodes,a.G.clusterPrice a.d (a.G.parent a.d C) * w C := by
  have hTerm (A : Shore a.G) (hA : A ∈ a.G.clusters a.d) :
      a.G.clusterPrice a.d A * (∑ C ∈ a.G.children a.d A,w C) =
        ∑ C ∈ a.properNodes, if a.G.parent a.d C = A then a.G.clusterPrice a.d A * w C else 0 := by
    rw [a.children_as_parents hA,mul_sum,sum_filter]
  rw [sum_congr rfl hTerm,sum_comm]
  apply sum_congr rfl
  intro C hC
  rw [sum_ite_eq,ite_eq_left (a.parent_node hC)]

lemma weighted_local (y : Point a.G) (C : Shore a.G) (hC : C ∈ a.G.clusters a.d) :
    a.G.clusterPrice a.d C * ownMass a.G a.d y C =
      a.G.clusterPrice a.d C * ((a.G.children a.d C).card-1 : ℕ) +
      a.G.clusterPrice a.d C * (∑ F ∈ a.G.children a.d C,cutSlack a.G y F) -
      a.G.clusterPrice a.d C * cutSlack a.G y C := by
  by_cases hn : 1 < C.card
  · rw [owned_mass_eq y a.hRoot hC hn]
    ring
  · simp [clusterPrice,Nat.le_of_not_gt hn]

lemma split_price (y : Point a.G) :
    a.G.dot a.d y =
      (∑ C ∈ a.G.clusters a.d,a.G.clusterPrice a.d C * ownMass a.G a.d y C) +
        ∑ e,a.labelGap e * y e := by
  unfold Graph.dot
  have hSum : (∑ e : E a.G, a.G.clusterPrice a.d (a.G.labelOwner a.d e) * y e) =
      ∑ C ∈ a.G.clusters a.d,a.G.clusterPrice a.d C * ownMass a.G a.d y C := by
    rw [sum_label_owners a.hRoot]
    apply sum_congr rfl
    intro C hC
    rw [ownMass,mass,mul_sum]
    simp only [univ_inter]
    apply sum_congr rfl
    intro e he
    rw [(mem_filter.mp he).2]
  rw [← hSum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  unfold labelGap
  ring

lemma defect_eq (y : Point a.G) :
    a.defect y = a.G.clusterPrice a.d univ +
      (∑ C ∈ a.properNodes,a.nodeGap C * cutSlack a.G y C) + ∑ e,a.labelGap e * y e := by
  unfold defect
  rw [a.split_price y,mst_weight a.T a.hN a.hD a.hRoot a.hLoop,
    sum_congr rfl (a.weighted_local y),sum_sub_distrib,sum_add_distrib,a.sum_parent]
  have hRoot : (∑ C ∈ a.G.clusters a.d,a.G.clusterPrice a.d C * cutSlack a.G y C) =
      (∑ C ∈ a.properNodes,a.G.clusterPrice a.d C * cutSlack a.G y C) - a.G.clusterPrice a.d univ := by
    have hs := sum_erase_add _ (fun C => a.G.clusterPrice a.d C * cutSlack a.G y C) a.hRoot
    change (∑ C ∈ a.properNodes,a.G.clusterPrice a.d C * cutSlack a.G y C) + _ = _ at hs
    rw [← hs,a.root_slack]
    ring
  rw [hRoot]
  simp only [nodeGap,sub_mul,sum_sub_distrib,hierarchyWeight]
  ring

lemma gap_bound {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2) (h : a.G.spaced a.d q)
    {C : Shore a.G} (hC : C ∈ a.properNodes) :
    0 ≤ a.nodeGap C ∧ a.G.clusterPrice a.d (a.G.parent a.d C) ≤ 2*a.nodeGap C/(q-1) :=
  a.G.cluster_price_gap a.d hq hq' h (mem_erase.mp hC).2 (a.parent_node hC)
    (mem_filter.mp (a.G.parent_mem a.d a.hRoot (a.proper_subset hC))).2

lemma defect_nonneg {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2) (h : a.G.spaced a.d q)
    {y : Point a.G} (hy : a.G.boxed y) : 0 ≤ a.defect y := by
  rw [a.defect_eq y]
  refine add_nonneg (add_nonneg (a.G.cluster_price_nonneg a.d a.hD a.hRoot) ?_) ?_
  · exact sum_nonneg fun C hC => mul_nonneg (a.gap_bound hq hq' h hC).1 (a.slack_nonneg hy hC)
  · exact sum_nonneg fun e _ => mul_nonneg (a.label_gap_nonneg e) (hy.1 e).1

end PricedHierarchy
end WeightedECSS.Assembly
