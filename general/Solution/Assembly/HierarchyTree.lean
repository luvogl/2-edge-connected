module

public import Solution.Assembly.LabelOwners
public import Solution.Graph.ComponentEdges
import Solution.Graph.CutSums
import Solution.Optimization.PriceIntegral
import Mathlib.Tactic

/-! A price-spanning forest connects each cluster at the moment it
appears. The tree then buys exactly arity minus one labels at its price. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph

structure ThresholdTree (G : Graph) (d : Guide G) where
  tree : Edges G
  isTree : G.tree tree
  spanning : ∀ t : ℝ, ∀ e ∈ univ.filter (fun f => (d f : ℝ) ≤ t),
    G.joined (tree.filter fun f => (d f : ℝ) ≤ t) (G.ends e).1 (G.ends e).2

namespace ThresholdTree
variable {G : Graph} {d : Guide G} (T : ThresholdTree G d)

theorem exists_tree (hn : 0 < G.n) (hConn : ∀ v w, G.joined univ v w) : Nonempty (ThresholdTree G d) := by
  obtain ⟨A,_,hF,hSpan,hEach⟩ := G.exists_price_spanning_forest (fun e => (d e : ℝ)) univ
  have hComp := G.components_eq_of_spans (subset_univ A) hSpan
  exact ⟨⟨A,⟨hF,fun v w => joined_of_spans G hSpan (hConn v w)⟩,hEach⟩⟩

lemma threshold_components (t : ℚ) :
    G.components (T.tree ∩ G.threshold d t) = G.components (G.threshold d t) := by
  refine G.components_eq_of_spans inter_subset_right ?_
  intro e he
  have hE : e ∈ univ.filter (fun f => (d f : ℝ) ≤ (t : ℝ)) :=
    mem_filter.mpr ⟨mem_univ _,Rat.cast_le.mpr (mem_filter.mp he).2⟩
  apply G.joined_mono _ (T.spanning (t : ℝ) e hE)
  intro f hf
  exact mem_inter.mpr ⟨(mem_filter.mp hf).1,mem_filter.mpr ⟨mem_univ _,Rat.cast_le.mp (mem_filter.mp hf).2⟩⟩

lemma below_components (t : ℚ) :
    G.components (T.tree ∩ G.below d t) = G.components (G.below d t) := by
  refine G.components_eq_of_spans inter_subset_right ?_
  intro e he
  have hLt := (mem_filter.mp he).2
  have hE : e ∈ univ.filter (fun f => (d f : ℝ) ≤ (d e : ℝ)) := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  apply G.joined_mono _ (T.spanning (d e : ℝ) e hE)
  intro f hf
  exact mem_inter.mpr ⟨(mem_filter.mp hf).1,mem_filter.mpr ⟨mem_univ _,(Rat.cast_le.mp (mem_filter.mp hf).2).trans_lt hLt⟩⟩

lemma internal_of_component {A : Edges G} (hA : A ⊆ T.tree) {C : Shore G} (hC : C ∈ G.components A) :
    G.internal T.tree C = G.componentEdges A C := by
  ext e
  constructor
  · intro hm
    obtain ⟨he,h1,h2⟩ := mem_filter.mp hm
    refine G.mem_componentEdges.mpr ⟨?_,h1⟩
    by_contra hn
    have hJoin : G.joined A (G.ends e).1 (G.ends e).2 :=
      (G.mem_component_iff _ _ _).mp ((G.component_eq_of_mem hC h1).symm ▸ h2)
    have hErase : A ⊆ T.tree.erase e := fun f hf =>
      mem_erase.mpr ⟨fun (h : f = e) => hn (h ▸ hf),hA hf⟩
    exact (T.isTree.1 e he).2 (G.joined_mono hErase hJoin)
  · intro hm
    obtain ⟨he,h1⟩ := G.mem_componentEdges.mp hm
    exact mem_filter.mpr ⟨hA he,h1,(G.componentEnds hC he).mp h1⟩

lemma internal_card_of_component {A : Edges G} (hA : A ⊆ T.tree) {C : Shore G} (hC : C ∈ G.components A) :
    (G.internal T.tree C).card + 1 = C.card := by
  rw [T.internal_of_component hA hC]
  exact G.card_componentEdges_add_one (G.forest_mono T.isTree.1 hA) hC

lemma internal_card {C : Shore G} (hC : C ∈ G.clusters d) :
    (G.internal T.tree C).card + 1 = C.card := by
  by_cases hb : 1 < C.card
  · let h := G.birth_nonempty hC hb
    let t := G.birth d C h
    have hComp : C ∈ G.components (T.tree ∩ G.threshold d t) := T.threshold_components t ▸ (G.birth_mem h).2
    exact T.internal_card_of_component inter_subset_left hComp
  · have hc : C.card = 1 := by have := (G.cluster_nonempty hC).card_pos; omega
    obtain ⟨v,rfl⟩ := card_eq_one.mp hc
    have hE : G.internal T.tree {v} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,h1,h2⟩ := mem_filter.mp he
      have hh := (mem_singleton.mp h1).trans (mem_singleton.mp h2).symm
      exact (T.isTree.1 e he).2 (hh ▸ G.joined_refl _ _)
    simp [hE]

lemma owned_at_birth (hRoot : univ ∈ G.clusters d) (hLoop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    {e : E G} (he : e ∈ T.tree) : (d e : ℝ) = G.clusterPrice d (G.labelOwner d e) := by
  let C := G.labelOwner d e
  have hC := G.owner_mem d hRoot e
  have hBig := G.owner_large d hRoot hLoop e
  let h := G.birth_nonempty hC hBig
  let t := G.birth d C h
  have hComp : C ∈ G.components (T.tree ∩ G.threshold d t) := T.threshold_components t ▸ (G.birth_mem h).2
  have hI : e ∈ G.internal T.tree C := mem_filter.mpr ⟨he,(mem_filter.mp (G.owner_internal d hRoot e)).2⟩
  rw [T.internal_of_component inter_subset_left hComp] at hI
  have he' : e ∈ G.threshold d t := (mem_inter.mp (G.mem_componentEdges.mp hI).1).2
  have hP : d e ≤ t := (mem_filter.mp he').2
  change (d e : ℝ) = G.clusterPrice d C
  rw [G.clusterPrice_eq_birth h hBig]
  exact Rat.cast_injective.eq_iff.mpr (le_antisymm hP (Rat.cast_le.mp (G.clusterPrice_eq_birth h hBig ▸ G.owned_price_le d hRoot hLoop e)))

lemma min_mass (hn : 0 < G.n) (hd : ∀ e, 0 ≤ d e) {S : Edges G} (hS : G.tree S) :
    G.mass (fun e => (d e : ℝ)) T.tree ≤ G.mass (fun e => (d e : ℝ)) S := by
  let P := (univ : Edges G).image (fun e => (d e : ℝ))
  have hP : ∀ w ∈ P, 0 ≤ w := by
    intro w hw
    obtain ⟨e,_,rfl⟩ := mem_image.mp hw
    exact Rat.cast_nonneg.mpr (hd e)
  rw [G.mass_priceIntegral _ T.tree P hP (fun e _ => mem_image_of_mem _ (mem_univ e)),
    G.mass_priceIntegral _ S P hP (fun e _ => mem_image_of_mem _ (mem_univ e))]
  apply sum_le_sum
  intro w hw
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (PriceIntegral.previous_le P (hP w hw)))
  let t := PriceIntegral.previous P 0 w
  have hCheap : (S.filter (fun e => (d e : ℝ) ≤ t)).card ≤ (T.tree.filter (fun e => (d e : ℝ) ≤ t)).card :=
    G.forest_card_le_of_spans (G.forest_mono hS.1 (filter_subset _ _))
      (G.forest_mono T.isTree.1 (filter_subset _ _)) (filter_subset_filter _ (subset_univ S))
      (filter_subset_filter _ (subset_univ T.tree)) (T.spanning t)
  have hcS := G.tree_card hS hn
  have hcT := G.tree_card T.isTree hn
  have hSum (B : Edges G) : (B.filter (fun e => t < (d e : ℝ))).card +
      (B.filter (fun e => (d e : ℝ) ≤ t)).card = B.card := by
    simpa only [not_lt] using card_filter_add_card_filter_not (s := B) (fun e => t < (d e : ℝ))
  exact_mod_cast (show (T.tree.filter (fun e => t < (d e : ℝ))).card ≤
    (S.filter (fun e => t < (d e : ℝ))).card by have := hSum T.tree; have := hSum S; omega)

end ThresholdTree
end WeightedECSS.Assembly
