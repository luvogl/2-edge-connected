module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.RootedSegments
import Solution.Packing.InitialCover
import Solution.ThinSets.Ratio
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Charge the disjoint reference cover to the arcs outside the candidate tree. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

lemma path_arcEnds_eq_route (T : Edges G) (a : Arc G) :
    G.path T (G.arcEnds a).1 (G.arcEnds a).2 = G.route T a.1 := by
  obtain ⟨e,b⟩ := a
  cases b
  · rfl
  · exact path_symm G T (G.ends e).2 (G.ends e).1

/-- Price a disjoint upward cover using the available entering arcs. -/
structure InitialReference (D : Arcs G) (R T : Edges G) (r : V G) (U : Finset (Edges G)) : Prop where
  reference : G.reference T r U
  covers : T ⊆ U.biUnion id
  budget : (G.familyPrice T U : ℝ) + G.price T ≤ G.arcPrice D + G.price R

theorem initial_of_arc_cover (hn : 2 ≤ G.n) {r : V G} {D : Arcs G} {R T : Edges G}
    (hT : G.treeFor T) (hsub : T ⊆ G.proj D ∪ R ∪ G.free) (U : Arc G → Edges G) :
    let A := D.filter fun a => a.1 ∉ T
    (∀ a ∈ A, U a ⊆ G.route T a.1 ∧ ∃ u v, U a = G.path T u v ∧ U a ⊆ G.path T r v) →
    T ⊆ A.biUnion U →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (U a) (U b)) →
    G.InitialReference D R T r ((A.filter fun a => (U a).Nonempty).image U) := by
  classical
  let arcs := D
  let A := arcs.filter fun a => a.1 ∉ T
  dsimp only
  intro hU hcov hdis
  let J := A.filter (fun a => (U a).Nonempty)
  let F := J.image U
  have sdiff_inter_eq (S P : Edges G) : S \ (S ∩ P) = S \ P := by
    ext e
    simp only [mem_sdiff,mem_inter]
    tauto
  have hprove (a : Arc G) (ha : a ∈ J) : a.1 ∈ G.providers T (U a) := by
    have haA := (mem_filter.mp ha).1
    have h₁ := (mem_filter.mp haA).2
    have h₂ : a.1 ∈ G.links := mem_sdiff.mpr ⟨mem_univ _,fun h => h₁ (hT.2 h)⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨h₂,h₁⟩,(hU a haA).1⟩
  have hFcov : T ⊆ F.biUnion id := by
    intro e he
    obtain ⟨a,ha,hea⟩ := mem_biUnion.mp (hcov he)
    exact mem_biUnion.mpr ⟨U a,mem_image_of_mem _ (mem_filter.mpr ⟨ha,e,hea⟩),hea⟩
  have hTn : T.Nonempty := card_pos.mp (by
    rw [tree_card G hT.1 (by omega : 0 < G.n)]
    omega)
  have hFn : F.Nonempty := by
    obtain ⟨e,he⟩ := hTn
    obtain ⟨P,hP,_⟩ := mem_biUnion.mp (hFcov he)
    exact ⟨P,hP⟩
  refine ⟨⟨hFn,?_,?_⟩,hFcov,?_⟩
  · intro P hP
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hP
    obtain ⟨haA,han⟩ := mem_filter.mp ha
    obtain ⟨u,v,huv,href⟩ := (hU a haA).2
    exact ⟨⟨han,⟨u,v,huv⟩,⟨a.1,hprove a ha⟩⟩,u,v,huv,href⟩
  · intro P hP R hR hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hP
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hR
    exact hdis a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (fun h => hne (congrArg U h))
  · let B := arcs.filter (fun a => a.1 ∈ T)
    have hB : T ∩ G.proj D ⊆ B.image Prod.fst := by
      intro e he
      obtain ⟨het,hed⟩ := mem_inter.mp he
      obtain ⟨a,ha,hae⟩ := mem_image.mp hed
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hae.symm ▸ het⟩,hae⟩
    have hBQ : G.price (T ∩ G.proj D) ≤ ∑ a ∈ B, G.c a.1 :=
      (sum_le_sum_of_subset_of_nonneg hB (fun e _ _ => G.nonneg e)).trans
        (sum_image_le_of_nonneg fun e _ => G.nonneg e)
    have hAprice : G.familyPrice T F ≤ ∑ a ∈ A, G.c a.1 := by
      refine (sum_image_le_of_nonneg (fun P _ => shadowPrice_nonneg G T P)).trans ?_
      calc
        _ ≤ ∑ a ∈ J, G.c a.1 := by
          apply sum_le_sum
          intro a ha
          have hp := hprove a ha
          have hn : (G.providers T (U a)).Nonempty := ⟨a.1,hp⟩
          rw [shadowPrice, dite_eq_left hn]
          exact min'_le _ _ (mem_image_of_mem _ hp)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => G.nonneg a.1)
    have hsplit : (∑ a ∈ A, G.c a.1) + (∑ a ∈ B, G.c a.1) = ∑ a ∈ arcs, G.c a.1 := by
      have heq : A ∪ B = arcs := by
        ext a
        simp [A,B]
        tauto
      have hd : Disjoint A B := disjoint_left.mpr fun _ ha hb => (mem_filter.mp ha).2 (mem_filter.mp hb).2
      rw [← sum_union hd,heq]
    have hRemain : G.price (T \ G.proj D) ≤ G.price R := by
      let S := T \ G.proj D
      have hpaid : S \ G.free ⊆ R := by
        intro e he
        obtain ⟨heS,hefree⟩ := mem_sdiff.mp he
        obtain ⟨heT,heD⟩ := mem_sdiff.mp heS
        exact (mem_union.mp ((mem_union.mp (hsub heT)).resolve_right hefree)).resolve_left heD
      have hz : G.price (S ∩ G.free) = 0 := sum_eq_zero fun e he => (mem_filter.mp (mem_inter.mp he).2).2
      have hsplit : G.price (S \ G.free) + G.price (S ∩ G.free) = G.price S := by
        simpa only [price,sdiff_inter_eq] using (sum_sdiff (f := G.c) (inter_subset_left : S ∩ G.free ⊆ S))
      have hcost : G.price (S \ G.free) ≤ G.price R :=
        sum_le_sum_of_subset_of_nonneg hpaid fun e _ _ => G.nonneg e
      linarith only [hsplit,hz,hcost]
    have hTsplit : G.price (T \ G.proj D) + G.price (T ∩ G.proj D) = G.price T := by
      simpa only [price,sdiff_inter_eq] using
        (sum_sdiff (f := G.c) (inter_subset_left : T ∩ G.proj D ⊆ T))
    have hsum : G.familyPrice T F + G.price T ≤ (∑ a ∈ arcs, G.c a.1) + G.price R := by
      linarith only [hTsplit,hRemain,hBQ,hAprice,hsplit]
    unfold arcPrice
    exact_mod_cast hsum

end WeightedECSS.Graph
