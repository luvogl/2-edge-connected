module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.RootedSegments
import Solution.Packing.InitialCover
import Solution.ThinSets.Ratio
import Solution.ThinSets.UpwardCover

/-! Existence and price of an initial reference family for a packed pair. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

lemma path_arcEnds_eq_route (T : Edges G) (a : Arc G) :
    G.path T (G.arcEnds a).1 (G.arcEnds a).2 = G.route T a.1 := by
  obtain ⟨e,b⟩ := a
  cases b
  · rfl
  · exact path_symm G T (G.ends e).2 (G.ends e).1

/-- Price a disjoint upward cover using the available entering arcs. -/
theorem initial_of_arc_cover (hn : 2 ≤ G.n) {r : V G} {D : Pair G} {Q : Edges G}
    (hQ : G.connects D Q) (U : Arc G → Edges G) :
    let T := G.free ∪ Q
    let A := (D.1 ∪ D.2).filter fun a => a.1 ∉ T
    (∀ a ∈ A, U a ⊆ G.route T a.1 ∧ ∃ u v, U a = G.path T u v ∧ U a ⊆ G.path T r v) →
    T ⊆ A.biUnion U →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (U a) (U b)) →
    G.initial D Q r ((A.filter fun a => (U a).Nonempty).image U) := by
  classical
  let T := G.free ∪ Q
  have hT : G.treeFor T := ⟨hQ.2.2,subset_union_left⟩
  let arcs := D.1 ∪ D.2
  let A := arcs.filter fun a => a.1 ∉ T
  dsimp only
  intro hU hcov hdis
  let J := A.filter (fun a => (U a).Nonempty)
  let F := J.image U
  have hprove (a : Arc G) (ha : a ∈ J) : a.1 ∈ G.providers T (U a) := by
    have haA := (mem_filter.mp ha).1
    have h₁ := (mem_filter.mp haA).2
    have h₂ : a.1 ∈ G.links := mem_sdiff.mpr ⟨mem_univ _,fun h => h₁ (hT.2 h)⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨h₂,h₁⟩,(hU a haA).1⟩
  have hFcov : G.covers T F := by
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
    have hB : Q ⊆ B.image Prod.fst := by
      intro e he
      obtain ⟨a,ha,hae⟩ := mem_image.mp (hQ.2.1 he)
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hae.symm ▸ mem_union_right _ he⟩,hae⟩
    have hBQ : G.price Q ≤ ∑ a ∈ B, G.c a.1 :=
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
    have hsum : G.familyPrice T F + G.price Q ≤ ∑ a ∈ arcs, G.c a.1 :=
      (add_le_add hAprice hBQ).trans_eq hsplit
    have hreal : (G.familyPrice T F : ℝ) + (G.price Q : ℝ) ≤ G.arcPrice D := by
      unfold arcPrice
      exact_mod_cast hsum
    linarith only [hreal]

/-- The entering arcs yield an edge-disjoint reference cover within the available arc price. -/
theorem exists_initial_reference (hn : 2 ≤ G.n) {r : V G} {D : Pair G} {Q : Edges G}
    (hD : G.packedPair r D) (hQ : G.connects D Q) :
    ∃ U, G.initial D Q r U := by
  classical
  let T := G.free ∪ Q
  have hT : G.treeFor T := ⟨hQ.2.2,subset_union_left⟩
  let A := (D.1 ∪ D.2).filter fun a => a.1 ∉ T
  let W (a : Arc G) := G.path T r (G.arcEnds a).2 \ G.path T r (G.arcEnds a).1
  have hW (a : Arc G) :
      (∃ u v, W a = G.path T u v ∧ W a ⊆ G.path T r v) ∧ W a ⊆ G.route T a.1 := by
    obtain ⟨w,hw,hsub⟩ := upward_suffix G hT.1 r (G.arcEnds a).1 (G.arcEnds a).2
    exact ⟨⟨w,(G.arcEnds a).2,hw,sdiff_subset⟩, (path_arcEnds_eq_route G T a ▸ hsub)⟩
  have hcover : T ⊆ A.biUnion W := by
    intro f hf
    obtain ⟨a,ha,haT,haf⟩ := packedPair_covering_arcs G hD hT f hf
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,(mem_sdiff.mp haT).2⟩,haf⟩
  obtain ⟨U,hU,hcov,hdis⟩ := disjoint_upward_cover G A hT.1 r W (fun a _ => (hW a).1) hcover
  exact ⟨_,initial_of_arc_cover G hn hQ U
    (fun a ha => ⟨(hU a ha).1.trans (hW a).2,(hU a ha).2⟩) hcov hdis⟩

end BoundedWeights.Graph
