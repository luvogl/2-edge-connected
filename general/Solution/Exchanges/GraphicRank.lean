module

public import Solution.Exchanges.RankDefect
public import Solution.Graph.ComponentRefinement
import Solution.Graph.ForestScan
import Mathlib.Tactic

/-! Graphic rank increments, including the rank lost on deleting bridges. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem proj_union (A B : Arcs G) : G.proj (A ∪ B) = G.proj A ∪ G.proj B :=
  image_union _ _

theorem components_card_le_vertices (A : Edges G) : (G.components A).card ≤ G.n := by
  unfold components
  exact card_image_le.trans_eq (by simp)

theorem graphicRank_mono {A B : Arcs G} (h : A ⊆ B) :
    G.graphicRank A ≤ G.graphicRank B :=
  Nat.sub_le_sub_left (G.components_card_antitone (G.proj_mono h)) _

theorem graphicRank_empty : G.graphicRank ∅ = 0 := by
  have he : G.proj ∅ = ∅ := by simp [proj]
  have hc := G.forest_card ∅ (by simp [forest])
  simpa [graphicRank,he] using Nat.sub_eq_zero_of_le (by simpa using hc.ge)

theorem graphicRank_insert (A : Arcs G) (a : Arc G) :
    G.graphicRank (insert a A) = G.graphicRank A +
      if G.joined (G.proj A) (G.ends a.1).1 (G.ends a.1).2 then 0 else 1 := by
  classical
  have he : G.proj (insert a A) = insert a.1 (G.proj A) := image_insert _ _ _
  unfold graphicRank
  rw [he]
  split
  · rename_i h
    have hcomp := G.components_eq_of_spans (subset_insert a.1 (G.proj A))
      (fun e he => (mem_insert.mp he).elim (fun h' => h' ▸ h) (joined_of_mem G))
    rw [hcomp,add_zero]
  · rename_i h
    have hcomp := G.components_insert_card (G.proj A) a.1 h
    have hca := G.components_card_le_vertices (G.proj A)
    omega

theorem graphicRank_add_card (A U : Arcs G) :
    G.graphicRank (A ∪ U) ≤ G.graphicRank A + U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [union_insert, G.graphicRank_insert, card_insert_of_notMem ha]
    split <;> omega

theorem graphicRank_diminishing {A B : Arcs G} (hAB : A ⊆ B) (U : Arcs G) :
    G.graphicRank (B ∪ U) - G.graphicRank B ≤ G.graphicRank (A ∪ U) - G.graphicRank A := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U _ ih =>
    have ha := G.graphicRank_mono (subset_union_left : A ⊆ A ∪ U)
    have hb := G.graphicRank_mono (subset_union_left : B ⊆ B ∪ U)
    have hj : G.proj (A ∪ U) ⊆ G.proj (B ∪ U) :=
      G.proj_mono (union_subset_union hAB Subset.rfl)
    simp only [union_insert,G.graphicRank_insert]
    by_cases h : G.joined (G.proj (A ∪ U)) (G.ends a.1).1 (G.ends a.1).2
    · simp [h,joined_mono G hj h,ih]
    · rw [ite_eq_right h]
      split <;> omega

theorem packing_subset_card_le_rank {r : V G} {D A : Arcs G} (hD : G.packing r D)
    (hA : A ⊆ D) : A.card ≤ 2 * G.graphicRank A := by
  obtain ⟨P,Q,hP,hQ,hd,rfl⟩ := hD
  have hsplit : A = (A ∩ P) ∪ (A ∩ Q) := by
    rw [← inter_union_distrib_left,inter_eq_left.mpr hA]
  obtain ⟨hPt,hPi⟩ := G.outTree_projection hP
  obtain ⟨hQt,hQi⟩ := G.outTree_projection hQ
  have side (U : Arcs G) (hUt : G.forest (G.proj U))
      (hUi : Set.InjOn Prod.fst (↑U : Set (Arc G))) : (A ∩ U).card ≤ G.graphicRank A := by
    have he : (G.proj (A ∩ U)).card = (A ∩ U).card :=
      card_image_of_injOn (hUi.mono (coe_subset.mpr inter_subset_right))
    rw [← he]
    exact G.proj_card_le_rank inter_subset_left
      (G.forest_mono hUt (G.proj_mono inter_subset_right))
  have hp := side P hPt.1 hPi
  have hq := side Q hQt.1 hQi
  have hc : A.card = (A ∩ P).card + (A ∩ Q).card :=
    congrArg Finset.card hsplit |>.trans
      (card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right))
  omega

@[expose] def relativeBridges (C B : Arcs G) : Arcs G :=
  B.filter (fun a => ¬ G.joined (G.proj (C ∪ B.erase a)) (G.ends a.1).1 (G.ends a.1).2)

theorem graphicRank_sdiff_bridges (C B F : Arcs G) (hF : F ⊆ G.relativeBridges C B) :
    G.graphicRank (C ∪ B) = G.graphicRank (C ∪ (B \ F)) + F.card := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    have hFa : a ∈ G.relativeBridges C B := hF (mem_insert_self _ _)
    obtain ⟨haB,haBridge⟩ := mem_filter.mp hFa
    have hF' := (subset_insert a F).trans hF
    have hr : C ∪ (B \ F) = insert a (C ∪ (B \ insert a F)) := by
      ext b
      by_cases hba : b = a
      · subst b
        simp [ha,haB]
      · simp [hba]
    have hjoin : ¬ G.joined (G.proj (C ∪ (B \ insert a F))) (G.ends a.1).1 (G.ends a.1).2 := by
      apply mt (joined_mono G (G.proj_mono (union_subset_union Subset.rfl ?_))) haBridge
      intro b hb
      obtain ⟨hbB,hbF⟩ := mem_sdiff.mp hb
      exact mem_erase.mpr ⟨fun h => hbF (mem_insert.mpr (Or.inl h)),hbB⟩
    rw [ih hF',hr,G.graphicRank_insert,ite_eq_right hjoin,card_insert_of_notMem ha]
    omega

theorem exists_rank_extension (A U : Arcs G) :
    ∃ F ⊆ U \ A, G.graphicRank (A ∪ F) = G.graphicRank (A ∪ U) ∧
      ∀ S ⊆ F, G.graphicRank (A ∪ S) = G.graphicRank A + S.card := by
  let candidates := (U \ A).powerset.filter fun S =>
    ∀ a ∈ U, G.joined (G.proj (A ∪ S)) (G.ends a.1).1 (G.ends a.1).2
  have hne : candidates.Nonempty := by
    refine ⟨U \ A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,fun a ha => ?_⟩⟩
    apply joined_of_mem G
    apply mem_image_of_mem Prod.fst
    by_cases h : a ∈ A
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ha,h⟩)
  obtain ⟨F,hF,hmin⟩ := exists_min_image candidates Finset.card hne
  obtain ⟨hFU,hspan⟩ := mem_filter.mp hF
  have hFU := mem_powerset.mp hFU
  have hbase : F ⊆ G.relativeBridges A F := by
    intro a ha
    refine mem_filter.mpr ⟨ha,fun hj => ?_⟩
    have hless := hmin (F.erase a) (mem_filter.mpr ⟨mem_powerset.mpr
      ((erase_subset _ _).trans hFU),fun b hb => ?_⟩)
    · exact (not_le_of_gt (card_erase_lt_of_mem ha)) hless
    · apply G.joined_of_spans _ (hspan b hb)
      intro e he
      obtain ⟨c,hc,rfl⟩ := mem_image.mp he
      by_cases hca : c = a
      · exact hca.symm ▸ hj
      · apply joined_of_mem G
        exact mem_image_of_mem Prod.fst ((mem_union.mp hc).elim
          (mem_union_left _) (fun h => mem_union_right _ (mem_erase.mpr ⟨hca,h⟩)))
  refine ⟨F,hFU,?_,fun S hS => ?_⟩
  · have hs : A ∪ F ⊆ A ∪ U := union_subset_union Subset.rfl (hFU.trans sdiff_subset)
    have he := G.components_eq_of_spans (G.proj_mono hs) (fun e he => by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      exact (mem_union.mp ha).elim
        (fun h => joined_of_mem G (mem_image_of_mem Prod.fst (mem_union_left F h)))
        (hspan a))
    unfold graphicRank
    rw [he]
  · have hs : S ⊆ G.relativeBridges A S := by
      intro a ha
      have h := (mem_filter.mp (hbase (hS ha))).2
      refine mem_filter.mpr ⟨ha,mt (joined_mono G (G.proj_mono ?_)) h⟩
      exact union_subset_union Subset.rfl (fun b hb => mem_erase.mpr
        ⟨(mem_erase.mp hb).1,hS (mem_erase.mp hb).2⟩)
    simpa using G.graphicRank_sdiff_bridges A S S hs

end Graph
end WeightedECSS
