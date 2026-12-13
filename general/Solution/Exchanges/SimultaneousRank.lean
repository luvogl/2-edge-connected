module

public import Solution.Packing.NeighborGroups
public import Solution.Packing.TightUnions
import Solution.Graph.ForestScan
import Mathlib.Tactic

/-! Restore the relative bridges in each cheap tight group. The same bridges
suffice for every neighbor of the packing. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem cheapArcs_subset (A : Arcs G) (t : ℝ) : G.cheapArcs A t ⊆ A :=
  filter_subset _ _

theorem cheapArcs_union (A B : Arcs G) (t : ℝ) :
    G.cheapArcs (A ∪ B) t = G.cheapArcs A t ∪ G.cheapArcs B t :=
  filter_union _ _ _

theorem tightUnion_mono (D : Arcs G) {U W : Finset (Shore G)} (h : U ⊆ W) :
    G.tightUnion D U ⊆ G.tightUnion D W := by
  intro a ha
  obtain ⟨S,hS,he⟩ := mem_biUnion.mp ha
  exact mem_biUnion.mpr ⟨S,h hS,he⟩

private theorem tightUnion_erase_max {r : V G} {D : Arcs G} (hD : G.packing r D)
    {U : Finset (Shore G)} {S : Shore G} (hS : S ∈ U)
    (ht : ∀ T ∈ U, G.packingTight D T)
    (hclosed : ∀ T ∈ U, ∀ R ⊂ T, G.packingTight D R → R ∈ U)
    (hmax : ∀ T ∈ U, T.card ≤ S.card) :
    let V := U.erase S
    let B := D ∩ G.groupArcs hD hD S
    G.tightUnion D U = G.tightUnion D V ∪ B ∧ Disjoint (G.tightUnion D V) B := by
  dsimp only
  constructor
  · ext a
    refine ⟨fun ha => ?_,fun ha => ?_⟩
    · obtain ⟨T,hT,ha⟩ := mem_biUnion.mp ha
      by_cases he : T = S
      · subst T
        have hst := ht S hS
        have hsub := (G.tightGroup_subset_iff hD hD a ⟨hst,hst⟩).mpr (mem_inter.mp ha).2
        by_cases hg : G.tightGroup hD hD a = S
        · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ha).1,
            mem_filter.mpr ⟨mem_univ _,hg⟩⟩)
        · let R := G.tightGroup hD hD a
          have hr := hclosed S hS R (ssubset_of_subset_of_ne hsub hg) (G.tightGroup_common hD hD a).1
          exact mem_union_left _ (mem_biUnion.mpr ⟨R,mem_erase.mpr ⟨hg,hr⟩,
            mem_inter.mpr ⟨(mem_inter.mp ha).1,G.mem_inside_tightGroup hD hD a⟩⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨T,mem_erase.mpr ⟨he,hT⟩,ha⟩)
    · rcases mem_union.mp ha with h | h
      · exact G.tightUnion_mono D (erase_subset S U) h
      · have hg := (mem_filter.mp (mem_inter.mp h).2).2
        exact mem_biUnion.mpr ⟨S,hS,mem_inter.mpr
          ⟨(mem_inter.mp h).1,hg ▸ G.mem_inside_tightGroup hD hD a⟩⟩
  · rw [disjoint_left]
    intro a ha hb
    obtain ⟨T,hT,ha⟩ := mem_biUnion.mp ha
    have hg := (mem_filter.mp (mem_inter.mp hb).2).2
    have htu := (mem_erase.mp hT).2
    have hsub := (G.tightGroup_subset_iff hD hD a ⟨ht T htu,ht T htu⟩).mpr (mem_inter.mp ha).2
    rw [hg] at hsub
    exact (mem_erase.mp hT).1 (eq_of_subset_of_card_le hsub (hmax T htu)).symm

private theorem relative_bridges_card {r : V G} {D A C B : Arcs G} (hD : G.packing r D)
    (hC : C ⊆ A) (hAD : A ⊆ D) (hBD : B ⊆ D) (hAB : Disjoint A B)
    (hA : A.card = 2 * G.graphicRank A) :
    (G.relativeBridges C B).card + B.card + 2 * G.graphicRank C ≤
      2 * G.graphicRank (C ∪ B) := by
  let F := G.relativeBridges C B
  let S := B \ F
  have hFS : F ⊆ B := filter_subset _ _
  have hS : S ⊆ B := sdiff_subset
  have he : S.card + F.card = B.card := card_sdiff_add_card_eq_card hFS
  have hbound := G.packing_subset_card_le_rank hD (union_subset hAD (hS.trans hBD))
  rw [card_union_of_disjoint (hAB.mono Subset.rfl hS),hA] at hbound
  have hdim := G.graphicRank_diminishing hC S
  have hmono := G.graphicRank_mono (show C ⊆ C ∪ S from subset_union_left)
  have hr := G.graphicRank_sdiff_bridges C B F Subset.rfl
  change F.card + B.card + 2 * G.graphicRank C ≤ _
  change G.graphicRank (C ∪ B) = G.graphicRank (C ∪ S) + F.card at hr
  omega

private theorem tightUnion_restoration {r : V G} {D : Arcs G} (hD : G.packing r D) (t : ℝ)
    (U : Finset (Shore G)) (ht : ∀ T ∈ U, G.packingTight D T)
    (hclosed : ∀ T ∈ U, ∀ R ⊂ T, G.packingTight D R → R ∈ U) :
    let C := G.cheapArcs (G.tightUnion D U) t
    ∃ K ⊆ C, K.card + C.card ≤ 2 * G.graphicRank C ∧
      ∀ N, G.neighbor r D N → ∀ a ∈ C,
        G.joined (G.proj ((C ∩ N) ∪ K)) (G.ends a.1).1 (G.ends a.1).2 := by
  induction U using (measure (Finset.card : Finset (Shore G) → ℕ)).wf.induction with
  | h U ih =>
    by_cases hU : U.Nonempty
    · obtain ⟨S,hS,hmax⟩ := exists_max_image U Finset.card hU
      let V := U.erase S
      let A := G.tightUnion D V
      let P := G.cheapArcs A t
      let Q := D ∩ G.groupArcs hD hD S
      let B := G.cheapArcs Q t
      have hVlt : V.card < U.card := card_erase_lt_of_mem hS
      have hV : ∀ T ∈ V, G.packingTight D T := fun T hT => ht T (mem_of_mem_erase hT)
      have hVc : ∀ T ∈ V, ∀ R ⊂ T, G.packingTight D R → R ∈ V := by
        intro T hT R hRT hR
        have hTU := mem_of_mem_erase hT
        refine mem_erase.mpr ⟨fun he => ?_,hclosed T hTU R hRT hR⟩
        have hlt : R.card < T.card := card_lt_card hRT
        rw [he] at hlt
        exact (not_lt_of_ge (hmax T hTU)) hlt
      obtain ⟨K,hKP,hcard,hspan⟩ := ih V hVlt hV hVc
      obtain ⟨hsplit,hdis⟩ := tightUnion_erase_max G hD hS ht hclosed hmax
      have hcheap : G.cheapArcs (G.tightUnion D U) t = P ∪ B := by
        rw [hsplit,G.cheapArcs_union]
      dsimp only
      rw [hcheap]
      let F := G.relativeBridges P B
      have hFB : F ⊆ B := filter_subset _ _
      have hPB : Disjoint P B := hdis.mono (G.cheapArcs_subset A t) (G.cheapArcs_subset Q t)
      refine ⟨K ∪ F,union_subset_union hKP hFB,?_,fun N hN a ha => ?_⟩
      · have hbn := relative_bridges_card G hD (G.cheapArcs_subset A t) (G.tightUnion_subset D V)
          ((G.cheapArcs_subset Q t).trans inter_subset_left)
          (hdis.mono Subset.rfl (G.cheapArcs_subset Q t)) (G.tightUnion_card hD V hV)
        have hKB : Disjoint K F := hPB.mono hKP hFB
        rw [card_union_of_disjoint hKB,card_union_of_disjoint hPB]
        change F.card + B.card + 2 * G.graphicRank P ≤ 2 * G.graphicRank (P ∪ B) at hbn
        change K.card + P.card ≤ 2 * G.graphicRank P at hcard
        omega
      · let R := ((P ∪ B) ∩ N) ∪ (K ∪ F)
        have hp (b : Arc G) (hb : b ∈ P) :
            G.joined (G.proj R) (G.ends b.1).1 (G.ends b.1).2 := by
          apply joined_mono G (G.proj_mono ?_) (hspan N hN b hb)
          exact union_subset_union (inter_subset_inter subset_union_left Subset.rfl) subset_union_left
        have hdirect (b : Arc G) (hb : b ∈ B) (hgood : b ∈ N ∨ b ∈ F) : b ∈ R := by
          rcases hgood with h | h
          · exact mem_union_left _ (mem_inter.mpr ⟨mem_union_right _ hb,h⟩)
          · exact mem_union_right _ (mem_union_right _ h)
        rcases mem_union.mp ha with ha | ha
        · exact hp a ha
        by_cases hgood : a ∈ N ∨ a ∈ F
        · exact joined_of_mem G (mem_image_of_mem Prod.fst (hdirect a ha hgood))
        · have hbF : a ∉ F := fun h => hgood (Or.inr h)
          have hbN : a ∉ N := fun h => hgood (Or.inl h)
          have hj : G.joined (G.proj (P ∪ B.erase a)) (G.ends a.1).1 (G.ends a.1).2 := by
            by_contra hn
            exact hbF (mem_filter.mpr ⟨ha,hn⟩)
          apply G.joined_of_spans _ hj
          intro e he
          obtain ⟨b,hb,rfl⟩ := mem_image.mp he
          rcases mem_union.mp hb with hb | hb
          · exact hp b hb
          · obtain ⟨hne,hb⟩ := mem_erase.mp hb
            have hbN' : b ∈ N := by
              by_contra hn
              obtain ⟨haD,hag⟩ := mem_inter.mp (G.cheapArcs_subset Q t ha)
              obtain ⟨hbD,hbg⟩ := mem_inter.mp (G.cheapArcs_subset Q t hb)
              exact hne (G.neighbor_removed_group_injective hN
                (mem_sdiff.mpr ⟨hbD,hn⟩) (mem_sdiff.mpr ⟨haD,hbN⟩)
                (((mem_filter.mp hbg).2).trans (mem_filter.mp hag).2.symm))
            exact joined_of_mem G (mem_image_of_mem Prod.fst (hdirect b hb (Or.inl hbN')))
    · rw [not_nonempty_iff_eq_empty.mp hU]
      refine ⟨∅,empty_subset _,by simp [tightUnion,cheapArcs],?_⟩
      simp [tightUnion,cheapArcs]

end Graph

open Graph

/-- A single set of cheap arcs bounds the rank loss for every adjacent packing. -/
theorem simultaneous_rank (G : Graph) (r : V G) (D : Arcs G) (hD : G.packing r D) (t : ℝ) :
    ∃ K ⊆ G.cheapArcs D t, (K.card : ℝ) ≤ G.defect D t ∧
      ∀ N, G.neighbor r D N →
        G.graphicRank (G.cheapArcs D t ∪ G.cheapArcs N t) - G.graphicRank (G.cheapArcs N t) ≤
          (K \ N).card := by
  let U := (univ : Finset (Shore G)).filter (G.packingTight D)
  have hU (T : Shore G) (hT : T ∈ U) : G.packingTight D T := (mem_filter.mp hT).2
  have he : G.tightUnion D U = D := by
    refine Subset.antisymm (G.tightUnion_subset D U) (fun a ha => ?_)
    exact mem_biUnion.mpr ⟨univ,mem_filter.mpr ⟨mem_univ _,G.packingTight_univ hD⟩,
      mem_inter.mpr ⟨ha,by rw [G.insideArcs_univ]; exact mem_univ _⟩⟩
  obtain ⟨K,hK,hcard,hspan⟩ := Graph.tightUnion_restoration G hD t U hU
    (fun _ _ R _ hR => mem_filter.mpr ⟨mem_univ R,hR⟩)
  rw [he] at hK hcard hspan
  refine ⟨K,hK,?_,fun N hN => ?_⟩
  · dsimp [defect]
    have hn : (K.card : ℝ) + (G.cheapArcs D t).card ≤ 2 * (G.graphicRank (G.cheapArcs D t) : ℝ) := by
      exact_mod_cast hcard
    linarith
  · let P := G.cheapArcs D t
    let Q := G.cheapArcs N t
    let R := Q ∪ (K \ N)
    have hR : R ⊆ P ∪ Q := union_subset subset_union_right (sdiff_subset.trans (hK.trans subset_union_left))
    have hcarrier : (P ∩ N) ∪ K ⊆ R := by
      have hin (a : Arc G) (hp : a ∈ P) (hn : a ∈ N) : a ∈ Q :=
        mem_filter.mpr ⟨hn,(mem_filter.mp hp).2⟩
      intro a ha
      rcases mem_union.mp ha with ha | ha
      · exact mem_union_left _ (hin a (mem_inter.mp ha).1 (mem_inter.mp ha).2)
      · by_cases hn : a ∈ N
        · exact mem_union_left _ (hin a (hK ha) hn)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨ha,hn⟩)
    have hcomp := G.components_eq_of_spans (G.proj_mono hR) (fun e he => by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      rcases mem_union.mp ha with ha | ha
      · exact joined_mono G (G.proj_mono hcarrier) (hspan N hN a ha)
      · exact joined_of_mem G (mem_image_of_mem Prod.fst (mem_union_left (K \ N) ha)))
    have hr : G.graphicRank (P ∪ Q) = G.graphicRank R := by
      unfold graphicRank
      rw [hcomp]
    change G.graphicRank (P ∪ Q) - G.graphicRank Q ≤ _
    rw [hr]
    exact Nat.sub_le_iff_le_add.mpr (by simpa [R,Nat.add_comm] using G.graphicRank_add_card Q (K \ N))

end WeightedECSS
