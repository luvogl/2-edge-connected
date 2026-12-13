module

public import Solution.Banks.BlockPruning
import Mathlib.Tactic

/-! The retained blocks become a union of paths after opening their triangles. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

variable {V : Type} [Fintype V] (G : SimpleGraph V)

@[expose] def retainedBlocks : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∃ S : Block G, S ∉ removedBlocks G ∧ u ∈ S.val ∧ v ∈ S.val
  symm := ⟨by
    rintro u v ⟨h,S,hS,hu,hv⟩
    exact ⟨h.symm,S,hS,hv,hu⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

@[expose] def retainedPaths : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∃ S : Block G, S ∉ removedBlocks G ∧ u ∈ S.val ∧ v ∈ S.val ∧
    (S.val.card = 2 ∨ ¬ Articulation G u ∨ ¬ Articulation G v)
  symm := ⟨by
    rintro u v ⟨h,S,hS,hu,hv,hEnd⟩
    exact ⟨h.symm,S,hS,hv,hu,by tauto⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

theorem retainedPaths_le_blocks : retainedPaths G ≤ retainedBlocks G := by
  rintro u v ⟨h,S,hS,hu,hv,_⟩
  exact ⟨h,S,hS,hu,hv⟩

private theorem retained_block_articulations (S : Block G) (hS : S ∉ removedBlocks G) :
    (S.val.filter (Articulation G)).card = 2 := by
  rw [← blockSpine_right_degree G]
  by_contra hn
  exact hS (mem_filter.mpr ⟨mem_univ _,Or.inl hn⟩)

private theorem surviving_articulation_degree {S : Block G} (hS : S ∉ removedBlocks G)
    {u : V} (hu : u ∈ S.val) (hArt : Articulation G u) :
    (blockSpine G).degree (Sum.inl u) ≤ 2 := by
  by_contra! hn
  exact hS (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨u,⟨hu,hArt⟩,hn⟩⟩)

theorem retainedPaths_acyclic (hG : NoLongCycles G) : (retainedPaths G).IsAcyclic := by
  refine SimpleGraph.isAcyclic_iff_forall_not_isCycle.mpr ?_
  intro v p hp
  have hLe : retainedPaths G ≤ G := fun _ _ h => h.1
  have hN := hG v (p.mapLe hLe) (hp.mapLe hLe)
  rw [SimpleGraph.Walk.length_map] at hN
  have hLen : p.length = 3 := Nat.le_antisymm hN hp.three_le_length
  obtain ⟨S,hS⟩ := SimpleGraph.is3Clique_iff_exists_cycle_length_three.mpr ⟨v,p,hp,hLen⟩
  let T : Block G := ⟨S,triangle_is_block G (hS.mono hLe)⟩
  have hEdge {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
      T ∉ removedBlocks G ∧ (S.card = 2 ∨ ¬ Articulation G a ∨ ¬ Articulation G b) := by
    obtain ⟨_,B,hB,haB,hbB,hOther⟩ := hS.isClique ha hb hne
    have hEq : B = T := Subtype.ext (blocks_eq_of_shared_pair G hG B.property T.property hne haB hbB ha hb)
    subst B
    exact ⟨hB,hOther⟩
  obtain ⟨a,b,c,hab,hac,hbc,hEq⟩ := card_eq_three.mp hS.card_eq
  have hT := (hEdge (hEq.symm ▸ mem_insert_self _ _) (hEq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)) hab).1
  have hCount := retained_block_articulations G T hT
  obtain ⟨u,w,huw,hUW⟩ := card_eq_two.mp hCount
  have hu : u ∈ S.filter (Articulation G) := hUW.symm ▸ mem_insert_self _ _
  have hw : w ∈ S.filter (Articulation G) := hUW.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have he := (hEdge (mem_filter.mp hu).1 (mem_filter.mp hw).1 huw).2
  rcases he with he | he | he
  · have hh := hS.card_eq
    omega
  · exact he (mem_filter.mp hu).2
  · exact he (mem_filter.mp hw).2

section Degree

local instance : DecidableRel (retainedPaths G).Adj := fun _ _ => Classical.propDecidable _
local instance : DecidableRel (blockSpine G).Adj := fun _ _ => Classical.propDecidable _

theorem retainedPaths_degree (v : V) :
    (retainedPaths G).degree v ≤ 2 := by
  classical
  by_cases hv : Articulation G v
  · by_cases hN : ((retainedPaths G).neighborFinset v).Nonempty
    · let A := (retainedPaths G).neighborFinset v
      have hEx (w : {w // w ∈ A}) :
          ∃ S : Block G, S ∉ removedBlocks G ∧ v ∈ S.val ∧ w.val ∈ S.val ∧
            (S.val.card = 2 ∨ ¬ Articulation G v ∨ ¬ Articulation G w.val) :=
        (((retainedPaths G).mem_neighborFinset _ _).mp w.property).2
      let f (w : {w // w ∈ A}) : (blockSpine G).neighborFinset (Sum.inl v) :=
        ⟨Sum.inr (hEx w).choose,((blockSpine G).mem_neighborFinset _ _).mpr ⟨(hEx w).choose_spec.2.1,hv⟩⟩
      have hBlock (u w : {w // w ∈ A}) (he : f u = f w) : u = w := by
        let S := (hEx u).choose
        have hSame : (hEx w).choose = S := (Sum.inr.inj (congrArg Subtype.val he)).symm
        obtain ⟨hS,hvS,huS,hU⟩ := (hEx u).choose_spec
        obtain ⟨_,_,hwS,hW⟩ := hSame ▸ (hEx w).choose_spec
        have hUn : u.val ≠ v := (((retainedPaths G).mem_neighborFinset _ _).mp u.property).ne.symm
        have hWn : w.val ≠ v := (((retainedPaths G).mem_neighborFinset _ _).mp w.property).ne.symm
        apply Subtype.ext
        by_cases hTwo : S.val.card = 2
        · have hvu : ({v,u.val} : Finset V) = S.val :=
            eq_of_subset_of_card_le (insert_subset hvS (singleton_subset_iff.mpr huS)) (by simp [hTwo,hUn.symm])
          rw [← hvu] at hwS
          exact (mem_singleton.mp ((mem_insert.mp hwS).resolve_left hWn)).symm
        · let P := S.val.filter (fun z => ¬ Articulation G z)
          have hLeft : P.card ≤ 1 := by
            have hh := card_filter_add_card_filter_not (s := S.val) (Articulation G)
            have hc := retained_block_articulations G S hS
            have hm := S.property.card_two_or_three
            change _ + P.card = _ at hh
            omega
          apply (card_le_one_iff.mp hLeft)
          · exact mem_filter.mpr ⟨huS,(hU.resolve_left hTwo).resolve_left (not_not.mpr hv)⟩
          · exact mem_filter.mpr ⟨hwS,(hW.resolve_left hTwo).resolve_left (not_not.mpr hv)⟩
      obtain ⟨w,hw⟩ := hN
      have hS := (hEx ⟨w,hw⟩).choose_spec
      have hLe := Fintype.card_le_of_injective f (fun u w he => hBlock u w he)
      rw [Fintype.card_coe,Fintype.card_coe,SimpleGraph.card_neighborFinset_eq_degree] at hLe
      exact hLe.trans (surviving_articulation_degree G hS.1 hS.2.1 hv)
    · rw [← SimpleGraph.card_neighborFinset_eq_degree,not_nonempty_iff_eq_empty.mp hN,card_empty]
      omega
  · by_cases hN : ((retainedPaths G).neighborFinset v).Nonempty
    · obtain ⟨w,hw⟩ := hN
      obtain ⟨_,S,_,hvS,_,_⟩ := ((retainedPaths G).mem_neighborFinset _ _).mp hw
      have hs : (retainedPaths G).neighborFinset v ⊆ S.val.erase v := by
        intro u hu
        obtain ⟨h,T,_,hvT,huT,_⟩ := ((retainedPaths G).mem_neighborFinset _ _).mp hu
        have he : T = S := by
          by_contra hn
          exact hv ⟨T,S,hn,hvT,hvS⟩
        exact mem_erase.mpr ⟨h.ne.symm,he ▸ huT⟩
      have hCard := card_le_card hs
      rw [SimpleGraph.card_neighborFinset_eq_degree,card_erase_of_mem hvS] at hCard
      have he := S.property.card_two_or_three
      omega
    · rw [← SimpleGraph.card_neighborFinset_eq_degree,not_nonempty_iff_eq_empty.mp hN,card_empty]
      omega

end Degree

theorem retainedPaths_connect (u v : V) :
    (retainedPaths G).Reachable u v ↔ (retainedBlocks G).Reachable u v := by
  refine ⟨fun h => h.mono (retainedPaths_le_blocks G),?_⟩
  rintro ⟨p⟩
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons a b c h p ih =>
    apply SimpleGraph.Reachable.trans _ ih
    obtain ⟨hab,S,hS,ha,hb⟩ := h
    by_cases hKeep : S.val.card = 2 ∨ ¬ Articulation G a ∨ ¬ Articulation G b
    · exact SimpleGraph.Adj.reachable (show (retainedPaths G).Adj a b from ⟨hab,S,hS,ha,hb,hKeep⟩)
    · push Not at hKeep
      obtain ⟨hne,hArtA,hArtB⟩ := hKeep
      have hCard := S.property.card_two_or_three
      have hPair : ({a,b} : Finset V) ⊆ S.val.filter (Articulation G) :=
        insert_subset (mem_filter.mpr ⟨ha,hArtA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb,hArtB⟩))
      have hAB : ({a,b} : Finset V) = S.val.filter (Articulation G) :=
        eq_of_subset_of_card_le hPair (by simp [retained_block_articulations G S hS,hab.ne])
      have hNum : ({a,b} : Finset V).card = 2 := by simp [hab.ne]
      obtain ⟨z,hz,hzAB⟩ := exists_mem_notMem_of_card_lt_card
        (show ({a,b} : Finset V).card < S.val.card from by omega)
      have hzA : z ≠ a := fun e => hzAB (e.symm ▸ mem_insert_self _ _)
      have hzB : z ≠ b := fun e => hzAB (e.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      have hn : ¬ Articulation G z := fun hp => hzAB (hAB.symm ▸ mem_filter.mpr ⟨hz,hp⟩)
      have hAZ : (retainedPaths G).Adj a z :=
        ⟨S.property.clique ha hz hzA.symm,S,hS,ha,hz,Or.inr (Or.inr hn)⟩
      have hZB : (retainedPaths G).Adj z b :=
        ⟨S.property.clique hz hb hzB,S,hS,hz,hb,Or.inr (Or.inl hn)⟩
      exact hAZ.reachable.trans hZB.reachable

end WeightedECSS.Bank
