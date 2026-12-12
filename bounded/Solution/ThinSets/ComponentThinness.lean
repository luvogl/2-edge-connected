module

public import Model
public import Solution.ThinSets.DependencyLevels
import Solution.Graph.AncestorPaths
import Solution.ThinSets.CoverThinness

/-! Bound the thinness of each retained dependency component by its level span. -/

public section
noncomputable section
open Finset Relation
set_option autoImplicit false

namespace BoundedWeights.DependencyCovers

open Graph
variable {G : Graph} {T : Edges G} {r : V G} {U W : Finset (Edges G)} (D : DependencyCovers G T r U W)

private lemma apex_on_shadow (hT : G.tree T) {P : Edges G} (hP : P ∈ W) (hW : ∀ P ∈ W, G.shadow T P) :
    G.onPath T P (D.apex P) := by
  obtain ⟨a,b,he,hApex⟩ := D.apex_spec P hP
  have hn : (G.path T a b).Nonempty := he ▸ (hW P hP).1
  exact he.symm ▸ (onPath_iff_lca_ancestor G hT r a b (D.apex P) (D.apex P) hn hApex).mpr
    ⟨Subset.rfl,Or.inl (hApex.symm ▸ inter_subset_left)⟩

private lemma apex_ancestor_of_onPath (hT : G.tree T) {P : Edges G} (hP : P ∈ W) {w : V G}
    (h : G.onPath T P w) : G.path T r (D.apex P) ⊆ G.path T r w := by
  obtain ⟨a,b,he,hApex⟩ := D.apex_spec P hP
  exact ((onPath_iff_lca_ancestor G hT r a b (D.apex P) w (he ▸ h.1) hApex).mp (he ▸ h)).1

private lemma between_on_shadow (hT : G.tree T) {P : Edges G} (hP : P ∈ W) {w s : V G}
    (hw : G.onPath T P w) (hs : G.path T r (D.apex P) ⊆ G.path T r s) (hsw : G.path T r s ⊆ G.path T r w) :
    G.onPath T P s := by
  obtain ⟨a,b,he,hApex⟩ := D.apex_spec P hP
  have hn : (G.path T a b).Nonempty := he ▸ hw.1
  have ht := ((onPath_iff_lca_ancestor G hT r a b (D.apex P) w hn hApex).mp (he ▸ hw)).2
  exact he.symm ▸ (onPath_iff_lca_ancestor G hT r a b (D.apex P) s hn hApex).mpr
    ⟨hs,ht.elim (fun h => Or.inl (hsw.trans h)) (fun h => Or.inr (hsw.trans h))⟩

private def strict_ancestor_hits (hT : G.tree T) (hU : G.reference T r U) (keep : Edges G → Prop)
    (Q : Edges G) : Finset (Edges G) := by
  classical
  exact W.filter (fun P => ReflTransGen (D.branching hT hU keep).arc P Q ∧ P ≠ Q ∧ G.onPath T P (D.apex Q))

private lemma card_strict_ancestor_hits (hT : G.tree T) (hU : G.reference T r U)
    (hW : ∀ P ∈ W, G.shadow T P) (keep : Edges G → Prop) (Q : Edges G) :
    (D.strict_ancestor_hits hT hU keep Q).card ≤ D.level Q - D.level ((D.branching hT hU keep).root Q) := by
  classical
  let B := D.branching hT hU keep
  let hits := D.strict_ancestor_hits hT hU keep
  change (hits Q).card ≤ D.level Q - D.level (B.root Q)
  induction Q using (measure B.rank).wf.induction with
  | h Q ih =>
    by_cases hh : ∃ P, B.arc P Q
    · obtain ⟨P,u,hPQ,hkeep⟩ := hh
      obtain ⟨A,hA,hmin,hlevel⟩ := exists_first_of_label D hT hU hPQ
      have hAQ : ReflTransGen B.arc A Q :=
        cover_reaches_of_apex_le D hT hU keep hPQ.1 hkeep hA hPQ.2.2.1 (hmin Q hPQ.2.2.1)
      have hAq : B.rank A < B.rank Q := (hmin P hPQ.2.1).trans_lt hPQ.2.2.2.1
      have hroot := B.root_eq_of_reaches hAQ
      have hld := level_le_of_reaches D hT hU keep (B.root_reaches A)
      have hbound := ih A hAq
      let localHits := (D.cover u).filter (fun Z => Z ≠ Q ∧ G.onPath T Z (D.apex Q))
      have hlocal : localHits.card ≤ 1 := by
        let C := (D.cover u).filter (fun Z => G.onPath T Z (D.apex Q))
        have hC : C.card ≤ 2 := (cover_two_thin D hT hPQ.1 hW).2 _
        have hQC : Q ∈ C := mem_filter.mpr ⟨hPQ.2.2.1,apex_on_shadow D hT (D.cover_subset u hPQ.1 hPQ.2.2.1) hW⟩
        have heq : localHits = C.erase Q := by
          ext e
          simp only [localHits,C,mem_filter,mem_erase]
          tauto
        rw [heq,card_erase_of_mem hQC]
        omega
      have hSub : hits Q ⊆ hits A ∪ localHits := by
        intro Z hZ
        obtain ⟨hZW,hZQ,hZne,hZpath⟩ := mem_filter.mp hZ
        have hZQ : ReflTransGen B.arc Z Q := hZQ
        have hin (hAZ : ReflTransGen B.arc A Z) : Z ∈ localHits := by
          let C := D.branching hT hU (fun v => v = u)
          have hCAQ : ReflTransGen C.arc A Q :=
            cover_reaches_of_apex_le D hT hU (fun v => v = u) hPQ.1 rfl hA hPQ.2.2.1 (hmin Q hPQ.2.2.1)
          have hsub {x y : Edges G} (hh : C.arc x y) : B.arc x y := by
            obtain ⟨v,hh,h⟩ := hh
            change v = u at h
            subst v
            exact ⟨u,hh,hkeep⟩
          have hCAZ := (B.subpaths_of_restricted_path hsub hCAQ hAZ hZQ).1
          have hZcov : Z ∈ D.cover u := by
            rcases hCAZ.cases_tail with rfl | ⟨R,_,v,hv,he⟩
            · exact hA
            · change v = u at he
              subst v
              exact hv.2.2.1
          exact mem_filter.mpr ⟨hZcov,hZne,hZpath⟩
        rcases B.reaches_comparable hZQ hAQ with hZA | hAZ
        · by_cases heq : Z = A
          · exact mem_union_right _ (hin (heq.symm ▸ ReflTransGen.refl))
          · have hZA' := apex_subset_of_reaches D hT hU keep hZA
            have hAQ' := apex_subset_of_reaches D hT hU keep hAQ
            have hmid := between_on_shadow D hT hZW hZpath hZA' hAQ'
            exact mem_union_left _ (mem_filter.mpr ⟨hZW,hZA,heq,hmid⟩)
        · exact mem_union_right _ (hin hAZ)
      have hcards := (card_le_card hSub).trans (card_union_le _ _)
      change (hits A).card ≤ D.level A - D.level (B.root A) at hbound
      change D.level (B.root A) ≤ D.level A at hld
      rw [hroot] at hbound hld
      omega
    · have hempty : hits Q = ∅ := eq_empty_iff_forall_notMem.mpr fun P hP => by
        obtain ⟨_,hp,hne,_⟩ := mem_filter.mp hP
        rcases (show ReflTransGen B.arc P Q from hp).cases_tail with h | ⟨R,_,h⟩
        · exact hne h.symm
        · exact hh ⟨R,h⟩
      simp [hempty]

theorem residue_components_thin (hT : G.tree T) (hU : G.reference T r U) (hW : ∀ P ∈ W, G.shadow T P)
    {n : ℕ} (hn : 0 < n) (i : Fin n)
    {C : Finset (Edges G)} (hC : C ∈ D.componentFamily hT hU (fun u => D.labelLevel u % n ≠ i.val)) :
    G.thin T n C := by
  classical
  let keep (u : Edges G) := D.labelLevel u % n ≠ i.val
  let B := D.branching hT hU keep
  obtain ⟨A,_,hCA⟩ := (mem_componentFamily D hT hU keep).mp hC
  have hCmem (P : Edges G) (hP : P ∈ C) : P ∈ W ∧ B.root P = B.root A := mem_filter.mp (hCA ▸ hP)
  refine ⟨fun P hP => hW P (hCmem P hP).1,fun w => ?_⟩
  let on := C.filter (fun P => G.onPath T P w)
  change on.card ≤ n
  by_cases he : on.Nonempty
  · obtain ⟨Q,hQ,hmax⟩ := exists_max_image on B.rank he
    obtain ⟨hQC,hQw⟩ := mem_filter.mp hQ
    obtain ⟨hQW,hQR⟩ := hCmem Q hQC
    let hits := D.strict_ancestor_hits hT hU keep Q
    have hsub : on ⊆ insert Q hits := by
      intro P hp
      by_cases hPq : P = Q
      · exact mem_insert.mpr (Or.inl hPq)
      obtain ⟨hPC,hPw⟩ := mem_filter.mp hp
      obtain ⟨hPW,hPR⟩ := hCmem P hPC
      have hLink : ReflTransGen B.arc P Q := by
        rcases overlap_comparable D hT hU keep hPW hQW hPw hQw (hPR.trans hQR.symm) with h | h
        · exact h
        · exact (not_lt_of_ge (hmax P hp) (B.reaches_rank_lt h (Ne.symm hPq))).elim
      have hPQ := apex_subset_of_reaches D hT hU keep hLink
      have hQw := apex_ancestor_of_onPath D hT hQW hQw
      exact mem_insert_of_mem (mem_filter.mpr ⟨hPW,hLink,hPq,between_on_shadow D hT hPW hPw hPQ hQw⟩)
    have hcount := (card_le_card hsub).trans (card_insert_le Q hits)
    have hcap := card_strict_ancestor_hits D hT hU hW keep Q
    have hgap := kept_level_gap D hT hU hn i (B.root_reaches Q)
    change hits.card ≤ D.level Q - D.level (B.root Q) at hcap
    change D.level Q - D.level (B.root Q) < n at hgap
    omega
  · simp [not_nonempty_iff_eq_empty.mp he]

end BoundedWeights.DependencyCovers
