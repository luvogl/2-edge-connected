module

public import Solution.Paths.EndWitnesses
import Solution.Paths.WorkingPurchase
import Solution.Paths.OpenChain
import Solution.Paths.WorkingPieces
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.ForestPaths
import Solution.Graph.PathEnds
import Solution.Graph.RootedSegments
import Solution.Graph.RobustConnectivity
import Mathlib.Tactic

/-! An extreme purchase protects the omissions at a split end child of the chain. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem end_child_guard {F X R J H W : Edges G} {U : Finset (Shore G)} (h : G.provisional F X R J U)
    (hp : G.chainPurchase F X R J H) (hw : G.EndWitnesses F R J X W) (hWH : W ⊆ H)
    {C D S : Shore G} (hC : C ∈ G.usedOpenPieces (F \ R) J) (hD : D ∈ G.pieceChildren F C)
    {f j e : E G} (hf : G.cut (F ∪ H) S = {f}) (hfD : f ∈ G.componentEdges F D)
    (hj : G.cut J D = {j}) (he : e ∈ G.internal X C) : e ∉ G.cut X S := by
  intro heS
  let T := (F \ R) ∪ J
  let Z := G.componentEdges F D
  obtain ⟨hDF,hDC⟩ := mem_filter.mp hD
  obtain ⟨hOpen,hUsed⟩ := mem_filter.mp hC
  have hComp := (mem_filter.mp hOpen).1
  have hReg := G.used_piece_region h hComp hUsed
  have hfF := (G.mem_componentEdges.mp hfD).1
  have hfT : f ∈ T := mem_union_left _ (mem_sdiff.mpr ⟨hfF,
    G.eligible_edges_unsplit h hfF (hReg (hDC (G.mem_componentEdges.mp hfD).2))⟩)
  have hfSide := ((G.mem_cut_iff _ _ _).mp (hf ▸ mem_singleton_self f)).2
  have hfFcut : G.cut F S = {f} := Subset.antisymm ((G.cut_mono subset_union_left S).trans_eq hf)
    (singleton_subset_iff.mpr ((G.mem_cut_iff _ _ _).mpr ⟨hfF,hfSide⟩))
  have hCutT : G.cut T S = {f} := Subset.antisymm
    ((G.working_cut_subset hp (by rw [hf,card_singleton])).trans_eq hf)
      (singleton_subset_iff.mpr ((G.mem_cut_iff _ _ _).mpr ⟨hfT,hfSide⟩))
  have hTCutD : G.cut T D = {j} := by
    have hFCut : G.cut F D = ∅ := by
      obtain ⟨u,rfl⟩ := (G.mem_components_iff _ _).mp hDF
      exact G.cut_component F u
    have hPCut : G.cut (F \ R) D = ∅ := subset_empty.mp ((G.cut_mono sdiff_subset D).trans_eq hFCut)
    rw [G.cut_union,hPCut,empty_union,hj]
  have hJCut := (G.mem_cut_iff _ _ _).mp (hTCutD ▸ mem_singleton_self j)
  have hJMem := (G.mem_cut_iff _ _ _).mp (hj ▸ mem_singleton_self j)
  have hjC : j ∈ G.internal J C := by
    have hIn (u v : V G) (hu : u ∈ D) (hJoin : G.joined T u v) : v ∈ C := by
      exact G.component_eq_of_mem hComp (hDC hu) ▸ (G.mem_component_iff _ _ _).mpr hJoin
    have hjT := G.joined_of_mem hJCut.1
    by_cases hL : (G.ends j).1 ∈ D
    · exact mem_filter.mpr ⟨hJMem.1,hDC hL,hIn _ _ hL hjT⟩
    · have hR : (G.ends j).2 ∈ D := by by_contra hn; exact hJCut.2 (iff_of_false hL hn)
      exact mem_filter.mpr ⟨hJMem.1,hIn _ _ hR (G.joined_symm hjT),hDC hR⟩
  let r := if (G.ends j).1 ∈ D then (G.ends j).1 else (G.ends j).2
  let w := if (G.ends j).1 ∈ D then (G.ends j).2 else (G.ends j).1
  have hrw : r ∈ D ∧ w ∉ D ∧ w ∈ C ∧
      ((r = (G.ends j).1 ∧ w = (G.ends j).2) ∨ (r = (G.ends j).2 ∧ w = (G.ends j).1)) := by
    by_cases hL : (G.ends j).1 ∈ D
    · have hR : (G.ends j).2 ∉ D := fun hh => hJCut.2 (iff_of_true hL hh)
      simp [r,w,hL,hR,(mem_filter.mp hjC).2.2]
    · have hR : (G.ends j).2 ∈ D := by by_contra hn; exact hJCut.2 (iff_of_false hL hn)
      simp [r,w,hL,hR,(mem_filter.mp hjC).2.1]
  have hjf : j ≠ f := fun hjf => h.2.1 j ((mem_filter.mp (h.2.2.2.2.2.2.1 hJMem.1)).1)
    (G.joined_of_mem (hjf.symm ▸ hfF))
  have hrwS : r ∈ S ↔ w ∈ S := by
    have hNo : ¬ j ∈ G.cut T S := fun h => hjf (mem_singleton.mp (hCutT ▸ h))
    have hside : (G.ends j).1 ∈ S ↔ (G.ends j).2 ∈ S := by
      by_contra hn
      exact hNo ((G.mem_cut_iff _ _ _).mpr ⟨hJCut.1,hn⟩)
    rcases hrw.2.2.2 with ⟨hr,hw⟩ | ⟨hr,hw⟩
    · simpa only [hr,hw] using hside
    · simpa only [hr,hw] using hside.symm
  have hOut (v : V G) (hvC : v ∈ C) (hvD : v ∉ D) : v ∈ S ↔ w ∈ S := by
    have hjT := G.joined_in_component hComp hvC hrw.2.2.1
    have hW := (G.joined_erase_iff_of_singleton_cut hTCutD hjT).mpr (iff_of_false hvD hrw.2.1)
    have hfEnds := (G.mem_componentEdges.mp hfD).2
    have hNo (u : V G) (hu : u ∈ D) (hc : G.joined (T.erase j) v u) : False := by
      have h := (G.joined_erase_iff_of_singleton_cut hTCutD (G.joined_mono (erase_subset _ _) hc)).mp hc
      exact hvD (h.mpr hu)
    have h := G.joined_erase_of_avoids_endpoints (e := f) hW (hNo _ hfEnds) (hNo _ ((G.componentEnds hDF hfF).mp hfEnds))
    exact (G.joined_erase_iff_of_singleton_cut hCutT hjT).mp (G.joined_mono (fun a ha =>
      mem_erase.mpr ⟨(mem_erase.mp ha).1,(mem_erase.mp (mem_erase.mp ha).2).2⟩) h)
  have hDdegree (u : V G) (hu : u ∈ D) : G.degree F u ≤ 2 := by
    have hEq := G.degree_on_used_piece h hComp hUsed (hDC hu)
    rw [← hEq]
    exact (G.degree_mono ((filter_subset _ _).trans subset_union_left) u).trans (h.2.2.2.2.2.2.2 u)
  have hDpaths := G.componentEdges_paths h.1 hDF hDdegree
  have hDcomp := G.component_of_componentEdges hDF
  have hZZ : G.componentEdges Z D = Z := by
    ext a
    rw [G.mem_componentEdges]
    exact ⟨And.left,fun ha => ⟨ha,(G.mem_componentEdges.mp ha).2⟩⟩
  have hZpos : (G.componentEdges Z D).Nonempty := hZZ.symm ▸ ⟨f,hfD⟩
  have hrOld : G.degree F r ≤ 1 := by
    have hrT := h.2.2.2.2.2.2.2 r
    have hD := G.degree_on_used_piece h hComp hUsed (hDC hrw.1)
    have hjCut : j ∈ G.cut J {r} := (G.mem_cut_iff _ _ _).mpr ⟨hJMem.1,by
      have hrwN : r ≠ w := fun hh => hrw.2.1 (hh ▸ hrw.1)
      rcases hrw.2.2.2 with ⟨hr,hw⟩ | ⟨hr,hw⟩
      · simp [← hr,← hw,Ne.symm hrwN]
      · simp [← hr,← hw,Ne.symm hrwN]⟩
    have hJPos : 0 < (G.cut J {r}).card := card_pos.mpr ⟨j,hjCut⟩
    have hDis : Disjoint (G.cut (F \ R) {r}) (G.cut J {r}) := disjoint_left.mpr fun a ha hb =>
      h.2.1 a (mem_filter.mp (h.2.2.2.2.2.2.1 ((G.mem_cut_iff _ _ _).mp hb).1)).1
        (G.joined_of_mem (mem_sdiff.mp ((G.mem_cut_iff _ _ _).mp ha).1).1)
    change (G.cut T {r}).card ≤ 2 at hrT
    rw [G.cut_union,card_union_of_disjoint hDis] at hrT
    have hLe := G.degree_mono (filter_subset _ _ : G.internal (F \ R) C ⊆ F \ R) r
    change G.degree (G.internal (F \ R) C) r ≤ G.degree (F \ R) r at hLe
    rw [hD] at hLe
    change G.degree F r ≤ (G.cut (F \ R) {r}).card at hLe
    omega
  have hRpos : 0 < G.degree F r := by
    have hf0 := (G.mem_componentEdges.mp hfD).2
    have hf1 := (G.componentEnds hDF hfF).mp hf0
    have hn := G.forest_ends_ne h.1 hfF
    by_cases hr : r = (G.ends f).1
    · exact card_pos.mpr ((G.joined_in_component hDF hrw.1 hf1) {r} ⟨mem_singleton_self _,fun h =>
        hn (hr.symm.trans (mem_singleton.mp h).symm)⟩)
    · exact card_pos.mpr ((G.joined_in_component hDF hrw.1 hf0) {r} ⟨mem_singleton_self _,fun h => hr (mem_singleton.mp h).symm⟩)
  have hR1 : G.degree F r = 1 := by omega
  have hrZ : G.degree Z r = 1 := by rw [G.degree_componentEdges hDF,ite_eq_left hrw.1,hR1]
  obtain ⟨o,hFirst,_⟩ := G.component_order_at_endpoint hDpaths hDcomp hZpos hrw.1 hrZ
  let q := o.last
  have hqD : q ∈ D := o.last_mem
  have hqF : G.degree F q = 1 := by
    have hq := o.last_degree
    change G.degree Z q = 1 at hq
    rwa [G.degree_componentEdges hDF,ite_eq_left hqD] at hq
  have hneq : r ≠ q := by
    intro heq
    have hSize : 2 ≤ D.card := by
      have hn := G.forest_ends_ne h.1 hfF
      exact one_lt_card.mpr ⟨_,(G.mem_componentEdges.mp hfD).2,_,(G.componentEnds hDF hfF).mp (G.mem_componentEdges.mp hfD).2,hn⟩
    obtain ⟨u,hu,huq⟩ := exists_mem_ne hSize q
    have hLe := o.last_rank u hu
    have hzero : o.rank q = 0 := (hFirst.trans heq) ▸ o.first_rank
    rw [hzero] at hLe
    exact huq (o.rank_injective hu hqD (Nat.le_antisymm hLe (Nat.zero_le _)|>.trans hzero.symm))
  have hqR : ¬ (q ∈ S ↔ r ∈ S) := G.path_terminals_cross_singleton h.1 hDF hDdegree hqD hrw.1 hneq.symm hqF.le hR1.le hfFcut hfD
  have hqJ : G.cut J {q} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzJ,hzCross⟩ := (G.mem_cut_iff _ _ _).mp hz
    have hn := h.2.1 z (mem_filter.mp (h.2.2.2.2.2.2.1 hzJ)).1
    have heq : z = j := by
      apply mem_singleton.mp
      rw [← hj]
      apply (G.mem_cut_iff _ _ _).mpr
      refine ⟨hzJ,fun hh => ?_⟩
      have hs : (G.ends z).1 = q ∨ (G.ends z).2 = q := by simpa only [mem_singleton] using (show
        (G.ends z).1 ∈ ({q} : Shore G) ∨ (G.ends z).2 ∈ ({q} : Shore G) from by tauto)
      rcases hs with hs | hs
      · exact hn (G.joined_in_component hDF (hs.symm ▸ hqD) (hh.mp (hs.symm ▸ hqD)))
      · exact hn (G.joined_in_component hDF (hh.mpr (hs.symm ▸ hqD)) (hs.symm ▸ hqD))
    subst z
    have hwN : w ≠ q := fun hh => hrw.2.1 (hh.symm ▸ hqD)
    rcases hrw.2.2.2 with ⟨hr,hw⟩ | ⟨hr,hw⟩
    · exact hzCross (by simp [← hr,← hw,hneq,hwN])
    · exact hzCross (by simp [← hr,← hw,hneq,hwN])
  have hqC := hDC hqD
  have hQDeg : G.degree T q = 1 := by
    change (G.cut T {q}).card = 1
    rw [G.cut_union,hqJ,union_empty]
    have hLe := G.degree_mono (filter_subset _ _ : G.internal (F \ R) C ⊆ F \ R) q
    have hEq := G.degree_on_used_piece h hComp hUsed hqC
    have hUp := G.degree_mono (sdiff_subset : F \ R ⊆ F) q
    change G.degree (F \ R) q = 1
    change G.degree (G.internal (F \ R) C) q ≤ G.degree (F \ R) q at hLe
    rw [hEq,hqF] at hLe
    exact le_antisymm (hUp.trans hqF.le) hLe
  have hqEnd : q ∈ G.chainEnds (F \ R) J := mem_filter.mpr ⟨mem_univ _,hQDeg,G.component_eq_of_mem hComp hqC ▸ hC⟩
  have hE : e ∈ G.endAttachments F R J X q := by
    rw [endAttachments,G.component_eq_of_mem hComp hqC,G.component_eq_of_mem hDF hqD]
    refine mem_inter.mpr ⟨he,(G.mem_cut_iff _ _ _).mpr ⟨(mem_filter.mp he).1,fun hs => ?_⟩⟩
    by_cases hL : (G.ends e).1 ∈ D
    · exact h.2.1 e (mem_filter.mp he).1 (G.joined_in_component hDF hL (hs.mp hL))
    · have hR : (G.ends e).2 ∉ D := fun hh => hL (hs.mpr hh)
      exact ((G.mem_cut_iff _ _ _).mp heS).2 ((hOut _ (mem_filter.mp he).2.1 hL).trans
        (hOut _ (mem_filter.mp he).2.2 hR).symm)
  obtain ⟨a,ha,haA,haRank⟩ := hw.extreme q hqEnd e hE
  let u := G.chainAttachment F q e
  let z := G.chainAttachment F q a
  have hSides (d : E G) (hd : d ∈ G.endAttachments F R J X q) :
      let p := G.chainAttachment F q d
      (p ∈ S ↔ r ∈ S) ↔ ((G.ends d).1 ∈ S ↔ (G.ends d).2 ∈ S) := by
    dsimp only
    have hends := (mem_filter.mp (mem_inter.mp hd).1).2
    rw [G.component_eq_of_mem hComp hqC] at hends
    obtain ⟨_,hs⟩ := G.attachment_sides hd
    rw [G.component_eq_of_mem hDF hqD] at hs
    rcases hs with ⟨hP,hO⟩ | ⟨hP,hO⟩
    · rw [hP,← (hOut _ hends.2 hO).trans hrwS.symm]
    · rw [hP,← (hOut _ hends.1 hO).trans hrwS.symm]
      exact Iff.comm
  have huR : ¬ (u ∈ S ↔ r ∈ S) := not_congr (hSides e hE) |>.mpr ((G.mem_cut_iff _ _ _).mp heS).2
  have huQ : q ∈ S ↔ u ∈ S := by tauto
  have huD : u ∈ D := G.component_eq_of_mem hDF hqD ▸ (G.attachment_sides hE).1
  have hzD : z ∈ D := G.component_eq_of_mem hDF hqD ▸ (G.attachment_sides haA).1
  have hSub := G.attachment_path_mono h.1 (by rwa [G.component_eq_of_mem hDF hqD]) hqF hE haA haRank
  have hNot : f ∉ G.path F q u := fun h => (mem_filter.mp h).2.2
    ((G.joined_erase_iff_of_singleton_cut hfFcut (G.joined_in_component hDF hqD huD)).mpr huQ)
  have hzF := G.joined_in_component hDF hqD hzD
  have hzE : G.joined (F.erase f) q z := by
    by_contra hn
    exact hNot (hSub (mem_filter.mpr ⟨hfF,hzF,hn⟩))
  have hzQ := (G.joined_erase_iff_of_singleton_cut hfFcut hzF).mp hzE
  have haSide : ¬ ((G.ends a).1 ∈ S ↔ (G.ends a).2 ∈ S) := fun h => hqR (hzQ.trans ((hSides a haA).mpr h))
  have haCut : a ∈ G.cut (F ∪ H) S := (G.mem_cut_iff _ _ _).mpr ⟨mem_union_right _ (hWH ha),haSide⟩
  have haf := mem_singleton.mp (hf ▸ haCut)
  exact h.2.1 a (hw.subset ha) (G.joined_of_mem (haf.symm ▸ hfF))

end WeightedECSS.Graph
