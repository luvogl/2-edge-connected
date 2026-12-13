module

public import Solution.Ascending.MergerPathTransfer
public import Solution.Paths.EndWitnessCuts
import Solution.Ascending.MergerBankRule
import Solution.Ascending.MergerSplitCuts
import Solution.Ascending.LocalCrossings
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Paths.WorkingPurchase
import Solution.Paths.WorkingPieces
import Solution.Parameters
import Mathlib.Tactic

/-! Verify the physical cut tests for a purchase made from a provisional matching. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

variable (c : Merger)

theorem exposed_scoped_singleton {R J H : Edges c.G} (hP : c.scopedGraph.chainPurchase c.scopedForest c.X R J H)
    {S : Shore c.G} {f : E c.G} (hS : c.G.exposed c.a.x (c.after H) (c.reserveAfter H) S)
    (hf : c.G.cut (c.after H) S = {f}) (hDef : (c.G.cut (c.deferred H) S).Nonempty) :
    c.scopedGraph.cut (c.scopedForest ∪ H) (c.scopedShore S) = {f} := by
  have hSub : c.scopedGraph.cut (c.scopedForest ∪ H) (c.scopedShore S) ⊆ {f} := by
    rw [← hf,c.scoped_cut_after hP.1 hS]
    exact union_subset inter_subset_left (c.G.cut_mono subset_union_right _)
  obtain ⟨e,he⟩ := hDef
  obtain ⟨heD,heS⟩ := (c.G.mem_cut_iff _ _ _).mp he
  have heN := c.scoped_deferrals hP.1 heD
  have heQ : e ∈ c.scopedGraph.cut c.X (c.scopedShore S) := by
    rw [c.cut_scoped c.external_supported,c.a.workingGraph_cut c.n_pos _ (c.exposed_flat hP.1 hS)]
    exact (c.G.mem_cut_iff _ _ _).mpr ⟨(mem_sdiff.mp (mem_filter.mp heD).1).1,heS⟩
  have heJoin := hP.2.2.1 e (mem_filter.mp heN).1
  have hN : (c.scopedGraph.cut (c.scopedForest ∪ H) (c.scopedShore S)).Nonempty := by
    by_contra hn
    exact ((c.scopedGraph.mem_cut_iff _ _ _).mp heQ).2
      ((c.scopedGraph.joined_iff _ _ _).mp heJoin _ (not_nonempty_iff_eq_empty.mp hn))
  obtain ⟨d,hd⟩ := hN
  exact Subset.antisymm hSub (singleton_subset_iff.mpr (mem_singleton.mp (hSub hd) ▸ hd))

theorem path_consecutive_transfer {R J H : Edges c.G} (hJ : c.Matching J) (hR : c.Splits R)
    (hP : c.scopedGraph.chainPurchase c.scopedForest c.X R J H) {e : E c.G} (he : e ∈ c.deferred H) :
    c.scopedGraph.consecutive c.scopedForest J e ↔ c.Q.consecutive c.old (c.openChainConnectors R J) e := by
  have heX := (mem_sdiff.mp (mem_filter.mp he).1).1
  have hJX := c.matching_subset hJ
  constructor
  · rintro ⟨j,hj,hBank⟩
    obtain ⟨C,hC,heC⟩ := hP.2.2.2 e (c.scoped_deferrals hP.1 he)
    exact ⟨j,c.scopedGraph.same_bank_open_connector (c.provisional hJ hR) hC heC hj hBank,(c.scoped_same_bank heX (hJX hj)).mp hBank⟩
  · rintro ⟨j,hj,hBank⟩
    have hjJ := c.scopedGraph.openConnectors_subset _ _ hj
    exact ⟨j,hjJ,(c.scoped_same_bank heX (hJX hjJ)).mpr hBank⟩

theorem path_split_child {R J H W : Edges c.G} (hJ : c.Matching J) (hR : c.Splits R)
    (hP : c.scopedGraph.chainPurchase c.scopedForest c.X R J H)
    (hw : c.scopedGraph.EndWitnesses c.scopedForest R J c.X W) (hWH : W ⊆ H)
    {S : Shore c.G} {f : E c.G} (hS : c.G.exposed c.a.x (c.after H) (c.reserveAfter H) S)
    (hf : c.G.cut (c.after H) S = {f}) (hfA : c.G.cut c.A S = {f})
    (hDef : (c.G.cut (c.deferred H) S).Nonempty) :
    ∃ v ∈ c.kids, c.a.eligibleChild c.i v ∧ (c.G.cut (c.G.internal c.A v) S).Nonempty ∧
      2 ≤ (c.G.cut (c.openChainConnectors R J) v).card := by
  let N := c.scopedGraph
  let F := c.scopedForest
  let T := (F \ R) ∪ J
  let K := c.openChainConnectors R J
  let Q := c.scopedShore S
  let D := c.deferred H
  have hProv := c.provisional hJ hR
  have hfN := c.exposed_scoped_singleton hP hS hf hDef
  have hs : (N.cut (F ∪ H) Q).card = 1 := by rw [hfN,card_singleton]
  have hFlat := c.exposed_flat hP.1 hS
  obtain ⟨e,he⟩ := hDef
  have heD := ((c.G.mem_cut_iff _ _ _).mp he).1
  have heX := (mem_sdiff.mp (mem_filter.mp heD).1).1
  have heN : e ∈ N.cut c.X Q := by
    rw [c.cut_scoped c.external_supported,c.a.workingGraph_cut c.n_pos _ hFlat]
    exact (c.G.mem_cut_iff _ _ _).mpr ⟨heX,((c.G.mem_cut_iff _ _ _).mp he).2⟩
  obtain ⟨C,hC,heC⟩ := hP.2.2.2 e (c.scoped_deferrals hP.1 heD)
  have hUsed := N.open_piece_used_of_label hProv hC heC
  have hComp := (mem_filter.mp hC).1
  have hRegion := N.used_piece_region hProv hComp (mem_filter.mp hUsed).2
  have heEnds := (mem_filter.mp heC).2
  have hJoin := N.working_piece_joined hComp heEnds.1 heEnds.2
  have hCutC : (N.cut (N.internal T C) Q).Nonempty := by
    by_contra hN
    exact ((N.mem_cut_iff _ _ _).mp heN).2 ((N.joined_iff _ _ _).mp hJoin _ (not_nonempty_iff_eq_empty.mp hN))
  obtain ⟨a,ha⟩ := hCutC
  have haEq := mem_singleton.mp (hfN ▸ N.working_cut_subset hP hs (N.cut_mono (filter_subset _ _) _ ha))
  have hfC : f ∈ N.internal T C := haEq ▸ (N.mem_cut_iff _ _ _).mp ha |>.1
  have hfOld : f ∈ c.A := ((c.G.mem_cut_iff _ _ _).mp (hfA ▸ mem_singleton_self f)).1
  have hfNo : f ∉ J := fun h => c.a.external_crosses_old c.pre (c.matching_subset hJ h) (c.G.joined_of_mem hfOld)
  have hfF : f ∈ F := (mem_sdiff.mp ((mem_union.mp (mem_filter.mp hfC).1).resolve_right hfNo)).1
  have hfL := (mem_filter.mp hfC).2.1
  have hScope : c.vertex (c.G.ends f).1 ∈ c.scope := (mem_filter.mp (c.scopedForest_supported hfF)).2.1
  have hQeligible := (c.scoped_eligible_vertex _ hScope).mp (hRegion hfL)
  obtain ⟨v,hv,hvE,hvL⟩ := c.in_eligibleShore.mp hQeligible
  have hvR := (c.G.componentEnds (c.child_component hv) hfOld).mp hvL
  have hvSplit : (c.G.cut (c.G.internal c.A v) S).Nonempty := ⟨f,(c.G.mem_cut_iff _ _ _).mpr
    ⟨mem_filter.mpr ⟨hfOld,hvL,hvR⟩,((c.G.mem_cut_iff _ _ _).mp (hfA ▸ mem_singleton_self f)).2⟩⟩
  have hvQ := N.used_piece_child hProv hComp hRegion hfL
  change N.component F (c.projectVertex (c.vertex (c.G.ends f).1)) ∈ N.pieceChildren F C at hvQ
  rw [c.child_scoped_component hv hvL] at hvQ
  refine ⟨v,hv,hvE,hvSplit,?_⟩
  have hvK : c.G.cut K v = N.cut J (c.scopedShore v) :=
    (c.child_scoped_cut hv ((N.openConnectors_subset _ _).trans (c.matching_subset hJ))).symm.trans
      (N.used_piece_child_cut_eq hProv hUsed hvQ)
  rw [hvK]
  by_contra! hCount
  have hNon := N.used_piece_child_connectors hProv hComp (mem_filter.mp hUsed).2 hvQ
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (N.cut J (c.scopedShore v)).card = 1 from by have := card_pos.mpr hNon; omega)
  have hfD : f ∈ N.componentEdges F (c.scopedShore v) := N.mem_componentEdges.mpr ⟨hfF,by
    rw [← c.child_scoped_component hv hvL]
    exact (N.mem_component_iff _ _ _).mpr (N.joined_refl _ _)⟩
  exact N.end_child_guard hProv hP hw hWH hUsed hvQ hfN hfD hj heC heN

theorem matching_rule {R J H W : Edges c.G} (hJ : c.Matching J) (hR : c.Splits R)
    (hP : c.scopedGraph.chainPurchase c.scopedForest c.X R J H)
    (hw : c.scopedGraph.EndWitnesses c.scopedForest R J c.X W) (hWH : W ⊆ H)
    (hOrd : ¬ c.save → ∀ e ∈ c.scopedGraph.localDeferrals c.scopedForest c.X H, c.scopedGraph.consecutive c.scopedForest J e)
    (hMass : ∀ S, (c.scopedGraph.cut (c.scopedForest ∪ H) S).card = 1 →
      c.scopedGraph.mass c.a.x (c.scopedGraph.openCrossings c.scopedForest c.X J H S) ≤ (if c.save then (tinyT : ℝ) else 0)) :
    c.a.largeRule c.i c.A c.C c.save H (c.openChainConnectors R J) := by
  let K := c.openChainConnectors R J
  let D := c.deferred H
  let L := c.a.longLabels c.i c.C K D
  have hDX : D ⊆ c.X := (filter_subset _ _).trans sdiff_subset
  have hKJ : K ⊆ J := c.scopedGraph.openConnectors_subset _ _
  have hKX := hKJ.trans (c.matching_subset hJ)
  have hopen := c.matching_openChains hR hJ
  have hLong (e : E c.G) (he : e ∈ D) : e ∈ L ↔ ¬ c.scopedGraph.consecutive c.scopedForest J e :=
    (c.bank_long_iff hDX he).trans (not_congr (c.path_consecutive_transfer hJ hR hP he).symm)
  have hBank (e : E c.G) (he : e ∈ D \ L) : ∃ j ∈ K, c.Q.sameLocalBank c.old e j := by
    obtain ⟨he,hL⟩ := mem_sdiff.mp he
    by_contra hn
    exact hL ((c.bank_long_iff hDX he).mpr hn)
  refine ⟨hP.1,c.matching_purchase_connects hP,hopen,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro e he hk
    have hNo := (mem_filter.mp (c.scoped_deferrals hP.1 he)).2
    exact hNo (hP.2.1 e (mem_sdiff.mpr ⟨hKJ hk,(fun hh => (mem_sdiff.mp (mem_filter.mp he).1).2 (mem_union_right _ hh))⟩))
  · intro e he
    exact c.lift_scoped_joined hKX (hDX he)
      (c.scopedGraph.local_deferrals_join_open hP (c.scoped_deferrals hP.1 he))
  · intro hn
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have hde := (mem_filter.mp he).1
    exact (hLong e hde).mp he (hOrd hn e (c.scoped_deferrals hP.1 hde))
  · intro S hS hData
    have hSorg := hS
    obtain ⟨f,_,hf⟩ := hSorg
    have hfN := c.exposed_scoped_singleton hP hS hf hData
    have hPull : c.G.cut L S ⊆ c.scopedGraph.openCrossings c.scopedForest c.X J H (c.scopedShore S) := by
      intro e he
      obtain ⟨heL,hc⟩ := (c.G.mem_cut_iff _ _ _).mp he
      have heD := (mem_filter.mp heL).1
      have hN := c.scoped_deferrals hP.1 heD
      refine mem_filter.mpr ⟨?_,(hLong e heD).mp heL⟩
      have hSupported : c.scopedGraph.localDeferrals c.scopedForest c.X H ⊆ c.Q.internal univ c.scope :=
        ((filter_subset _ _).trans sdiff_subset).trans c.external_supported
      rw [c.cut_scoped hSupported,
        c.a.workingGraph_cut c.n_pos _ (c.exposed_flat hP.1 hS)]
      exact (c.G.mem_cut_iff _ _ _).mpr ⟨hN,hc⟩
    refine ⟨?_,?_⟩
    · have hM := (sum_le_sum_of_subset_of_nonneg hPull (fun e _ _ => (c.boxed.1 e).1)).trans
        (hMass _ (by rw [hfN,card_singleton]))
      change c.G.mass c.a.x (c.G.cut L S) ≤ (if c.save then (tinyT : ℝ) else 0) at hM
      change c.G.mass c.a.x (c.G.cut L S) ≤ _
      by_cases h : c.save <;> simpa only [h,ite_true,ite_false] using hM
    have hFcut : c.G.cut c.A S ∪ c.G.cut H S = {f} := by simpa only [after,c.G.cut_union] using hf
    have hKcut := c.open_connector_cut hP (c.matching_subset hJ) hS
    by_cases hA : c.G.cut c.A S = ∅
    · left
      refine ⟨hA,?_⟩
      by_cases hL : c.G.cut (D \ L) S = ∅
      · exact Or.inl hL
      · right
        have hFlatChild (V : Shore c.G) : c.G.cut (c.G.internal c.A V) S = ∅ :=
          subset_empty.mp ((c.G.cut_mono (filter_subset _ _) S).trans_eq hA)
        have hLabel (d : E c.G) (hd : d ∈ c.G.cut (D \ L) S) : ∃ z ∈ c.G.cut K S, c.Q.sameLocalBank c.old d z := by
          have hdD := ((c.G.mem_cut_iff _ _ _).mp hd).1
          obtain ⟨z,hz,hzB⟩ := hBank d hdD
          obtain ⟨V,hV,W,hW,hne,hVL,hVR⟩ := c.physical_children (hDX (mem_sdiff.mp hdD).1)
          have hdB := c.between_of_ends hV hW hne hVL hVR
          exact ⟨z,(c.G.mem_cut_iff _ _ _).mpr ⟨hz,
            (c.bank_side_equiv hV hW hne (hFlatChild V) (hFlatChild W) hdB (c.same_bank_between hzB hV hW hdB)).mp
              ((c.G.mem_cut_iff _ _ _).mp hd).2⟩,hzB⟩
        rw [hA,empty_union] at hFcut
        obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hL
        obtain ⟨j,hj,hBankj⟩ := hLabel e he
        have hjf := mem_singleton.mp (hFcut ▸ hKcut hj)
        have hjK := ((c.G.mem_cut_iff _ _ _).mp hj).1
        obtain ⟨v,hv,w,hw,hne,hL,hR⟩ := c.physical_children (hKX hjK)
        have hjB := c.between_of_ends hv hw hne hL hR
        have hsites := (mem_filter.mp (hopen.1 hjK)).2
        obtain ⟨v',hv',hv'E,hvL'⟩ := c.in_eligibleShore.mp ((c.candidates_end_iff _).mp hsites.1).1
        obtain ⟨w',hw',hw'E,hwR'⟩ := c.in_eligibleShore.mp ((c.candidates_end_iff _).mp hsites.2).1
        have hve := (c.G.component_eq_of_mem (c.child_component hv') hvL').symm.trans
          (c.G.component_eq_of_mem (c.child_component hv) hL)
        have hwe := (c.G.component_eq_of_mem (c.child_component hw') hwR').symm.trans
          (c.G.component_eq_of_mem (c.child_component hw) hR)
        refine ⟨v,hv,w,hw,hne,hve ▸ hv'E,hwe ▸ hw'E,?_⟩
        rw [c.G.cut_union,hFcut]
        refine union_subset (singleton_subset_iff.mpr (hjf ▸ hjB)) fun d hd => ?_
        obtain ⟨z,hz,hzB⟩ := hLabel d hd
        have hzf := mem_singleton.mp (hFcut ▸ hKcut hz)
        exact c.same_bank_between (fun D hD => (hzB D hD).symm) hv hw (hzf.symm ▸ hjf ▸ hjB)
    · right
      obtain ⟨g,hg⟩ := nonempty_iff_ne_empty.mpr hA
      have hOld : c.G.cut c.A S = {f} := Subset.antisymm (fun _ h => hFcut ▸ mem_union_left _ h)
        (singleton_subset_iff.mpr (mem_singleton.mp (hFcut ▸ mem_union_left _ hg) ▸ hg))
      have hHcut : c.G.cut H S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hzEq := mem_singleton.mp (hFcut ▸ mem_union_right _ hz)
        have hfA := ((c.G.mem_cut_iff _ _ _).mp (hOld ▸ mem_singleton_self f)).1
        exact c.a.external_crosses_old c.pre (hP.1 (((c.G.mem_cut_iff _ _ _).mp hz).1))
          (c.G.joined_of_mem (hzEq.symm ▸ hfA))
      have hK0 := subset_empty.mp (hKcut.trans_eq hHcut)
      obtain ⟨v,hv,hvE,hvSplit,hCount⟩ := c.path_split_child hJ hR hP hw hWH hS hf hOld hData
      have hDeg (q : V c.Q) (hq : q ∈ c.shore v) : c.Q.degree (c.old ∪ K) q ≤ 2 := by
        have hqE : q ∈ c.eligibleShore := mem_biUnion.mpr ⟨c.shore v,mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,hvE⟩,rfl⟩,hq⟩
        exact c.matching_openChains_degree hR hJ hqE
      obtain ⟨hMinus,hPlus⟩ := c.proper_shifts_from_connectors hv hvE (c.exposed_flat hP.1 hS) hOld hvSplit hK0 hKX hDeg hCount
      refine ⟨v,hv,hvE,hvSplit,hMinus,hPlus,fun d hd => ?_⟩
      obtain ⟨hd,hAwayL,hAwayR⟩ := mem_filter.mp hd
      by_contra hN
      have hdD := ((c.G.mem_cut_iff _ _ _).mp hd).1
      obtain ⟨z,hz,hzB⟩ := hBank d (mem_sdiff.mpr ⟨hdD,hN⟩)
      obtain ⟨V,hV,W,hW,hne,hL,hR⟩ := c.physical_children (hDX hdD)
      have hdB := c.between_of_ends hV hW hne hL hR
      rcases c.physical_split_if_bank_crosses hV hW hne hd hz hK0 hdB (c.same_bank_between hzB hV hW hdB) with h | h
      · exact hAwayL (c.split_child_unique hV hv hOld h hvSplit ▸ hL)
      · exact hAwayR (c.split_child_unique hW hv hOld h hvSplit ▸ hR)

end WeightedECSS.Graph.Climb.Merger
