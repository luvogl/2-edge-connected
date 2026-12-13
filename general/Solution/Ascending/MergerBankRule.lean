module

public import Solution.Ascending.MergerSplitCuts
import Solution.Ascending.LocalCrossings
import Solution.Graph.Connectivity
import Solution.Graph.PathEnds
import Solution.Parameters
import Mathlib.Tactic

/-! The complementary-bank output satisfies the physical large-merger cut tests. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

variable (c : Merger)

theorem eligible_from_quotient {v : Shore c.G} (hv : v ∈ c.kids) (he : c.shore v ∈ c.eligible) :
    c.a.eligibleChild c.i v := by
  obtain ⟨w,hw,h⟩ := mem_image.mp he
  obtain ⟨hw,hE⟩ := mem_filter.mp hw
  have heq := c.a.workingShore_injOn c.i c.A c.n_pos (c.child_component hw) (c.child_component hv) h
  exact heq ▸ hE

theorem bank_side_equiv {S v w : Shore c.G} (hv : v ∈ c.kids) (hw : w ∈ c.kids) (hne : v ≠ w)
    (hV : c.G.cut (c.G.internal c.A v) S = ∅) (hW : c.G.cut (c.G.internal c.A w) S = ∅)
    {e j : E c.G} (he : e ∈ c.G.betweenParts v w) (hj : j ∈ c.G.betweenParts v w) :
    (¬ ((c.G.ends e).1 ∈ S ↔ (c.G.ends e).2 ∈ S)) ↔ (¬ ((c.G.ends j).1 ∈ S ↔ (c.G.ends j).2 ∈ S)) := by
  have same {D : Shore c.G} (hD : D ∈ c.kids) (hcut : c.G.cut (c.G.internal c.A D) S = ∅)
      {u z : V c.G} (hu : u ∈ D) (hz : z ∈ D) : u ∈ S ↔ z ∈ S := by
    have hc := c.child_component hD
    have hj := c.G.joined_componentEdges_of_mem hc hu hz
    rw [c.G.componentEdges_eq_internal hc] at hj
    exact (c.G.joined_iff _ _ _).mp hj S hcut
  rcases c.ends_of_between hv hw hne he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    rcases c.ends_of_between hv hw hne hj with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
  · exact not_congr (iff_congr (same hv hV h₁ h₃) (same hw hW h₂ h₄))
  · exact not_congr ((iff_congr (same hv hV h₁ h₄) (same hw hW h₂ h₃)).trans Iff.comm)
  · exact not_congr ((iff_congr (same hw hW h₁ h₄) (same hv hV h₂ h₃)).trans Iff.comm)
  · exact not_congr (iff_congr (same hw hW h₁ h₃) (same hv hV h₂ h₄))

theorem physical_split_if_bank_crosses {S v w : Shore c.G} (hv : v ∈ c.kids) (hw : w ∈ c.kids) (hne : v ≠ w)
    {D K : Edges c.G} {e j : E c.G} (he : e ∈ c.G.cut D S) (hj : j ∈ K) (hK : c.G.cut K S = ∅)
    (heB : e ∈ c.G.betweenParts v w) (hjB : j ∈ c.G.betweenParts v w) :
    (c.G.cut (c.G.internal c.A v) S).Nonempty ∨ (c.G.cut (c.G.internal c.A w) S).Nonempty := by
  by_contra! h
  have hside := (c.bank_side_equiv hv hw hne h.1 h.2 heB hjB).mp
    ((c.G.mem_cut_iff _ _ _).mp he).2
  exact hside ((c.G.cut_eq_empty_iff _ _).mp hK j hj)

theorem bank_rule {H K : Edges c.G} (hH : H ⊆ c.X)
    (hConnect : ∀ u ∈ c.scope, ∀ v ∈ c.scope, c.Q.joined (c.old ∪ H) u v)
    (hK : c.Q.bankChains c.old c.X H K c.eligible)
    (hBank : ∀ e ∈ c.Q.localDeferrals c.old c.X H, ∃ j ∈ K,
      H.filter (c.Q.sameLocalBank c.old e) = {j} ∧
      ∀ D ∈ c.Q.bankChildren c.old c.scope, e ∈ c.Q.cut c.X D → D ∈ c.eligible) :
    c.a.largeRule c.i c.A c.C c.save H K := by
  let D := c.deferred H
  have hDX : D ⊆ c.X := (filter_subset _ _).trans sdiff_subset
  have hKX : K ⊆ c.X := hK.2.1.trans (filter_subset _ _)
  have wit (e : E c.G) (he : e ∈ D) : ∃ j ∈ K,
      H.filter (c.Q.sameLocalBank c.old e) = {j} ∧ c.Q.sameLocalBank c.old e j ∧
      ∀ v ∈ c.kids, e ∈ c.G.cut univ v → c.a.eligibleChild c.i v := by
    obtain ⟨j,hj,hSingle,hElig⟩ := hBank e (c.deferred_local hH he)
    have hj' := (mem_filter.mp (hSingle ▸ mem_singleton_self j)).2
    refine ⟨j,hj,hSingle,hj',fun v hv hcut => c.eligible_from_quotient hv (hElig (c.shore v) ?_ ?_)⟩
    · exact mem_filter.mpr ⟨c.childQ_component hv,image_subset_image (mem_filter.mp hv).2⟩
    · rw [c.a.workingGraph_cut c.n_pos _ (c.child_flat hv)]
      exact (c.G.mem_cut_iff _ _ _).mpr ⟨hDX he,((c.G.mem_cut_iff _ _ _).mp hcut).2⟩
  have hLong : c.a.longLabels c.i c.C K D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have hD := (mem_filter.mp he).1
    obtain ⟨j,hj,_,hjB,_⟩ := wit e hD
    exact (c.bank_long_iff hDX hD).mp he ⟨j,hj,hjB⟩
  refine ⟨hH,?_,c.local_openChains hK.2.1 hK.2.2.1 hK.2.2.2.1,?_,?_,fun _ => hLong,?_⟩
  · intro u hu v hv
    exact (c.a.workingGraph_joined c.i c.A c.n_pos H u v).mp (hConnect (c.vertex u) ((c.in_scope u).mpr hu)
      (c.vertex v) ((c.in_scope v).mpr hv))
  · exact disjoint_left.mpr fun e he hk => (mem_sdiff.mp (mem_filter.mp he).1).2 (mem_union_right _ (hK.1 hk))
  · intro e he
    obtain ⟨j,hj,_,hB,_⟩ := wit e he
    exact c.joined_bank (hDX he) hj hB
  · intro S hS hData
    refine ⟨?_,?_⟩
    · rw [hLong]
      simp only [cut,filter_empty,mass,sum_empty]
      split
      · exact Rat.cast_nonneg.mpr tinyT_pos.le
      · exact le_rfl
    have hFlat := c.exposed_flat hH hS
    obtain ⟨f,_,hF⟩ := hS
    obtain ⟨e,he⟩ := hData
    have heD := ((c.G.mem_cut_iff _ _ _).mp he).1
    obtain ⟨j,hj,hSingle,hBankj,hElig⟩ := wit e heD
    obtain ⟨v,hv,w,hw,hne,hL,hR⟩ := c.physical_children (hDX heD)
    have heB := c.between_of_ends hv hw hne hL hR
    have hjB := c.same_bank_between hBankj hv hw heB
    have hvE := hElig v hv (mem_inter.mp heB).1
    have hwE := hElig w hw (mem_inter.mp heB).2
    have hFcut : c.G.cut c.A S ∪ c.G.cut H S = {f} := by simpa only [after,c.G.cut_union] using hF
    by_cases hA : c.G.cut c.A S = ∅
    · left
      have hFlatChild (V : Shore c.G) : c.G.cut (c.G.internal c.A V) S = ∅ :=
        subset_empty.mp ((c.G.cut_mono (filter_subset _ _) S).trans_eq hA)
      have hLabel (d : E c.G) (hd : d ∈ c.G.cut D S) : ∃ z ∈ c.G.cut H S, c.Q.sameLocalBank c.old d z := by
        have hdD := ((c.G.mem_cut_iff _ _ _).mp hd).1
        obtain ⟨z,hz,_,hzB,_⟩ := wit d hdD
        obtain ⟨V,hV,W,hW,hne,hVL,hVR⟩ := c.physical_children (hDX hdD)
        have hdB := c.between_of_ends hV hW hne hVL hVR
        have hzB' := c.same_bank_between hzB hV hW hdB
        exact ⟨z,(c.G.mem_cut_iff _ _ _).mpr ⟨hK.1 hz,
          (c.bank_side_equiv hV hW hne (hFlatChild V) (hFlatChild W) hdB hzB').mp ((c.G.mem_cut_iff _ _ _).mp hd).2⟩,hzB⟩
      rw [hA,empty_union] at hFcut
      have hEq : j = f := mem_singleton.mp (hFcut ▸ (c.G.mem_cut_iff _ _ _).mpr ⟨hK.1 hj,
        (c.bank_side_equiv hv hw hne (hFlatChild v) (hFlatChild w) heB hjB).mp ((c.G.mem_cut_iff _ _ _).mp he).2⟩)
      have hfB : f ∈ c.G.betweenParts v w := hEq ▸ hjB
      refine ⟨hA,Or.inr ⟨v,hv,w,hw,hne,hvE,hwE,?_⟩⟩
      rw [hLong,sdiff_empty,c.G.cut_union,hFcut]
      refine union_subset (singleton_subset_iff.mpr hfB) fun d hd => ?_
      obtain ⟨z,hz,hzB⟩ := hLabel d hd
      have hzEq := mem_singleton.mp (hFcut ▸ hz)
      exact c.same_bank_between (fun D hD => (hzB D hD).symm) hv hw (hzEq.symm ▸ hfB)
    · right
      obtain ⟨f',hf'⟩ := nonempty_iff_ne_empty.mpr hA
      have hfEq := mem_singleton.mp (hFcut ▸ mem_union_left _ hf')
      have hOld : c.G.cut c.A S = {f} := Subset.antisymm (fun _ h => hFcut ▸ mem_union_left _ h)
        (singleton_subset_iff.mpr (hfEq ▸ hf'))
      have hHcut : c.G.cut H S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hzEq := mem_singleton.mp (hFcut ▸ mem_union_right _ hz)
        have hfA := ((c.G.mem_cut_iff _ _ _).mp (hOld ▸ mem_singleton_self f)).1
        exact c.a.external_crosses_old c.pre (hH (((c.G.mem_cut_iff _ _ _).mp hz).1))
          (c.G.joined_of_mem (hzEq.symm ▸ hfA))
      have hKcut : c.G.cut K S = ∅ := subset_empty.mp ((c.G.cut_mono hK.1 S).trans_eq hHcut)
      have hChoice := c.physical_split_if_bank_crosses hv hw hne he hj hKcut heB hjB
      have finish (V : Shore c.G) (hV : V ∈ c.kids) (hVE : c.a.eligibleChild c.i V)
          (hSplit : (c.G.cut (c.G.internal c.A V) S).Nonempty) (hjV : j ∈ c.G.cut univ V) :
          ∃ V ∈ c.kids, c.a.eligibleChild c.i V ∧ (c.G.cut (c.G.internal c.A V) S).Nonempty ∧
            c.G.proper (S \ V) ∧ c.G.proper (S ∪ V) ∧ c.G.away (c.G.cut D S) V ⊆ c.a.longLabels c.i c.C K D := by
        have hVQ : c.shore V ∈ c.eligible := mem_image.mpr ⟨V,mem_filter.mpr ⟨hV,hVE⟩,rfl⟩
        have hj' : j ∈ c.G.cut K V := (c.G.mem_cut_iff _ _ _).mpr ⟨hj,((c.G.mem_cut_iff _ _ _).mp hjV).2⟩
        have hCount : 2 ≤ (c.G.cut K V).card := by
          by_contra! h
          have hOne := eq_of_superset_of_card_ge (singleton_subset_iff.mpr hj') (by rw [card_singleton]; omega)
          have hQ : c.Q.cut K (c.shore V) = {j} := (c.a.workingGraph_cut c.n_pos K (c.child_flat hV)).trans hOne
          obtain ⟨g,hg,hOpp⟩ := hK.2.2.2.2.2 (c.shore V) hVQ j hj hQ
          have hTrans : c.Q.sameLocalBank c.old e g := fun D hD => (hBankj D hD).trans (hOpp.2.1 D hD)
          exact hOpp.1 (mem_singleton.mp (hSingle ▸ mem_filter.mpr ⟨hg,hTrans⟩)).symm
        obtain ⟨hMinus,hPlus⟩ := c.proper_shifts_from_connectors hV hVE hFlat hOld hSplit hKcut hKX
          (fun q hq => hK.2.2.2.1 q (mem_biUnion.mpr ⟨c.shore V,hVQ,hq⟩)) hCount
        refine ⟨V,hV,hVE,hSplit,hMinus,hPlus,?_⟩
        rw [hLong]
        intro d hd
        obtain ⟨hd,haway₀,haway₁⟩ := mem_filter.mp hd
        have hdD := ((c.G.mem_cut_iff _ _ _).mp hd).1
        obtain ⟨z,hz,_,hzB,_⟩ := wit d hdD
        obtain ⟨U,hU,W,hW,hne,hUend,hWend⟩ := c.physical_children (hDX hdD)
        have hdB := c.between_of_ends hU hW hne hUend hWend
        rcases c.physical_split_if_bank_crosses hU hW hne hd hz hKcut hdB (c.same_bank_between hzB hU hW hdB) with h | h
        · exact (haway₀ (c.split_child_unique hU hV hOld h hSplit ▸ hUend)).elim
        · exact (haway₁ (c.split_child_unique hW hV hOld h hSplit ▸ hWend)).elim
      exact hChoice.elim (fun h => finish v hv hvE h (mem_inter.mp hjB).1)
        (fun h => finish w hw hwE h (mem_inter.mp hjB).2)

end WeightedECSS.Graph.Climb.Merger
