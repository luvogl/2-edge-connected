module

public import Solution.Frontier.VirtualCuts
import Mathlib.Tactic

/-! Lift a joined quotient and its stored member purchases to a state of
the enclosing cluster. Only a cut splitting exactly one member needs the
quotient connectivity after deletion of that member. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

variable {G : Graph} {C : Shore G} {X B : Edges G} {members : Finset (Shore G)}

structure StoredPurchases (G : Graph) (C : Shore G) (X : Edges G) (members : Finset (Shore G)) where
  bought : Shore G → Edges G
  exits : Shore G → Edges G
  internal : ∀ F ∈ members, bought F ⊆ G.internal univ F
  state : ∀ F ∈ members, 1 < F.card → G.statePurchase F (exits F) (bought F)
  exitCut : ∀ F ∈ members, 1 < F.card → exits F ⊆ G.cut univ F ∧ (exits F).card = 2
  exitAvailable : ∀ F ∈ members, 1 < F.card → exits F ⊆ G.internal univ C ∪ X ∧ (G.cut X F).card ≤ 1

@[expose] def StoredPurchases.combine (p : StoredPurchases G C X members) (B : Edges G) : Edges G :=
  B ∪ members.biUnion (fun F => p.bought F ∪ G.internal (p.exits F) C)

lemma StoredPurchases.bought_subset (p : StoredPurchases G C X members) {F : Shore G} (hF : F ∈ members) :
    p.bought F ⊆ p.combine B := fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨F,hF,mem_union_left _ h⟩)

lemma StoredPurchases.exit_subset (p : StoredPurchases G C X members) {F : Shore G} (hF : F ∈ members) :
    G.internal (p.exits F) C ⊆ p.combine B := fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨F,hF,mem_union_right _ h⟩)

lemma interCluster_internal (C : Shore G) (members : Finset (Shore G)) :
    G.interCluster C members ⊆ G.internal univ C := filter_subset _ _

private lemma cut_subset_of_one {A H : Edges G} (hA : A ⊆ H) {S : Shore G} (hC : (G.cut A S).Nonempty)
    (hH : (G.cut H S).card < 2) : G.cut H S = G.cut A S := by
  have hLe := G.cut_mono hA S
  have hLow := card_pos.mpr hC
  exact (eq_of_subset_of_card_le hLe (by omega)).symm

private lemma cut_away_eq {A : Edges G} {F S : Shore G} (h : G.cut A S = ∅) :
    G.cut (G.internal A (C \ F)) (S \ F) = ∅ := by
  apply (G.cut_eq_empty_iff _ _).mpr
  intro e he
  obtain ⟨ha,h₁,h₂⟩ := mem_filter.mp he
  have hEq := (G.cut_eq_empty_iff _ _).mp h e ha
  simpa only [mem_sdiff,(mem_sdiff.mp h₁).2,(mem_sdiff.mp h₂).2,not_false_eq_true,and_true] using hEq

private lemma virtual_away_eq (hX : X ⊆ G.cut univ C) {F S : Shore G} (hF : F ⊆ C) (hS : S ⊆ C)
    (hNone : G.cut X F = ∅) : G.virtualCross X (S \ F) = G.virtualCross X S := by
  have hOutside (e : E G) (he : e ∈ X) : insideEnd G C e ∉ F := by
    intro h
    have heCut := (exit_cross_iff hF (hX he)).mpr h
    exact notMem_empty e (hNone ▸ (G.mem_cut_iff _ _ _).mpr ⟨he,((G.mem_cut_iff _ _ _).mp heCut).2⟩)
  unfold virtualCross
  rw [exit_cut_filter hX (sdiff_subset.trans hS),exit_cut_filter hX hS]
  have he : X.filter (fun e => insideEnd G C e ∈ S \ F) = X.filter (fun e => insideEnd G C e ∈ S) := by
    ext e
    simp only [mem_filter,mem_sdiff]
    exact and_congr_right (fun h => and_iff_left (hOutside e h))
  rw [he]

lemma split_const_exterior (h : Partition C members) (hc : G.joinsFrontier C X members B)
    (hX : X ⊆ G.cut univ C) {F S : Shore G} (hS : S ⊆ C) (hOnly : splitMembers members S = {F})
    (hB : G.cut B S = ∅) (hVirt : G.virtualCross X S = 0) :
    ∀ v ∈ C \ F, ∀ w ∈ C \ F, v ∈ S ↔ w ∈ S := by
  let U := (members.erase F).filter fun D => D ⊆ S
  have hU := h.one_split hS hOnly
  change U.biUnion id = S \ F at hU
  have hFp : F ∈ splitMembers members S := hOnly.symm ▸ mem_singleton_self F
  have hF := (mem_filter.mp hFp).1
  have safe (v w : V G) (hv : v ∈ C \ F) (hw : w ∈ C \ F) (hIn : v ∈ S) : w ∈ S := by
    by_contra hW
    have hvU : v ∈ U.biUnion id := hU.symm ▸ mem_sdiff.mpr ⟨hIn,(mem_sdiff.mp hv).2⟩
    obtain ⟨D,hD,_⟩ := mem_biUnion.mp hvU
    have hn : U.Nonempty := ⟨D,hD⟩
    obtain ⟨W,hWMem,hwW⟩ := h.owner (mem_sdiff.mp hw).1
    have hWNe : W ≠ F := fun he => (mem_sdiff.mp hw).2 (he ▸ hwW)
    have hP : U ⊂ members.erase F := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
      intro hEq
      have hWU : W ∈ U := hEq.symm ▸ mem_erase.mpr ⟨hWNe,hWMem⟩
      have hWS : W ⊆ S := (mem_filter.mp hWU).2
      exact hW (hWS hwW)
    rcases hc.2.2 F hF (split_card_member hFp) U hP hn with hCut | ⟨hXF,hUVert⟩
    · have he := cut_away_eq (C := C) hB (F := F)
      rw [hU,he] at hCut
      exact not_nonempty_empty hCut
    · have he := virtual_away_eq hX (h.inside hF) hS hXF
      rw [hU,he,hVirt] at hUVert
      omega
  exact fun v hv w hw => ⟨safe v w hv hw,safe w v hw hv⟩

lemma inside_membership_equal {F : Shore G} {C : Shore G} {e : E G} (hF : F ⊆ C)
    (hC : e ∈ G.cut univ C) (hE : e ∈ G.cut univ F) : insideEnd G F e = insideEnd G C e := by
  have hIn := (exit_ends hE).1
  have hFC := hF hIn
  have hOut := (exit_ends hC).2
  by_cases he : (G.ends e).1 ∈ F <;> by_cases he' : (G.ends e).1 ∈ C <;>
    simp [insideEnd,outsideEnd,he,he'] at hFC hOut ⊢ <;> contradiction

private lemma virtual_same_side (hX : X ⊆ G.cut univ C) (hTwo : X.card = 2)
    {S : Shore G} (hS : S ⊆ C) (hVirt : G.virtualCross X S = 0) {e f : E G} (he : e ∈ X) (hf : f ∈ X) :
    insideEnd G C e ∈ S ↔ insideEnd G C f ∈ S := by
  by_cases h : e = f
  · simp [h]
  · have hh : X = {e,f} := by
      have hs : ({e,f} : Edges G) ⊆ X := insert_subset_iff.mpr ⟨he,singleton_subset_iff.mpr hf⟩
      exact (eq_of_subset_of_card_le hs (by rw [card_pair h,hTwo])).symm
    have hVirt' := virtualCross_pair h (hX he) (hX hf) hS
    rw [hh,hVirt'] at hVirt
    by_contra hSep
    simp [hSep] at hVirt

theorem assemble_state (h : Partition C members) (hc : G.joinsFrontier C X members B)
    (p : StoredPurchases G C X members) (hX : X ⊆ G.cut univ C) (hXTwo : X = ∅ ∨ X.card = 2) :
    G.statePurchase C X (p.combine B) := by
  let H := p.combine B
  have hH : H ⊆ G.internal univ C := by
    intro e he
    rcases mem_union.mp he with he | he
    · exact interCluster_internal C members (hc.1 he)
    · obtain ⟨F,hF,hE⟩ := mem_biUnion.mp he
      rcases mem_union.mp hE with hE | hE
      · exact cut_internal_mono Subset.rfl (h.inside hF) (p.internal F hF hE)
      · exact cut_internal_mono (subset_univ _) Subset.rfl hE
  refine ⟨hH,fun S hS hNon => ?_⟩
  change 1 ≤ (G.cut H S).card ∧ 2 ≤ (G.cut H S).card + G.virtualCross X S
  let U := splitMembers members S
  by_cases hU : U.Nonempty
  · obtain ⟨F,hF⟩ := hU
    have hF' := (mem_filter.mp hF).1
    have hCard := split_card_member hF
    obtain ⟨hSF,hSN⟩ := split_shore hF
    have pack := (p.state F hF' hCard).2 (S ∩ F) hSF hSN
    rw [cut_internal_inter _ (p.internal F hF')] at pack
    have hMono := G.cut_mono (p.bought_subset (B := B) hF') S
    have hC : (G.cut (p.bought F) S).card ≤ (G.cut H S).card := card_le_card hMono
    refine ⟨pack.1.trans hC,?_⟩
    by_contra! hTooFew
    have hOne : (G.cut H S).card < 2 := by omega
    have hV : G.virtualCross X S = 0 := by omega
    have hOnlyBought := cut_subset_of_one (p.bought_subset (B := B) hF') (card_pos.mp pack.1) hOne
    have hN (e : E G) (he : e ∈ H) (heOut : e ∉ p.bought F) : (G.ends e).1 ∈ S ↔ (G.ends e).2 ∈ S := by
      by_contra hS
      have heCut := hOnlyBought ▸ (G.mem_cut_iff _ _ _).mpr ⟨he,hS⟩
      exact heOut ((G.mem_cut_iff _ _ _).mp heCut).1
    have hOnly : U = {F} := by
      ext D
      simp only [mem_singleton]
      refine ⟨?_,fun he => he.symm ▸ hF⟩
      intro hD
      by_contra hd
      have hD' := (mem_filter.mp hD).1
      obtain ⟨hDS,hDN⟩ := split_shore hD
      have hd' := ((p.state D hD' (split_card_member hD)).2 _ hDS hDN).1
      rw [cut_internal_inter _ (p.internal D hD')] at hd'
      obtain ⟨e,he⟩ := card_pos.mp hd'
      obtain ⟨heD,heS⟩ := (G.mem_cut_iff _ _ _).mp he
      have hDis := member_purchases_disjoint (h.disjoint D hD' F hF' hd) (p.internal D hD') (p.internal F hF')
      exact heS (hN e (p.bought_subset hD' heD) (fun he => disjoint_left.mp hDis heD he))
    have hB : G.cut B S = ∅ := by
      apply (G.cut_eq_empty_iff _ _).mpr
      intro e he
      apply hN e (mem_union_left _ he)
      intro hb
      have heC := mem_filter.mp (hc.1 he)
      obtain ⟨D,hD,hDE⟩ := heC.2
      have hEnds := (mem_filter.mp (p.internal F hF' hb)).2
      have hSep := (G.mem_cut_iff _ _ _).mp hDE |>.2
      by_cases hDup : D = F
      · exact hSep (hDup.symm ▸ iff_of_true hEnds.1 hEnds.2)
      · have hDis := h.disjoint F hF' D hD (Ne.symm hDup)
        exact hSep (iff_of_false (fun h => disjoint_left.mp hDis hEnds.1 h) (fun h => disjoint_left.mp hDis hEnds.2 h))
    have hConst := split_const_exterior h hc hX hS.le hOnly hB hV
    have hExitF := p.exitCut F hF' hCard
    have hAvailable := p.exitAvailable F hF' hCard
    have hExit (e : E G) (he : e ∈ p.exits F) : ∃ v ∈ C \ F, (insideEnd G F e ∈ S ↔ v ∈ S) := by
      rcases mem_union.mp (hAvailable.1 he) with hE | hE
      · have hOO : outsideEnd G F e ∈ C := by
          have heEnds := (mem_filter.mp hE).2
          unfold outsideEnd
          split <;> tauto
        have heF := exit_ends (hExitF.1 he)
        refine ⟨outsideEnd G F e,mem_sdiff.mpr ⟨hOO,heF.2⟩,?_⟩
        have hIn : e ∈ G.internal (p.exits F) C := mem_filter.mpr ⟨he,(mem_filter.mp hE).2⟩
        have hMem := hN e (p.exit_subset hF' hIn) (fun hb =>
          ((G.mem_cut_iff _ _ _).mp (hExitF.1 he)).2 (iff_of_true (mem_filter.mp (p.internal F hF' hb)).2.1
            (mem_filter.mp (p.internal F hF' hb)).2.2))
        unfold insideEnd outsideEnd
        split <;> tauto
      · have hSize : X.card = 2 := hXTwo.resolve_left (fun h => notMem_empty e (h ▸ hE))
        have hSub : G.cut X F ⊆ X := filter_subset _ _
        have hn : (X \ G.cut X F).Nonempty := by
          apply card_pos.mp
          rw [card_sdiff_of_subset hSub,hSize]
          omega
        obtain ⟨f,hf⟩ := hn
        obtain ⟨hfX,hfOut⟩ := mem_sdiff.mp hf
        have hfEnd : insideEnd G C f ∉ F := by
          intro hMem
          have hh := (exit_cross_iff (h.inside hF') (hX hfX)).mpr hMem
          exact hfOut ((G.mem_cut_iff _ _ _).mpr ⟨hfX,(G.mem_cut_iff _ _ _).mp hh |>.2⟩)
        refine ⟨insideEnd G C f,mem_sdiff.mpr ⟨(exit_ends (hX hfX)).1,hfEnd⟩,?_⟩
        rw [inside_membership_equal (h.inside hF') (hX hE) (hExitF.1 he)]
        exact virtual_same_side hX hSize hS.le hV hE hfX
    obtain ⟨e,f,hef,hEF⟩ := card_eq_two.mp hExitF.2
    have he : e ∈ p.exits F := hEF.symm ▸ mem_insert_self _ _
    have hf : f ∈ p.exits F := hEF.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨u,hu,heu⟩ := hExit e he
    obtain ⟨v,hv,hfv⟩ := hExit f hf
    have hSame := heu.trans ((hConst u hu v hv).trans hfv.symm)
    have heIn := (exit_ends (hExitF.1 he)).1
    have hfIn := (exit_ends (hExitF.1 hf)).1
    have hVirF : G.virtualCross (p.exits F) (S ∩ F) = 0 := by
      rw [hEF,virtualCross_pair hef (hExitF.1 he) (hExitF.1 hf) inter_subset_right]
      simp only [mem_inter,heIn,hfIn,and_true,hSame,not_true_eq_false,ite_false]
    omega
  · let Q := members.filter fun F => F ⊆ S
    have hNone : U = ∅ := not_nonempty_iff_eq_empty.mp hU
    have hSame : Q.biUnion id = S := h.no_splits hS.le hNone
    have hQ : Q.Nonempty := by
      obtain ⟨v,hv⟩ := hNon
      obtain ⟨F,hF,_⟩ := mem_biUnion.mp (hSame.symm ▸ hv)
      exact ⟨F,hF⟩
    have hProper : Q ⊂ members := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun he => hS.ne (by rwa [← hSame,he,h.covers])⟩
    have hh := hc.2.1 Q hProper hQ
    rw [hSame] at hh
    have hLe := card_le_card (G.cut_mono (show B ⊆ H from subset_union_left) S)
    have hV := virtualCross_le_one G X S
    exact ⟨by omega,by omega⟩

end WeightedECSS.Frontier
