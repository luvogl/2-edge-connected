module

public import Solution.Optimization.ExactLP.TerminalCover.Rows
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.TerminalCover.Rows

/-! # Isolate splitting, projection, and cover mixture compression -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

/-! ### Projecting an augmentation after splitting isolates -/

private theorem installed_cut_card (G : Instance) (A : Purchase G) (U : Shore G) :
    (G.edgeCut (G.installed A) U).card = (G.cutFree U).card + (A ∩ G.cutLinks U).card := by
  rw [edgeCut_installed,card_disjSum,inter_comm]

private theorem installed_cut_mono (G : Instance) {A B : Purchase G} (h : A ⊆ B)
    (U : Shore G) : G.edgeCut (G.installed A) U ⊆ G.edgeCut (G.installed B) U := by
  rw [edgeCut_installed,edgeCut_installed]
  intro e he
  rcases e with i | i
  · exact inl_mem_disjSum.mpr (inl_mem_disjSum.mp he)
  · obtain ⟨hc,ha⟩ := mem_inter.mp (inr_mem_disjSum.mp he)
    exact inr_mem_disjSum.mpr (mem_inter.mpr ⟨hc,h ha⟩)

private theorem installed_cut_insert (G : Instance) (A : Purchase G) (U : Shore G)
    (e : Fin G.m) (he : e ∈ G.cutLinks U) :
    G.edgeCut (G.installed (insert e A)) U = insert (Sum.inr e) (G.edgeCut (G.installed A) U) := by
  rw [edgeCut_installed,edgeCut_installed]
  ext j
  rcases j with i | i
  · simp
  · by_cases hi : i = e
    · subst i
      simp [he]
    · simp [hi]

private theorem connected_cut_unique_up_to_complement (G : Instance) (E : Finset (Edge G))
    (hE : G.Connected E) (U V : Shore G) (hUV : G.edgeCut E U = G.edgeCut E V) :
    V = U ∨ V = univ \ U := by
  classical
  let W := (U \ V) ∪ (V \ U)
  have hEmpty : G.edgeCut E W = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have hmem := (mem_filter.mp he).1
    have hW := (mem_filter.mp he).2
    have hcut : G.crosses U (G.ends e) ↔ G.crosses V (G.ends e) := by
      simpa [Instance.edgeCut,hmem] using
        (show e ∈ G.edgeCut E U ↔ e ∈ G.edgeCut E V from hUV ▸ Iff.rfl)
    rw [crosses_iff_mem_disagrees,crosses_iff_mem_disagrees] at hcut
    rw [crosses_iff_mem_disagrees] at hW
    have hWmem (v : Fin G.n) : v ∈ W ↔ (v ∈ U ∧ v ∉ V) ∨ (v ∈ V ∧ v ∉ U) := by
      simp [W]
    simp only [hWmem] at hW
    tauto
  have h : W = ∅ ∨ W = univ := by
    by_cases hn : W.Nonempty
    · right
      by_contra hne
      have hh := hE W ⟨hn,hne⟩
      rw [hEmpty] at hh
      exact not_nonempty_empty hh
    · exact Or.inl (not_nonempty_iff_eq_empty.mp hn)
  rcases h with h | h
  · left
    ext v
    have hv : v ∉ W := by simp [h]
    simp only [W,mem_union,mem_sdiff] at hv
    tauto
  · right
    ext v
    have hv : v ∈ W := by simp [h]
    simp only [W,mem_union,mem_sdiff,mem_univ,true_and] at hv ⊢
    tauto

private theorem reserve_finances_bridge_repairs (G : Instance) (hG : G.Augments univ)
    (P R : Purchase G) (hP : G.Connected (G.installed P))
    (hR : ∀ U, G.Proper U → (G.edgeCut (G.installed P) U).card = 1 →
      ∃ e ∈ R, G.edgeCut (G.installed P) U = {Sum.inr e}) :
    ∃ A : Purchase G, G.BridgeRepair P A ∧ G.Augments A ∧ A.card ≤ P.card + R.card := by
  classical
  induction R using Finset.strongInductionOn generalizing P
  rename_i R ih
  by_cases hA : G.Augments P
  · refine ⟨P,⟨[],by simp,by simp,by simp,?_⟩,hA,by omega⟩
    intro before after e he
    cases before <;> simp at he
  · have hdef : ∃ U, G.Proper U ∧ (G.edgeCut (G.installed P) U).card = 1 := by
      by_contra! hn
      apply hA
      intro U hU
      have hpos := card_pos.mpr (hP U hU)
      rw [installed_cut_card] at hpos
      have hnU := hn U hU
      rw [installed_cut_card] at hnU
      rw [inter_comm]
      omega
    obtain ⟨U,hU,hUcard⟩ := hdef
    obtain ⟨e,heR,hUedge⟩ := hR U hU hUcard
    have hf : ∃ f ∈ G.cutLinks U, f ∉ P := by
      by_contra! hn
      have hEq : P ∩ G.cutLinks U = G.cutLinks U := inter_eq_right.mpr hn
      have hh := hG U hU
      rw [installed_cut_card,hEq] at hUcard
      rw [inter_univ] at hh
      omega
    obtain ⟨f,hfU,hfP⟩ := hf
    let Q := insert f P
    have hPQ : P ⊆ Q := subset_insert _ _
    have hQ : G.Connected (G.installed Q) := fun V hV =>
      (hP V hV).mono (installed_cut_mono G hPQ V)
    have hRQ (V : Shore G) (hV : G.Proper V) (hVcard : (G.edgeCut (G.installed Q) V).card = 1) :
        ∃ i ∈ R.erase e, G.edgeCut (G.installed Q) V = {Sum.inr i} := by
      have hcutSub := installed_cut_mono G hPQ V
      have hPcard : (G.edgeCut (G.installed P) V).card = 1 := by
        have hpos := card_pos.mpr (hP V hV)
        have hle := card_le_card hcutSub
        omega
      have heq := eq_of_subset_of_card_le hcutSub (by rw [hPcard,hVcard])
      obtain ⟨i,hi,hiedge⟩ := hR V hV hPcard
      have hne : i ≠ e := by
        intro h
        subst i
        have hcut := connected_cut_unique_up_to_complement G _ hP U V (hUedge.trans hiedge.symm)
        have hfV : f ∈ G.cutLinks V := by
          rcases hcut with rfl | h
          · exact hfU
          · simpa only [h,cutLinks_compl] using hfU
        have hmem : Sum.inr f ∈ G.edgeCut (G.installed Q) V := by
          rw [installed_cut_insert G P V f hfV]
          exact mem_insert_self _ _
        rw [← heq,edgeCut_installed] at hmem
        exact hfP (mem_inter.mp (by simpa using hmem)).2
      exact ⟨i,mem_erase.mpr ⟨hne,hi⟩,heq.symm.trans hiedge⟩
    obtain ⟨A,⟨extra,hnd,hdis,hwrite,hsteps⟩,hAug,hcost⟩ :=
      ih (R.erase e) (erase_ssubset heR) Q hQ hRQ
    have hfEx : f ∉ extra := fun h => disjoint_left.mp hdis (mem_insert_self f P)
      (List.mem_toFinset.mpr h)
    refine ⟨A,⟨f :: extra,List.nodup_cons.mpr ⟨hfEx,hnd⟩,?_,?_,?_⟩,hAug,?_⟩
    · apply disjoint_left.mpr
      intro i hi h
      rw [List.toFinset_cons] at h
      rcases mem_insert.mp h with rfl | he'
      · exact hfP hi
      · exact disjoint_left.mp hdis (hPQ hi) he'
    · rw [List.toFinset_cons,union_insert,← insert_union]
      exact hwrite
    · intro before after i hs
      cases before with
      | nil =>
        have hi := (List.cons.inj hs).1
        subst i
        exact ⟨U,hU,hfU,by simpa [installed_cut_card] using hUcard⟩
      | cons b rest =>
        have ⟨hb,hrest⟩ := List.cons.inj hs
        subst b
        obtain ⟨V,hV,hiV,hc⟩ := hsteps rest after i hrest
        refine ⟨V,hV,hiV,?_⟩
        rw [List.toFinset_cons,union_insert,← insert_union]
        exact hc
    · rw [card_insert_of_notMem hfP,card_erase_of_mem heR] at hcost
      have hpos : 0 < R.card := card_pos.mpr ⟨e,heR⟩
      omega

private def splitPreimage (G H : Instance) (π : Fin H.n → Fin G.n) (U : Shore G) : Shore H :=
  univ.filter (fun v => π v ∈ U)

private theorem splitPreimage_proper (G H : Instance) (π : Fin H.n → Fin G.n)
    (hπ : Function.Surjective π) (U : Shore G) (hU : G.Proper U) :
    H.Proper (splitPreimage G H π U) := by
  classical
  constructor
  · obtain ⟨v,hv⟩ := hU.1
    obtain ⟨a,rfl⟩ := hπ v
    exact ⟨a,by simp [splitPreimage,hv]⟩
  · intro h
    apply hU.2
    ext v
    obtain ⟨a,rfl⟩ := hπ v
    have ha : a ∈ splitPreimage G H π U := h.symm ▸ mem_univ _
    simpa [splitPreimage] using ha

private def projectionReserve (G H : Instance) (ρ : Fin H.m → Fin G.m) (B : Purchase H) : Purchase G :=
  (B.image ρ).filter fun e => 2 ≤ (B.filter (fun i => ρ i = e)).card

/-- The projection is connected, and every singleton cut uses the image
of a duplicated label. Each duplicate reserves one link purchase. -/
private theorem projected_purchase_reserve_spec (G H : Instance)
    (π : Fin H.n → Fin G.n) (ρ : Fin H.m → Fin G.m)
    (hπ : Function.Surjective π)
    (hfree : ∀ U, (H.cutFree (univ.filter fun v => π v ∈ U)).card = (G.cutFree U).card)
    (hends : ∀ i, (π (H.link i).1, π (H.link i).2) = G.link (ρ i))
    (B : Purchase H) (hB : H.Augments B) :
    let P := B.image ρ
    let R := projectionReserve G H ρ B
    G.Connected (G.installed P) ∧
      (∀ U, G.Proper U → (G.edgeCut (G.installed P) U).card = 1 →
        ∃ e ∈ R, G.edgeCut (G.installed P) U = {Sum.inr e}) ∧
      P.card + R.card ≤ B.card := by
  classical
  change ∀ U, (H.cutFree (splitPreimage G H π U)).card = (G.cutFree U).card at hfree
  intro P R
  have hcross (U : Shore G) (i : Fin H.m) :
      i ∈ H.cutLinks (splitPreimage G H π U) ↔ ρ i ∈ G.cutLinks U := by
    rw [cutLinks_mem_crosses,cutLinks_mem_crosses,← hends i]
    simp [Instance.crosses,crossesShore,splitPreimage]
  have hpay (U : Shore G) :
      (H.cutLinks (splitPreimage G H π U) ∩ B).image ρ = G.cutLinks U ∩ P := by
    ext e
    simp only [P,mem_image,mem_inter,hcross]
    constructor
    · rintro ⟨i,⟨hi,hb⟩,rfl⟩
      exact ⟨hi,i,hb,rfl⟩
    · rintro ⟨he,i,hb,rfl⟩
      exact ⟨i,⟨he,hb⟩,rfl⟩
  have hcut (U : Shore G) (hU : G.Proper U) :
      2 ≤ (G.cutFree U).card + (H.cutLinks (splitPreimage G H π U) ∩ B).card := by
    rw [← hfree]
    exact hB _ (splitPreimage_proper G H π hπ U hU)
  have hP : G.Connected (G.installed P) := by
    intro U hU
    apply card_pos.mp
    have h := hcut U hU
    have hi : (H.cutLinks (splitPreimage G H π U) ∩ B).Nonempty →
        (G.cutLinks U ∩ P).Nonempty := fun hn => hpay U ▸ hn.image _
    rw [installed_cut_card,inter_comm]
    by_cases hh : (G.cutFree U).Nonempty
    · have := card_pos.mpr hh
      omega
    · rw [not_nonempty_iff_eq_empty.mp hh,card_empty,zero_add] at h ⊢
      exact card_pos.mpr (hi (card_pos.mp (by omega)))
  have hR (U : Shore G) (hU : G.Proper U) (hc : (G.edgeCut (G.installed P) U).card = 1) :
      ∃ e ∈ R, G.edgeCut (G.installed P) U = {Sum.inr e} := by
    have hh := hcut U hU
    let K := H.cutLinks (splitPreimage G H π U) ∩ B
    change 2 ≤ (G.cutFree U).card + K.card at hh
    have hKn : K.Nonempty := card_pos.mp (by
      have hs := hc
      rw [installed_cut_card] at hs
      omega)
    have hPn : (G.cutLinks U ∩ P).Nonempty := hpay U ▸ hKn.image _
    have hPos := card_pos.mpr hPn
    rw [installed_cut_card,inter_comm] at hc
    have hF : G.cutFree U = ∅ := card_eq_zero.mp (by omega)
    have hK : 2 ≤ K.card := by simpa [hF] using hh
    obtain ⟨e,he⟩ := card_eq_one.mp (show (G.cutLinks U ∩ P).card = 1 by omega)
    have heP := (mem_inter.mp (he.symm ▸ mem_singleton_self e)).2
    have hSub : K ⊆ B.filter (fun i => ρ i = e) := by
      intro i hi
      refine mem_filter.mpr ⟨(mem_inter.mp hi).2,?_⟩
      have hw : ρ i ∈ K.image ρ := mem_image_of_mem _ hi
      rw [show K.image ρ = {e} from (hpay U).trans he] at hw
      exact mem_singleton.mp hw
    refine ⟨e,mem_filter.mpr ⟨heP,hK.trans (card_le_card hSub)⟩,?_⟩
    rw [edgeCut_installed,hF,he]
    ext i
    cases i <;> simp
  have hcard : P.card + R.card ≤ B.card := by
    have hsum := card_eq_sum_card_fiberwise (f := ρ) (s := B) (t := P)
      (fun i hi => mem_image_of_mem _ hi)
    have hle : (∑ e ∈ P, (1 + if e ∈ R then 1 else 0 : ℕ)) ≤
        ∑ e ∈ P, (B.filter (fun i => ρ i = e)).card := by
      apply sum_le_sum
      intro e he
      by_cases hr : e ∈ R
      · simpa [hr] using (mem_filter.mp hr).2
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
        have hn : (B.filter (fun j => ρ j = ρ i)).Nonempty := ⟨i,by simp [hi]⟩
        simpa [hr] using card_pos.mpr hn
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole] at hle
    have hEq' : P.filter (fun e => e ∈ R) = R := by
      ext e
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
    simpa [hEq',← hsum] using hle
  exact ⟨hP,hR,hcard⟩

/-- Duplicate paid labels finance projection repairs whenever full-preimage cuts
preserve free-edge counts and paid labels project endpoint by endpoint. -/
theorem projection_repair_of_full_preimage_cuts (G H : Instance)
    (π : Fin H.n → Fin G.n) (ρ : Fin H.m → Fin G.m)
    (hπ : Function.Surjective π)
    (hfree : ∀ U, (H.cutFree (univ.filter fun v => π v ∈ U)).card = (G.cutFree U).card)
    (hends : ∀ i, (π (H.link i).1, π (H.link i).2) = G.link (ρ i))
    (hG : G.Augments univ) (B : Purchase H) (hB : H.Augments B) :
    ∃ A : Purchase G, G.RepairsProjection H ρ B A := by
  obtain ⟨hP,hR,hCard⟩ := projected_purchase_reserve_spec G H π ρ hπ hfree hends B hB
  obtain ⟨A,hTrace,hAug,hCost⟩ := reserve_finances_bridge_repairs G hG (B.image ρ) (projectionReserve G H ρ B) hP hR
  exact ⟨A,hTrace,hAug,hCost.trans hCard⟩

/-! ### The split graph and its cut counts -/

noncomputable section
open Classical

private def IsolatedVertex (G : Instance) (v : Fin G.n) : Prop := (G.cutFree {v}).card = 0

private abbrev SplitIsolate (G : Instance) := {v : Fin G.n // IsolatedVertex G v}

private abbrev SplitVertex (G : Instance) := Fin G.n ⊕ SplitIsolate G

private def splitVertexProject (G : Instance) (a : SplitVertex G) : Fin G.n :=
  a.elim id Subtype.val

private abbrev SplitEnd (G : Instance) (v : Fin G.n) :=
  {a : SplitVertex G // splitVertexProject G a = v}

private abbrev SplitFreeLabel (G : Instance) := Fin G.f ⊕ SplitIsolate G

private abbrev SplitPaidLabel (G : Instance) :=
  Σ e : Fin G.m, SplitEnd G (G.link e).1 × SplitEnd G (G.link e).2

private def splitListEnumeration {α : Type} (rows : List α) (hRows : rows.Nodup) (hAll : ∀ a, a ∈ rows) :
    Fin rows.length ≃ α :=
  Equiv.ofBijective rows.get ⟨fun _ _ h => hRows.get_inj_iff.mp h,fun a => by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (hAll a)
    exact ⟨i,hi⟩⟩

private def splitListOrder {α : Type} [Fintype α] (rows : List α) (hRows : rows.Nodup) (hAll : ∀ a, a ∈ rows) :
    α ≃ Fin (Fintype.card α) :=
  (splitListEnumeration rows hRows hAll).symm.trans
    (finCongr (by simpa using Fintype.card_congr (splitListEnumeration rows hRows hAll)))

private theorem split_list_order_length {α : Type} [Fintype α] (rows : List α) (hRows : rows.Nodup)
    (hAll : ∀ a, a ∈ rows) : rows.length = Fintype.card α := by
  simpa using Fintype.card_congr (splitListEnumeration rows hRows hAll)

private theorem split_list_order_map {α β : Type} [Fintype α]
    (rows : List α) (hRows : rows.Nodup) (hAll : ∀ a, a ∈ rows) (f : α → β) :
    List.ofFn (fun i => f ((splitListOrder rows hRows hAll).symm i)) = rows.map f := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn,List.length_map] using (split_list_order_length rows hRows hAll).symm
  · intro i hi hj
    rw [List.getElem_ofFn,List.getElem_map]
    rfl

private def splitIsolateVertices (G : Instance) : List (Fin G.n) :=
  (List.finRange G.n).filter fun v => decide (IsolatedVertex G v)

private def splitIsolateRows (G : Instance) : List (SplitIsolate G) :=
  (splitIsolateVertices G).attachWith (IsolatedVertex G) fun _ hv => of_decide_eq_true (List.mem_filter.mp hv).2

private theorem split_isolate_rows_nodup (G : Instance) : (splitIsolateRows G).Nodup :=
  List.nodup_attachWith.mpr ((List.nodup_finRange G.n).filter _)

private theorem split_isolate_rows_complete (G : Instance) (v : SplitIsolate G) : v ∈ splitIsolateRows G :=
  (List.mem_attachWith _ v).mpr (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true v.property⟩)

private def splitVertexIndex (G : Instance) : SplitVertex G ≃ Fin (Fintype.card (SplitVertex G)) :=
  ((Equiv.refl (Fin G.n)).sumCongr
    (splitListOrder (splitIsolateRows G) (split_isolate_rows_nodup G) (split_isolate_rows_complete G))).trans
    (finSumFinEquiv.trans (finCongr (by simp [Fintype.card_sum])))

private def splitFreeRows (G : Instance) : List (SplitFreeLabel G) :=
  (List.finRange G.f).map Sum.inl ++ (splitIsolateRows G).map Sum.inr

private theorem split_free_rows_nodup (G : Instance) : (splitFreeRows G).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨(List.nodup_finRange _).map Sum.inl_injective,(split_isolate_rows_nodup G).map Sum.inr_injective,?_⟩
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
  exact Sum.inl_ne_inr

private theorem split_free_rows_complete (G : Instance) (a : SplitFreeLabel G) : a ∈ splitFreeRows G := by
  cases a with
  | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  | inr v => exact List.mem_append_right _ (List.mem_map.mpr ⟨v,split_isolate_rows_complete G v,rfl⟩)

private def splitFreeIndex (G : Instance) : SplitFreeLabel G ≃ Fin (Fintype.card (SplitFreeLabel G)) :=
  splitListOrder (splitFreeRows G) (split_free_rows_nodup G) (split_free_rows_complete G)

private def splitEndRows (G : Instance) (v : Fin G.n) : List (SplitEnd G v) :=
  ⟨Sum.inl v,rfl⟩ :: (if hv : IsolatedVertex G v then [⟨Sum.inr ⟨v,hv⟩,rfl⟩] else [])

private theorem split_end_rows_nodup (G : Instance) (v : Fin G.n) : (splitEndRows G v).Nodup := by
  by_cases h : IsolatedVertex G v <;> simp [splitEndRows,h,Subtype.ext_iff]

private theorem split_end_rows_complete (G : Instance) (v : Fin G.n) (a : SplitEnd G v) : a ∈ splitEndRows G v := by
  rcases a with ⟨u,h⟩
  cases u with
  | inl u =>
    change u = v at h
    subst u
    exact List.mem_cons_self
  | inr u =>
    change u.val = v at h
    subst v
    simp [splitEndRows,u.property]

private def splitPaidRowsFor (G : Instance) (e : Fin G.m) : List (SplitPaidLabel G) :=
  (splitEndRows G (G.link e).1).flatMap fun a =>
    (splitEndRows G (G.link e).2).map fun b => ⟨e,a,b⟩

private theorem split_paid_rows_for_nodup (G : Instance) (e : Fin G.m) : (splitPaidRowsFor G e).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    apply (split_end_rows_nodup G (G.link e).2).map
    intro b c h
    exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  · apply (split_end_rows_nodup G (G.link e).1).imp
    intro a b hn
    apply List.disjoint_left.mpr
    intro i hi hj
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨d,_,he⟩ := List.mem_map.mp hj
    exact hn (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp he).2)).symm

private theorem split_paid_rows_for_original (G : Instance) (e : Fin G.m) (i : SplitPaidLabel G)
    (hi : i ∈ splitPaidRowsFor G e) : i.1 = e := by
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hi
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  rfl

private def splitPaidRows (G : Instance) : List (SplitPaidLabel G) :=
  (List.finRange G.m).flatMap (splitPaidRowsFor G)

private theorem split_paid_rows_nodup (G : Instance) : (splitPaidRows G).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun e _ => split_paid_rows_for_nodup G e,?_⟩
  apply (List.nodup_finRange G.m).imp
  intro e f hn
  apply List.disjoint_left.mpr
  intro i hi hj
  exact hn ((split_paid_rows_for_original G e i hi).symm.trans (split_paid_rows_for_original G f i hj))

private theorem split_paid_rows_complete (G : Instance) (i : SplitPaidLabel G) : i ∈ splitPaidRows G := by
  obtain ⟨e,a,b⟩ := i
  exact List.mem_flatMap.mpr ⟨e,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨a,split_end_rows_complete G _ a,List.mem_map.mpr ⟨b,split_end_rows_complete G _ b,rfl⟩⟩⟩

private def splitPaidIndex (G : Instance) : SplitPaidLabel G ≃ Fin (Fintype.card (SplitPaidLabel G)) :=
  splitListOrder (splitPaidRows G) (split_paid_rows_nodup G) (split_paid_rows_complete G)

private def splitCenter (G : Instance) (v : Fin G.n) := splitVertexIndex G (.inl v)

private def splitClone (G : Instance) (v : SplitIsolate G) := splitVertexIndex G (.inr v)

private theorem split_centers_not_isolated (G : Instance) (i : Fin G.f) :
    ¬ IsolatedVertex G (G.free i).1 ∧ ¬ IsolatedVertex G (G.free i).2 := by
  have hn := free_loopless G i
  have hcut₁ : i ∈ G.cutFree {(G.free i).1} := (cutFree_mem_crosses G _ i).mpr
    (Or.inl ⟨by simp,by simpa using hn.symm⟩)
  have hcut₂ : i ∈ G.cutFree {(G.free i).2} := (cutFree_mem_crosses G _ i).mpr
    (Or.inr ⟨by simp,by simpa using hn⟩)
  exact ⟨(Nat.ne_of_gt (card_pos.mpr ⟨i,hcut₁⟩)),(Nat.ne_of_gt (card_pos.mpr ⟨i,hcut₂⟩))⟩

private def splitFreeEnds (G : Instance) :
    SplitFreeLabel G → Fin (Fintype.card (SplitVertex G)) × Fin (Fintype.card (SplitVertex G))
  | .inl i => (splitCenter G (G.free i).1,splitCenter G (G.free i).2)
  | .inr v => (splitCenter G v.1,splitClone G v)

private def splitPaidEnds (G : Instance) (i : SplitPaidLabel G) :
    Fin (Fintype.card (SplitVertex G)) × Fin (Fintype.card (SplitVertex G)) :=
  (splitVertexIndex G i.2.1.1,splitVertexIndex G i.2.2.1)

private abbrev splitInstance (G : Instance) : Instance where
  n := Fintype.card (SplitVertex G)
  f := Fintype.card (SplitFreeLabel G)
  m := Fintype.card (SplitPaidLabel G)
  two_vertices := G.two_vertices.trans (by simp [Fintype.card_sum])
  free i := splitFreeEnds G ((splitFreeIndex G).symm i)
  link i := splitPaidEnds G ((splitPaidIndex G).symm i)
  link_loopless i := by
    intro h
    let j := (splitPaidIndex G).symm i
    have heq : j.2.1.1 = j.2.2.1 := (splitVertexIndex G).injective h
    exact G.link_loopless j.1 (j.2.1.2.symm.trans ((congrArg (splitVertexProject G) heq).trans j.2.2.2))
  forest i := by
    let c := splitVertexIndex G
    let f := splitFreeIndex G
    let π := fun a => splitVertexProject G (c.symm a)
    rcases hi : f.symm i with j | v
    · obtain ⟨U,hU⟩ := G.forest j
      let W : Finset (Fin (Fintype.card (SplitVertex G))) := univ.filter (fun a => π a ∈ U)
      have hm (a : Fin (Fintype.card (SplitVertex G))) : a ∈ W ↔ π a ∈ U :=
        ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
      have hCtr (w : Fin G.n) : splitCenter G w ∈ W ↔ w ∈ U :=
        (hm _).trans (by simp [π,c,splitCenter,splitVertexProject])
      have hClone (w : SplitIsolate G) : splitClone G w ∈ W ↔ w.1 ∈ U :=
        (hm _).trans (by simp [π,c,splitClone,splitVertexProject])
      refine ⟨W,?_⟩
      intro e
      have hi' : f (.inl j) = i := (congrArg f hi).symm.trans (f.apply_symm_apply i)
      rcases he : f.symm e with k | w
      · have he' : f (.inl k) = e := (congrArg f he).symm.trans (f.apply_symm_apply e)
        rw [← he',← hi',f.injective.eq_iff]
        simpa [splitFreeEnds,crossesShore,hCtr] using hU k
      · have hn : e ≠ i := fun h => by rw [h,hi] at he; cases he
        simp [splitFreeEnds,crossesShore,hCtr,hClone,hn]
    · refine ⟨{splitClone G v},?_⟩
      intro e
      rcases he : f.symm e with k | w
      · have hn : e ≠ i := fun h => by rw [h,hi] at he; cases he
        simp [splitFreeEnds,splitCenter,splitClone,crossesShore,hn]
      · have hii : e = i ↔ w = v := by rw [← f.symm.injective.eq_iff,he,hi,Sum.inr.injEq]
        rw [hii]
        simp [splitFreeEnds,splitCenter,splitClone,crossesShore]

private def splitVertexMap (G : Instance) (a : Fin (splitInstance G).n) : Fin G.n :=
  splitVertexProject G ((splitVertexIndex G).symm a)

private def splitLabelMap (G : Instance) (i : Fin (splitInstance G).m) : Fin G.m :=
  ((splitPaidIndex G).symm i).1

private theorem splitVertexMap_center (G : Instance) (v : Fin G.n) :
    splitVertexMap G (splitCenter G v) = v := by
  simp [splitVertexMap,splitCenter,splitVertexProject]

private theorem splitVertexMap_clone (G : Instance) (v : SplitIsolate G) :
    splitVertexMap G (splitClone G v) = v.1 := by
  simp [splitVertexMap,splitClone,splitVertexProject]

private theorem splitVertexMap_onto (G : Instance) : Function.Surjective (splitVertexMap G) :=
  fun v => ⟨splitCenter G v,splitVertexMap_center G v⟩

private theorem split_projects_link (G : Instance) (i : Fin (splitInstance G).m) :
    (splitVertexMap G ((splitInstance G).link i).1,
      splitVertexMap G ((splitInstance G).link i).2) = G.link (splitLabelMap G i) := by
  let j := (splitPaidIndex G).symm i
  exact Prod.ext (by simpa [splitInstance,splitVertexMap,splitPaidEnds,splitLabelMap,j] using j.2.1.2)
    (by simpa [splitInstance,splitVertexMap,splitPaidEnds,splitLabelMap,j] using j.2.2.2)

private def splitOriginalShore (G : Instance) (U : Shore (splitInstance G)) : Shore G :=
  univ.filter (fun v => splitCenter G v ∈ U)

private def splitCloneCrossings (G : Instance) (U : Shore (splitInstance G)) : Finset (SplitIsolate G) :=
  univ.filter (fun v => ¬ (splitCenter G v.1 ∈ U ↔ splitClone G v ∈ U))

private theorem split_free_cut_count (G : Instance) (U : Shore (splitInstance G)) :
    ((splitInstance G).cutFree U).card =
      (G.cutFree (splitOriginalShore G U)).card + (splitCloneCrossings G U).card := by
  let H := splitInstance G
  let F := splitFreeIndex G
  have heq : H.cutFree U =
      ((G.cutFree (splitOriginalShore G U)).disjSum (splitCloneCrossings G U)).map F.toEmbedding := by
    ext i
    constructor
    · intro hi
      apply mem_map.mpr
      refine ⟨F.symm i,?_,F.apply_symm_apply i⟩
      have hc := (cutFree_mem_crosses H U i).mp hi
      change H.crosses U (splitFreeEnds G (F.symm i)) at hc
      rcases h : F.symm i with j | v
      · rw [h] at hc
        apply inl_mem_disjSum.mpr
        exact (cutFree_mem_crosses G _ j).mpr (by
          simpa [Instance.crosses,crossesShore,splitFreeEnds,splitOriginalShore] using hc)
      · rw [h] at hc
        apply inr_mem_disjSum.mpr
        rw [crosses_iff_mem_disagrees] at hc
        exact mem_filter.mpr ⟨mem_univ _,hc⟩
    · intro h
      obtain ⟨j,hj,hi⟩ := mem_map.mp h
      change F j = i at hi
      subst i
      apply (cutFree_mem_crosses H U (F j)).mpr
      change H.crosses U (splitFreeEnds G (F.symm (F j)))
      rw [F.symm_apply_apply]
      rcases j with i | v
      · have hc := (cutFree_mem_crosses G _ i).mp (inl_mem_disjSum.mp hj)
        simpa [Instance.crosses,crossesShore,splitFreeEnds,splitOriginalShore] using hc
      · rw [crosses_iff_mem_disagrees]
        exact (mem_filter.mp (inr_mem_disjSum.mp hj)).2
  simpa only [card_map,card_disjSum] using congrArg Finset.card heq

private theorem split_full_preimage_cut_count (G : Instance) (U : Shore G) :
    ((splitInstance G).cutFree (splitPreimage G (splitInstance G) (splitVertexMap G) U)).card =
      (G.cutFree U).card := by
  rw [split_free_cut_count]
  have ho : splitOriginalShore G (splitPreimage G (splitInstance G) (splitVertexMap G) U) = U := by
    ext v
    simp [splitOriginalShore,splitPreimage,splitVertexMap_center,mem_filter]
  have hc : splitCloneCrossings G (splitPreimage G (splitInstance G) (splitVertexMap G) U) = ∅ := by
    ext v
    simp [splitCloneCrossings,splitPreimage,splitVertexMap_center,splitVertexMap_clone,mem_filter]
  rw [ho,hc,card_empty,add_zero]

private theorem split_vertex_cases (G : Instance) (a : Fin (splitInstance G).n) :
    a = splitCenter G (splitVertexMap G a) ∨
      ∃ w : SplitIsolate G, a = splitClone G w ∧ splitVertexMap G a = w.1 := by
  rcases h : (splitVertexIndex G).symm a with v | w
  · left
    have ha := (congrArg (splitVertexIndex G) h).symm.trans ((splitVertexIndex G).apply_symm_apply a)
    have hπ : splitVertexMap G a = v := by simp [splitVertexMap,h,splitVertexProject]
    rw [hπ]
    exact ha.symm
  · right
    have ha := (congrArg (splitVertexIndex G) h).symm.trans ((splitVertexIndex G).apply_symm_apply a)
    exact ⟨w,ha.symm,by simp [splitVertexMap,h,splitVertexProject]⟩

private theorem split_fiber_of_isolate (G : Instance) (v : Fin G.n) (h : IsolatedVertex G v) :
    (univ.filter (fun a => splitVertexMap G a = v)) = {splitCenter G v,splitClone G ⟨v,h⟩} := by
  ext a
  simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · intro ha
    rcases split_vertex_cases G a with hc | ⟨w,hw,hπ⟩
    · exact Or.inl (hc.trans (congrArg (splitCenter G) ha))
    · have he : w = ⟨v,h⟩ := Subtype.ext (hπ.symm.trans ha)
      exact Or.inr (hw.trans (congrArg (splitClone G) he))
  · rintro (rfl | rfl)
    · exact splitVertexMap_center G v
    · exact splitVertexMap_clone G ⟨v,h⟩

private theorem split_center_of_not_isolated (G : Instance) (a : Fin (splitInstance G).n)
    (h : ¬ IsolatedVertex G (splitVertexMap G a)) : a = splitCenter G (splitVertexMap G a) := by
  rcases split_vertex_cases G a with hc | ⟨w,_,hw⟩
  · exact hc
  · exact (h (hw.symm ▸ w.2)).elim

private theorem split_fiber_of_nonisolate (G : Instance) (v : Fin G.n) (h : ¬ IsolatedVertex G v) :
    (univ.filter (fun a => splitVertexMap G a = v)) = {splitCenter G v} := by
  ext a
  simp only [mem_filter,mem_univ,true_and,mem_singleton]
  exact ⟨fun ha => (split_center_of_not_isolated G a (ha.symm ▸ h)).trans
    (congrArg (splitCenter G) ha),fun ha => ha.symm ▸ splitVertexMap_center G v⟩

private theorem split_vertices_fibers_card (G : Instance) (v : Fin G.n) :
    (univ.filter (fun a => splitVertexMap G a = v)).card =
      if (G.cutFree {v}).card = 0 then 2 else 1 := by
  classical
  by_cases h : IsolatedVertex G v
  · have hn : splitCenter G v ≠ splitClone G ⟨v,h⟩ := by simp [splitCenter,splitClone]
    have hv : (G.cutFree {v}).card = 0 := h
    rw [split_fiber_of_isolate G v h,card_pair hn,ite_eq_left hv]
  · have hv : (G.cutFree {v}).card ≠ 0 := h
    rw [split_fiber_of_nonisolate G v h,card_singleton,ite_eq_right hv]

private theorem split_paid_copies_card (G : Instance) (e : Fin G.m) (a b : Fin (splitInstance G).n)
    (ha : splitVertexMap G a = (G.link e).1) (hb : splitVertexMap G b = (G.link e).2) :
    (univ.filter fun i => splitLabelMap G i = e ∧ (splitInstance G).link i = (a,b)).card = 1 := by
  let L := splitPaidIndex G
  let C := splitVertexIndex G
  let j : SplitPaidLabel G := ⟨e,⟨⟨C.symm a,ha⟩,⟨C.symm b,hb⟩⟩⟩
  have heq : (univ.filter fun i => splitLabelMap G i = e ∧ (splitInstance G).link i = (a,b)) =
      {L j} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro hi
      rcases h : L.symm i with ⟨k,t⟩
      have hk : k = e := by simpa only [splitLabelMap,← show L = splitPaidIndex G from rfl,h] using hi.1
      subst k
      have hends : splitPaidEnds G (⟨e,t⟩ : SplitPaidLabel G) = (a,b) := by
        have hends := hi.2
        change splitPaidEnds G (L.symm i) = (a,b) at hends
        rwa [h] at hends
      have h₁ : t.1.1 = C.symm a := C.injective (by simpa [splitPaidEnds,C] using congrArg Prod.fst hends)
      have h₂ : t.2.1 = C.symm b := C.injective (by simpa [splitPaidEnds,C] using congrArg Prod.snd hends)
      have ht : t = j.2 := Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
      have hj : L.symm i = j := h.trans (congrArg (Sigma.mk e) ht)
      exact (L.apply_symm_apply i).symm.trans (congrArg L hj)
    · rintro rfl
      change (L.symm (L j)).1 = e ∧ splitPaidEnds G (L.symm (L j)) = (a,b)
      rw [L.symm_apply_apply]
      simp [j,C,splitPaidEnds]
  rw [heq,card_singleton]

private theorem free_cuts_between (G : Instance) (a b : Fin G.n) (hab : a ≠ b) (i : Fin G.f) :
    i ∈ G.cutFree {a} ∩ G.cutFree {b} ↔ G.free i = (a,b) ∨ G.free i = (b,a) := by
  have h (v : Fin G.n) : i ∈ G.cutFree {v} ↔ (G.free i).1 = v ∨ (G.free i).2 = v := by
    rw [cutFree_mem_crosses]
    have hn := free_loopless G i
    simp only [Instance.crosses,crossesShore,mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inl h.1
      · exact Or.inr h.1
    · rintro (h | h)
      · exact Or.inl ⟨h,fun h' => hn (h.trans h'.symm)⟩
      · exact Or.inr ⟨h,fun h' => hn (h'.trans h.symm)⟩
  simp only [mem_inter,h,Prod.ext_iff]
  grind

private theorem split_free_copies_card (G : Instance) (a b : Fin (splitInstance G).n) (hab : a ≠ b) :
    ((splitInstance G).cutFree {a} ∩ (splitInstance G).cutFree {b}).card =
      if splitVertexMap G a = splitVertexMap G b then 1 else
        (G.cutFree {splitVertexMap G a} ∩ G.cutFree {splitVertexMap G b}).card := by
  classical
  let H := splitInstance G
  let π := splitVertexMap G
  let F := splitFreeIndex G
  let S := H.cutFree {a} ∩ H.cutFree {b}
  have horig (i : Fin G.f) :
      F (.inl i) ∈ S ↔ H.free (F (.inl i)) = (a,b) ∨ H.free (F (.inl i)) = (b,a) :=
    free_cuts_between H a b hab _
  have hends (i : Fin G.f) :
      H.free (F (.inl i)) = (splitCenter G (G.free i).1,splitCenter G (G.free i).2) := by
    change splitFreeEnds G (F.symm (F (.inl i))) = _
    rw [F.symm_apply_apply]
    rfl
  have hclone (w : SplitIsolate G) :
      H.free (F (.inr w)) = (splitCenter G w.1,splitClone G w) := by
    change splitFreeEnds G (F.symm (F (.inr w))) = _
    rw [F.symm_apply_apply]
    rfl
  change S.card = if π a = π b then 1 else (G.cutFree {π a} ∩ G.cutFree {π b}).card
  by_cases hπ : π a = π b
  · rw [ite_eq_left hπ]
    have hf : a ∈ univ.filter (fun w => π w = π a) ∧ b ∈ univ.filter (fun w => π w = π a) :=
      ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,mem_filter.mpr ⟨mem_univ _,hπ.symm⟩⟩
    have hI : IsolatedVertex G (π a) := by
      by_contra h
      rw [show univ.filter (fun w => π w = π a) = {splitCenter G (π a)} from
        split_fiber_of_nonisolate G _ h] at hf
      exact hab ((mem_singleton.mp hf.1).trans (mem_singleton.mp hf.2).symm)
    let w : SplitIsolate G := ⟨π a,hI⟩
    have hPair : (a,b) = (splitCenter G w.1,splitClone G w) ∨
        (b,a) = (splitCenter G w.1,splitClone G w) := by
      rw [show univ.filter (fun w => π w = π a) = {splitCenter G w.1,splitClone G w} from
        split_fiber_of_isolate G _ hI] at hf
      have hp₁ := mem_insert.mp hf.1
      have hp₂ := mem_insert.mp hf.2
      simp only [mem_singleton] at hp₁ hp₂
      simp only [Prod.ext_iff]
      grind
    have hS : S = {F (.inr w)} := by
      ext e
      change e ∈ H.cutFree {a} ∩ H.cutFree {b} ↔ _
      rw [free_cuts_between H a b hab,mem_singleton]
      rcases h : F.symm e with i | v
      · have he : e = F (.inl i) := (F.apply_symm_apply e).symm.trans (congrArg F h)
        rw [he,hends,F.injective.eq_iff]
        simp only [Sum.inl_ne_inr,iff_false]
        intro hd
        apply free_loopless G i
        rcases hd with hd | hd
        · have ha : (G.free i).1 = π a := by
            simpa [π,splitVertexMap_center] using congrArg (π ∘ Prod.fst) hd
          have hb : (G.free i).2 = π b := by
            simpa [π,splitVertexMap_center] using congrArg (π ∘ Prod.snd) hd
          exact ha.trans (hπ.trans hb.symm)
        · have ha : (G.free i).1 = π b := by
            simpa [π,splitVertexMap_center] using congrArg (π ∘ Prod.fst) hd
          have hb : (G.free i).2 = π a := by
            simpa [π,splitVertexMap_center] using congrArg (π ∘ Prod.snd) hd
          exact ha.trans (hπ.symm.trans hb.symm)
      · have he : e = F (.inr v) := (F.apply_symm_apply e).symm.trans (congrArg F h)
        rw [he,hclone,F.injective.eq_iff,Sum.inr.injEq]
        constructor
        · intro hd
          apply Subtype.ext
          rcases hd with hd | hd
          · simpa [π,splitVertexMap_center] using congrArg (π ∘ Prod.fst) hd
          · simpa [π,splitVertexMap_clone] using congrArg (π ∘ Prod.snd) hd
        · rintro rfl
          exact hPair.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
    rw [hS,card_singleton]
  · rw [ite_eq_right hπ]
    let J := G.cutFree {π a} ∩ G.cutFree {π b}
    let emb : Fin G.f ↪ Fin H.f := ⟨fun i => F (.inl i),fun _ _ h => Sum.inl.inj (F.injective h)⟩
    have hs (i : Fin G.f) : i ∈ J ↔ F (.inl i) ∈ S := by
      rw [free_cuts_between G _ _ hπ,horig,hends]
      have hiso := split_centers_not_isolated G i
      constructor
      · intro he
        rcases he with he | he
        · have hIsoA : ¬ IsolatedVertex G (π a) := by simpa [he] using hiso.1
          have hIsoB : ¬ IsolatedVertex G (π b) := by simpa [he] using hiso.2
          rw [he]
          exact Or.inl (Prod.ext (split_center_of_not_isolated G a hIsoA).symm
            (split_center_of_not_isolated G b hIsoB).symm)
        · have hIsoA : ¬ IsolatedVertex G (π a) := by simpa [he] using hiso.2
          have hIsoB : ¬ IsolatedVertex G (π b) := by simpa [he] using hiso.1
          rw [he]
          exact Or.inr (Prod.ext (split_center_of_not_isolated G b hIsoB).symm
            (split_center_of_not_isolated G a hIsoA).symm)
      · rintro (he | he)
        · exact Or.inl (by simpa [π,splitVertexMap_center] using congrArg (Prod.map π π) he)
        · exact Or.inr (by simpa [π,splitVertexMap_center] using congrArg (Prod.map π π) he)
    have heq : S = J.map emb := by
      ext e
      constructor
      · intro he
        apply mem_map.mpr
        rcases hn : F.symm e with i | w
        · have hi : F (.inl i) = e := (congrArg F hn).symm.trans (F.apply_symm_apply e)
          exact ⟨i,(hs i).mpr (hi.symm ▸ he),hi⟩
        · have hi : F (.inr w) = e := (congrArg F hn).symm.trans (F.apply_symm_apply e)
          change e ∈ H.cutFree {a} ∩ H.cutFree {b} at he
          rw [← hi,free_cuts_between H a b hab,hclone] at he
          apply (hπ ?_).elim
          rcases he with he | he
          · have ha : w.1 = π a := by
              simpa [π,splitVertexMap_center] using congrArg (π ∘ Prod.fst) he
            have hb : w.1 = π b := by
              simpa [π,splitVertexMap_clone] using congrArg (π ∘ Prod.snd) he
            exact ha.symm.trans hb
          · have ha : w.1 = π b := by
              simpa [π,splitVertexMap_center] using congrArg (π ∘ Prod.fst) he
            have hb : w.1 = π a := by
              simpa [π,splitVertexMap_clone] using congrArg (π ∘ Prod.snd) he
            exact hb.symm.trans ha
      · intro he
        obtain ⟨i,hi,rfl⟩ := mem_map.mp he
        exact (hs i).mp hi
    simpa only [card_map] using congrArg Finset.card heq

private theorem constructed_isolateSplit (G : Instance) :
    IsolateSplit G (splitInstance G) (splitVertexMap G) (splitLabelMap G) :=
  ⟨split_vertices_fibers_card G,split_free_copies_card G,split_projects_link G,split_paid_copies_card G⟩

end

noncomputable section
open Classical

private theorem split_shore_mem_of_no_crossing (G : Instance) (U : Shore (splitInstance G))
    (h : splitCloneCrossings G U = ∅) (a : Fin (splitInstance G).n) :
    a ∈ U ↔ splitVertexMap G a ∈ splitOriginalShore G U := by
  have hc (v : Fin G.n) : v ∈ splitOriginalShore G U ↔ splitCenter G v ∈ U := by
    simp [splitOriginalShore]
  rcases split_vertex_cases G a with hctr | ⟨w,hw,hπ⟩
  · exact (iff_of_eq (congrArg (fun v => v ∈ U) hctr)).trans (hc _).symm
  · have hh : w ∉ splitCloneCrossings G U := by simp [h]
    have hnc : splitCenter G w.1 ∈ U ↔ splitClone G w ∈ U := by
      by_contra hn
      exact hh (mem_filter.mpr ⟨mem_univ _,hn⟩)
    rw [hπ,hc,hw]
    exact hnc.symm

private theorem split_saturated_of_no_crossing (G : Instance) (U : Shore (splitInstance G))
    (h : splitCloneCrossings G U = ∅) :
    U = splitPreimage G (splitInstance G) (splitVertexMap G) (splitOriginalShore G U) := by
  ext a
  simpa [splitPreimage] using split_shore_mem_of_no_crossing G U h a

private theorem split_freeConnected_iff (G : Instance) (a b : Fin (splitInstance G).n) :
    (splitInstance G).freeConnected univ a b ↔
      G.freeConnected univ (splitVertexMap G a) (splitVertexMap G b) := by
  constructor
  · intro h U ha hb
    have hp (v : Fin (splitInstance G).n) :
        v ∈ splitPreimage G (splitInstance G) (splitVertexMap G) U ↔ splitVertexMap G v ∈ U := by
      simp [splitPreimage]
    have hc := h _ ((hp _).mpr ha) (fun h => hb ((hp _).mp h))
    rw [inter_univ] at hc ⊢
    apply card_pos.mp
    rw [← split_full_preimage_cut_count G U]
    exact card_pos.mpr hc
  · intro h U ha hb
    rw [inter_univ]
    by_contra hn
    have hc := split_free_cut_count G U
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at hc
    have hz : splitCloneCrossings G U = ∅ := card_eq_zero.mp (by omega)
    have ha' := (split_shore_mem_of_no_crossing G U hz a).mp ha
    have hb' := fun h => hb ((split_shore_mem_of_no_crossing G U hz b).mpr h)
    have he := h _ ha' hb'
    rw [inter_univ] at he
    have := card_pos.mpr he
    omega

private theorem split_component_is_preimage (G : Instance) (a : Fin (splitInstance G).n) :
    freeComponent (splitInstance G) a =
      splitPreimage G (splitInstance G) (splitVertexMap G) (freeComponent G (splitVertexMap G a)) := by
  ext b
  simp only [freeComponent,splitPreimage,mem_filter,mem_univ,true_and]
  exact split_freeConnected_iff G a b

private theorem split_components_image (G : Instance) :
    let H := splitInstance G
    let lift := splitPreimage G H (splitVertexMap G)
    H.components = G.components.image lift := by
  intro H lift
  let π := splitVertexMap G
  ext C
  constructor
  · intro hC
    obtain ⟨a,_,rfl⟩ := mem_image.mp hC
    exact mem_image.mpr ⟨freeComponent G (π a),freeComponent_mem G _,split_component_is_preimage G a |>.symm⟩
  · intro hC
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hC
    obtain ⟨v,_,rfl⟩ := mem_image.mp hD
    obtain ⟨a,ha⟩ := splitVertexMap_onto G v
    have h := split_component_is_preimage G a
    change freeComponent H a = lift (freeComponent G (π a)) at h
    rw [show π a = v from ha] at h
    exact h ▸ freeComponent_mem H a

private theorem split_components_card (G : Instance) :
    (splitInstance G).components.card = G.components.card := by
  let H := splitInstance G
  let π := splitVertexMap G
  let lift := splitPreimage G H π
  have hEq : H.components = G.components.image lift := split_components_image G
  have hi : Function.Injective lift := by
    intro C D hEq'
    ext v
    obtain ⟨a,ha⟩ := splitVertexMap_onto G v
    have he : a ∈ lift C ↔ a ∈ lift D := hEq' ▸ Iff.rfl
    simpa [lift,splitPreimage,show π a = v from ha] using he
  rw [hEq,card_image_of_injective _ hi]

private theorem split_components_size (G : Instance) (U : Shore (splitInstance G))
    (hU : U ∈ (splitInstance G).components) : 2 ≤ U.card := by
  let H := splitInstance G
  let π := splitVertexMap G
  obtain ⟨a,_,rfl⟩ := mem_image.mp hU
  change 2 ≤ (freeComponent H a).card
  rw [split_component_is_preimage G a]
  let v := π a
  have hv : v ∈ freeComponent G v := freeComponent_self G v
  by_cases hI : IsolatedVertex G v
  · let w : SplitIsolate G := ⟨v,hI⟩
    have h1 : splitCenter G v ∈ splitPreimage G H π (freeComponent G v) := by
      simpa [splitPreimage,π,splitVertexMap_center] using hv
    have h2 : splitClone G w ∈ splitPreimage G H π (freeComponent G v) := by
      simpa [splitPreimage,π,splitVertexMap_clone,w] using hv
    have hne : splitCenter G v ≠ splitClone G w := by simp [splitCenter,splitClone]
    have hsub : {splitCenter G v,splitClone G w} ⊆ splitPreimage G H π (freeComponent G v) :=
      insert_subset_iff.mpr ⟨h1,singleton_subset_iff.mpr h2⟩
    simpa only [card_pair hne] using card_le_card hsub
  · have hpos : 0 < (G.cutFree {v}).card := Nat.pos_of_ne_zero hI
    obtain ⟨i,hi⟩ := card_pos.mp hpos
    have hc := freeLabel_connects G univ i (mem_univ _)
    obtain ⟨w,hw,hne⟩ : ∃ w ∈ freeComponent G v, v ≠ w := by
      rcases (cutFree_mem_crosses G {v} i).mp hi with h | h
      · have he := mem_singleton.mp h.1
        exact ⟨(G.free i).2,mem_filter.mpr ⟨mem_univ _,he ▸ hc⟩,
          fun h' => h.2 (mem_singleton.mpr h'.symm)⟩
      · have he := mem_singleton.mp h.1
        exact ⟨(G.free i).1,mem_filter.mpr ⟨mem_univ _,he ▸ freeConnected_symm G hc⟩,
          fun h' => h.2 (mem_singleton.mpr h'.symm)⟩
    have h1 : splitCenter G v ∈ splitPreimage G H π (freeComponent G v) := by
      simpa [splitPreimage,π,splitVertexMap_center] using hv
    have h2 : splitCenter G w ∈ splitPreimage G H π (freeComponent G v) := by
      simpa [splitPreimage,π,splitVertexMap_center] using hw
    have hne' : splitCenter G v ≠ splitCenter G w := by
      simpa [splitCenter] using hne
    have hsub : {splitCenter G v,splitCenter G w} ⊆ splitPreimage G H π (freeComponent G v) :=
      insert_subset_iff.mpr ⟨h1,singleton_subset_iff.mpr h2⟩
    simpa only [card_pair hne'] using card_le_card hsub

private theorem split_paid_filter_card (G : Instance) (e : Fin G.m)
    (P : Fin (splitInstance G).n → Fin (splitInstance G).n → Prop) :
    (univ.filter fun i => splitLabelMap G i = e ∧ P ((splitInstance G).link i).1
      ((splitInstance G).link i).2).card =
        (univ.filter fun t : SplitEnd G (G.link e).1 × SplitEnd G (G.link e).2 =>
          P (splitVertexIndex G t.1.1) (splitVertexIndex G t.2.1)).card := by
  classical
  let L := splitPaidIndex G
  let K := univ.filter fun t : SplitEnd G (G.link e).1 × SplitEnd G (G.link e).2 =>
    P (splitVertexIndex G t.1.1) (splitVertexIndex G t.2.1)
  let emb : (SplitEnd G (G.link e).1 × SplitEnd G (G.link e).2) ↪ Fin (splitInstance G).m :=
    ⟨fun t => L ⟨e,t⟩, fun t u h => by
      have hh := L.injective h
      simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using hh⟩
  have h : (univ.filter fun i => splitLabelMap G i = e ∧ P ((splitInstance G).link i).1
      ((splitInstance G).link i).2) = K.map emb := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro hi
      rcases he : L.symm i with ⟨f,t⟩
      have hf : f = e := by
        have hh := hi.1
        change (L.symm i).1 = e at hh
        rwa [he] at hh
      subst f
      refine ⟨t,?_ ,?_⟩
      · apply mem_filter.mpr
        have hh := hi.2
        change P (splitPaidEnds G (L.symm i)).1 (splitPaidEnds G (L.symm i)).2 at hh
        rw [he] at hh
        exact ⟨mem_univ _,hh⟩
      · change L ⟨e,t⟩ = i
        exact (congrArg L he).symm.trans (L.apply_symm_apply i)
    · rintro ⟨t,ht,rfl⟩
      change (L.symm (L ⟨e,t⟩)).1 = e ∧
        P (splitPaidEnds G (L.symm (L ⟨e,t⟩))).1 (splitPaidEnds G (L.symm (L ⟨e,t⟩))).2
      rw [L.symm_apply_apply]
      exact ⟨rfl,(mem_filter.mp ht).2⟩
  simpa only [card_map] using congrArg Finset.card h

private theorem split_end_membership_count (G : Instance) (v : Fin G.n)
    (P : Fin (splitInstance G).n → Prop) :
    (univ.filter (fun a : SplitEnd G v => P (splitVertexIndex G a.1))).card =
      (univ.filter (fun a => splitVertexMap G a = v ∧ P a)).card := by
  classical
  let V := splitVertexIndex G
  refine card_nbij (fun a : SplitEnd G v => V a.1) ?_ ?_ ?_
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _,?_,(mem_filter.mp ha).2⟩
    change splitVertexProject G (V.symm (V a.1)) = v
    rw [V.symm_apply_apply]
    exact a.2
  · intro a _ b _ h
    exact Subtype.ext (V.injective h)
  · intro a ha
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp ha).2
    refine ⟨⟨V.symm a,h₁⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,V.apply_symm_apply a⟩
    change P (V (V.symm a))
    rwa [V.apply_symm_apply]

private theorem split_end_card (G : Instance) (v : Fin G.n) :
    Fintype.card (SplitEnd G v) = if (G.cutFree {v}).card = 0 then 2 else 1 := by
  have h := split_end_membership_count G v (fun _ => True)
  simpa only [filter_true,Fintype.card, and_true] using h.trans (by
    simpa only [and_true] using split_vertices_fibers_card G v)

private def splitLabelFiber (G : Instance) (e : Fin G.m) : Purchase (splitInstance G) :=
  univ.filter fun i => splitLabelMap G i = e

private theorem split_label_fiber_card (G : Instance) (e : Fin G.m) :
    (splitLabelFiber G e).card =
      Fintype.card (SplitEnd G (G.link e).1) * Fintype.card (SplitEnd G (G.link e).2) := by
  simpa [splitLabelFiber] using split_paid_filter_card G e (fun _ _ => True)

private theorem split_label_fiber_pos (G : Instance) (e : Fin G.m) : 0 < (splitLabelFiber G e).card := by
  rw [split_label_fiber_card,split_end_card,split_end_card]
  split <;> split <;> decide

private theorem splitPoint_boxes (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (i : Fin (splitInstance G).m) :
    0 ≤ splitPoint G (splitInstance G) (splitLabelMap G) x i ∧
      splitPoint G (splitInstance G) (splitLabelMap G) x i ≤ 1 := by
  let e := splitLabelMap G i
  have hp : (0 : ℚ) < (splitLabelFiber G e).card := by exact_mod_cast split_label_fiber_pos G e
  have h₁ : (1 : ℚ) ≤ (splitLabelFiber G e).card := by
    exact_mod_cast (show 1 ≤ (splitLabelFiber G e).card from split_label_fiber_pos G e)
  change 0 ≤ x e / (splitLabelFiber G e).card ∧ x e / (splitLabelFiber G e).card ≤ 1
  exact ⟨div_nonneg (base_boxes G x hx e).1 hp.le,(div_le_iff₀ hp).mpr (by
    simpa using (base_boxes G x hx e).2.trans h₁)⟩

private theorem split_mass_fiber_sum (G : Instance) (x : Point G) (S : Purchase (splitInstance G)) :
    (splitInstance G).mass (splitPoint G (splitInstance G) (splitLabelMap G) x) S =
      ∑ e : Fin G.m, ((S.filter fun i => splitLabelMap G i = e).card : ℚ) *
        (x e / (splitLabelFiber G e).card) := by
  let y := splitPoint G (splitInstance G) (splitLabelMap G) x
  have h := sum_fiberwise_of_maps_to
    (s := S) (t := (univ : Purchase G)) (g := splitLabelMap G) (fun i _ => mem_univ _) y
  unfold Instance.mass
  rw [← h]
  refine sum_congr rfl (fun e _ => ?_)
  calc
    (∑ i ∈ S.filter (fun i => splitLabelMap G i = e), y i) =
        ∑ _ ∈ S.filter (fun i => splitLabelMap G i = e), x e / (splitLabelFiber G e).card := by
      apply sum_congr rfl
      intro i hi
      unfold y splitPoint splitLabelFiber
      rw [(mem_filter.mp hi).2]
    _ = _ := by simp [nsmul_eq_mul]

private theorem split_cutLinks_full_preimage (G : Instance) (U : Shore G) (i : Fin (splitInstance G).m) :
    i ∈ (splitInstance G).cutLinks (splitPreimage G (splitInstance G) (splitVertexMap G) U) ↔
      splitLabelMap G i ∈ G.cutLinks U := by
  rw [cutLinks_mem_crosses,cutLinks_mem_crosses,← split_projects_link G i]
  simp [Instance.crosses,crossesShore,splitPreimage]

private theorem split_mass_full_preimage_cut (G : Instance) (x : Point G) (U : Shore G) :
    (splitInstance G).mass (splitPoint G (splitInstance G) (splitLabelMap G) x)
        ((splitInstance G).cutLinks (splitPreimage G (splitInstance G) (splitVertexMap G) U)) =
      G.mass x (G.cutLinks U) := by
  rw [split_mass_fiber_sum,mass_as_sum]
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ G.cutLinks U
  · have heq : ((splitInstance G).cutLinks (splitPreimage G (splitInstance G) (splitVertexMap G) U)).filter
        (fun i => splitLabelMap G i = e) = splitLabelFiber G e := by
      ext i
      simp only [splitLabelFiber,mem_filter,mem_univ,true_and]
      exact ⟨And.right,fun hi => ⟨(split_cutLinks_full_preimage G U i).mpr (hi.symm ▸ he),hi⟩⟩
    rw [heq,ite_eq_left he]
    have hp : ((splitLabelFiber G e).card : ℚ) ≠ 0 := by exact_mod_cast (split_label_fiber_pos G e).ne'
    rw [mul_comm,div_mul_cancel₀ _ hp]
  · have heq : ((splitInstance G).cutLinks (splitPreimage G (splitInstance G) (splitVertexMap G) U)).filter
        (fun i => splitLabelMap G i = e) = ∅ := by
      ext i
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun hi => he (hi.2 ▸ (split_cutLinks_full_preimage G U i).mp hi.1)
    simp [heq,he]

private theorem split_mem_of_other_vertex (G : Instance) (U : Shore (splitInstance G))
    (w : SplitIsolate G) (hW : splitCloneCrossings G U = {w}) (a : Fin (splitInstance G).n)
    (ha : splitVertexMap G a ≠ w.1) : a ∈ U ↔ splitCenter G (splitVertexMap G a) ∈ U := by
  rcases split_vertex_cases G a with h | ⟨v,hv,hπ⟩
  · exact iff_of_eq (congrArg (fun u => u ∈ U) h)
  · have hvw : v ≠ w := fun h => ha (h ▸ hπ)
    have hn : v ∉ splitCloneCrossings G U := by simp [hW,hvw]
    have hnc : splitCenter G v.1 ∈ U ↔ splitClone G v ∈ U := by
      by_contra h
      exact hn (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [hπ,hv]
    exact hnc.symm

private theorem split_end_one_crossing_choice (G : Instance) (U : Shore (splitInstance G))
    (w : SplitIsolate G) (hw : w ∈ splitCloneCrossings G U) (v : Fin G.n) (hv : v = w.1)
    (b : Prop) :
    (univ.filter fun a : SplitEnd G v => ¬ (splitVertexIndex G a.1 ∈ U ↔ b)).card = 1 := by
  classical
  subst v
  have h := split_end_membership_count G w.1 (fun a => ¬ (a ∈ U ↔ b))
  calc
    _ = (univ.filter fun a => splitVertexMap G a = w.1 ∧ ¬ (a ∈ U ↔ b)).card := by
      convert h using 1 <;> congr 1 <;> ext a <;> simp
    _ = 1 := ?_
  have heq : (univ.filter fun a => splitVertexMap G a = w.1 ∧ ¬ (a ∈ U ↔ b)) =
      (univ.filter (fun a => splitVertexMap G a = w.1)).filter (fun a => ¬ (a ∈ U ↔ b)) := by
    ext a
    simp
  rw [heq,split_fiber_of_isolate G w.1 w.2]
  have hc := (mem_filter.mp hw).2
  by_cases h₁ : splitCenter G w.1 ∈ U <;> by_cases h₂ : splitClone G w ∈ U <;>
    by_cases hb : b <;> simp_all [filter_insert,filter_singleton]

private theorem split_label_half_crosses (G : Instance) (U : Shore (splitInstance G))
    (w : SplitIsolate G) (hW : splitCloneCrossings G U = {w}) (e : Fin G.m)
    (he : e ∈ G.cutLinks {w.1}) :
    (splitLabelFiber G e).card =
      2 * (((splitInstance G).cutLinks U).filter (fun i => splitLabelMap G i = e)).card := by
  classical
  let H := splitInstance G
  let a := (G.link e).1
  let b := (G.link e).2
  let V := splitVertexIndex G
  have hw : w ∈ splitCloneCrossings G U := hW.symm ▸ mem_singleton_self _
  have hcut : (H.cutLinks U).filter (fun i => splitLabelMap G i = e) =
      univ.filter (fun i => splitLabelMap G i = e ∧ ¬ ((H.link i).1 ∈ U ↔ (H.link i).2 ∈ U)) := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    rw [cutLinks_mem_crosses H U i,crosses_iff_mem_disagrees]
    exact and_comm
  rw [split_label_fiber_card,hcut]
  have hcount := split_paid_filter_card G e (fun u v => ¬ (u ∈ U ↔ v ∈ U))
  rw [show (univ.filter (fun i => splitLabelMap G i = e ∧ ¬ ((H.link i).1 ∈ U ↔ (H.link i).2 ∈ U))).card =
    (univ.filter fun t : SplitEnd G (G.link e).1 × SplitEnd G (G.link e).2 =>
      ¬ (V t.1.1 ∈ U ↔ V t.2.1 ∈ U)).card by
        convert hcount using 1 <;> congr 1 <;> ext i <;> simp
        · exact fun _ => Iff.rfl
        · rfl]
  change Fintype.card (SplitEnd G a) * Fintype.card (SplitEnd G b) =
    2 * (univ.filter fun t : SplitEnd G a × SplitEnd G b =>
      ¬ (V t.1.1 ∈ U ↔ V t.2.1 ∈ U)).card
  have hOther (t : Fin G.n) (ht : t ≠ w.1) (z : SplitEnd G t) :
      V z.1 ∈ U ↔ splitCenter G t ∈ U := by
    have hπ : splitVertexMap G (V z.1) = t := by
      unfold splitVertexMap
      change splitVertexProject G (V.symm (V z.1)) = t
      rw [V.symm_apply_apply]
      exact z.2
    simpa only [hπ] using split_mem_of_other_vertex G U w hW (V z.1) (hπ.symm ▸ ht)
  have hTwo (t : Fin G.n) (ht : t = w.1) : Fintype.card (SplitEnd G t) = 2 := by
    rw [ht,split_end_card,ite_eq_left (show (G.cutFree {w.1}).card = 0 from w.2)]
  have hab : a ≠ b := G.link_loopless e
  have hp := (cutLinks_singleton_mem G w.1 e).mp he
  simp only [Instance.linkEnds,mem_insert,mem_singleton] at hp
  rcases hp with he | he
  · have ha : a = w.1 := he.symm
    have hb : b ≠ w.1 := fun hb => hab (ha.trans hb.symm)
    let S := univ.filter (fun u : SplitEnd G a => ¬ (V u.1 ∈ U ↔ splitCenter G b ∈ U))
    have hh : (univ.filter fun t : SplitEnd G a × SplitEnd G b =>
        ¬ (V t.1.1 ∈ U ↔ V t.2.1 ∈ U)) = S ×ˢ (univ : Finset (SplitEnd G b)) := by
      ext t
      simp only [mem_filter,mem_univ,true_and,mem_product,S,hOther b hb,and_true]
    have hS : S.card = 1 := by
      convert split_end_one_crossing_choice G U w hw a ha (splitCenter G b ∈ U) using 1
      congr 1
      ext u
      simp [S,V]
    rw [hh,card_product,hTwo a ha,hS,one_mul,card_univ]
  · have hb : b = w.1 := he.symm
    have ha : a ≠ w.1 := fun ha => hab (ha.trans hb.symm)
    let S := univ.filter (fun u : SplitEnd G b => ¬ (V u.1 ∈ U ↔ splitCenter G a ∈ U))
    have hh : (univ.filter fun t : SplitEnd G a × SplitEnd G b =>
        ¬ (V t.1.1 ∈ U ↔ V t.2.1 ∈ U)) = (univ : Finset (SplitEnd G a)) ×ˢ S := by
      ext t
      simp only [mem_filter,mem_univ,true_and,mem_product,S,hOther a ha]
      tauto
    have hS : S.card = 1 := by
      convert split_end_one_crossing_choice G U w hw b hb (splitCenter G a ∈ U) using 1
      congr 1
      ext u
      simp [S,V]
    rw [hh,card_product,hTwo b hb,hS,mul_one,card_univ,mul_comm]

private theorem split_mass_single_crossing (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (U : Shore (splitInstance G)) (w : SplitIsolate G) (hW : splitCloneCrossings G U = {w}) :
    G.mass x (G.cutLinks {w.1}) / 2 ≤
      (splitInstance G).mass (splitPoint G (splitInstance G) (splitLabelMap G) x)
        ((splitInstance G).cutLinks U) := by
  classical
  rw [mass_as_sum,split_mass_fiber_sum,div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro e _
  have hpos : (0 : ℚ) < (splitLabelFiber G e).card := by
    exact_mod_cast split_label_fiber_pos G e
  by_cases he : e ∈ G.cutLinks {w.1}
  · rw [ite_eq_left he,← mul_div_assoc]
    apply le_of_eq
    apply (eq_div_iff hpos.ne').mpr
    have hc : ((splitLabelFiber G e).card : ℚ) =
        2 * (((splitInstance G).cutLinks U).filter (fun i => splitLabelMap G i = e)).card := by
      exact_mod_cast split_label_half_crosses G U w hW e he
    rw [hc]
    ring
  · rw [ite_eq_right he,zero_mul]
    exact mul_nonneg (by positivity) (div_nonneg (base_boxes G x hx e).1 hpos.le)

private theorem split_baseFeasible (G : Instance) (x : Point G) (hx : G.BaseFeasible x) :
    (splitInstance G).BaseFeasible (splitPoint G (splitInstance G) (splitLabelMap G) x) := by
  classical
  let H := splitInstance G
  let y := splitPoint G H (splitLabelMap G) x
  intro r hr
  cases r with
  | lower i =>
    simpa [Row.Holds,Instance.baseRow,ite_mul,sum_ite_eq'] using (splitPoint_boxes G x hx i).1
  | upper i =>
    simpa [Row.Holds,Instance.baseRow,ite_mul,sum_ite_eq'] using (splitPoint_boxes G x hx i).2
  | cut U =>
    change H.Proper U at hr
    suffices hh : 2 ≤ ((H.cutFree U).card : ℚ) + H.mass y (H.cutLinks U) by
      simp only [Row.Holds,Instance.baseRow,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast,
        Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul]
      change (2 : ℚ) - (H.cutFree U).card ≤ ∑ i, if i ∈ H.cutLinks U then y i else 0
      rw [← mass_as_sum H y]
      linarith
    let A := splitOriginalShore G U
    let C := splitCloneCrossings G U
    have hF : (H.cutFree U).card = (G.cutFree A).card + C.card := split_free_cut_count G U
    by_cases hc : 2 ≤ C.card
    · have hq : (2 : ℚ) ≤ (H.cutFree U).card := by exact_mod_cast (show 2 ≤ (H.cutFree U).card by omega)
      have hm : 0 ≤ H.mass y (H.cutLinks U) := sum_nonneg (fun i _ => (splitPoint_boxes G x hx i).1)
      linarith
    · by_cases hC : C.card = 1
      · obtain ⟨w,hw⟩ := card_eq_one.mp hC
        have hmass := split_mass_single_crossing G x hx U w hw
        have hleaf := base_cut G x hx {w.1} (singleton_proper G _)
        rw [show (G.cutFree {w.1}).card = 0 from w.2,Nat.cast_zero,zero_add] at hleaf
        have hq : (1 : ℚ) ≤ (H.cutFree U).card := by exact_mod_cast (show 1 ≤ (H.cutFree U).card by omega)
        change G.mass x (G.cutLinks {w.1}) / 2 ≤ H.mass y (H.cutLinks U) at hmass
        linarith
      · have h0 : C = ∅ := card_eq_zero.mp (by omega)
        have hU : U = splitPreimage G H (splitVertexMap G) A := split_saturated_of_no_crossing G U h0
        have hA : G.Proper A := by
          constructor
          · by_contra hn
            have ha := not_nonempty_iff_eq_empty.mp hn
            rw [hU,ha] at hr
            exact (show ¬ H.Proper (splitPreimage G H (splitVertexMap G) ∅) from by
              simp [Instance.Proper,splitPreimage]) hr
          · intro hn
            rw [hU,hn] at hr
            exact (show ¬ H.Proper (splitPreimage G H (splitVertexMap G) univ) from by
              simp [Instance.Proper,splitPreimage]) hr
        rw [hU,split_full_preimage_cut_count G A]
        change 2 ≤ ((G.cutFree A).card : ℚ) +
          H.mass (splitPoint G H (splitLabelMap G) x) (H.cutLinks (splitPreimage G H (splitVertexMap G) A))
        rw [split_mass_full_preimage_cut G x A]
        exact base_cut G x hx A hA

private theorem baseFeasible_augments_univ (G : Instance) (x : Point G) (hx : G.BaseFeasible x) :
    G.Augments univ := by
  intro U hU
  rw [inter_univ]
  have h := base_cut G x hx U hU
  have hm : G.mass x (G.cutLinks U) ≤ ((G.cutLinks U).card : ℚ) := by
    unfold Instance.mass
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (sum_le_sum fun e (_ : e ∈ G.cutLinks U) => (base_boxes G x hx e).2)
  have hc : (2 : ℚ) ≤ (G.cutFree U).card + (G.cutLinks U).card := h.trans (add_le_add (le_refl _) hm)
  exact_mod_cast hc

end

noncomputable section
open Classical

private theorem split_free_degree_pos (G : Instance) (a : Fin (splitInstance G).n) :
    0 < ((splitInstance G).cutFree {a}).card := by
  let H := splitInstance G
  let C := freeComponent H a
  have hC : 2 ≤ C.card := split_components_size G C (freeComponent_mem H a)
  obtain ⟨b,hb,hne⟩ : ∃ b ∈ C, b ≠ a := by
    by_contra! h
    have hsub : C ⊆ {a} := fun b hb => mem_singleton.mpr (h b hb)
    have hc := card_le_card hsub
    rw [card_singleton] at hc
    omega
  have hconn := (mem_filter.mp hb).2
  have h := hconn {a} (mem_singleton_self _) (fun hb' => hne (mem_singleton.mp hb'))
  rw [inter_univ] at h
  exact card_pos.mpr h

private theorem split_nonisolated_degree (G : Instance) (a : Fin (splitInstance G).n)
    (h : ¬ IsolatedVertex G (splitVertexMap G a)) :
    ((splitInstance G).cutFree {a}).card = (G.cutFree {splitVertexMap G a}).card := by
  have heq : splitPreimage G (splitInstance G) (splitVertexMap G) {splitVertexMap G a} = {a} := by
    unfold splitPreimage
    simp only [mem_singleton]
    rw [split_fiber_of_nonisolate G _ h,← split_center_of_not_isolated G a h]
  simpa only [heq] using split_full_preimage_cut_count G {splitVertexMap G a}

private def splitCoverEnd (G : Instance) (special : SplitIsolate G → Fin G.m)
    (v : Fin G.n) (e : Fin G.m) (swap : Bool) : SplitEnd G v :=
  if h : IsolatedVertex G v then
    if (if e = special ⟨v,h⟩ then !swap else swap) then ⟨.inr ⟨v,h⟩,rfl⟩ else ⟨.inl v,rfl⟩
  else ⟨.inl v,rfl⟩

private def splitCoverLabel (G : Instance) (special : SplitIsolate G → Fin G.m)
    (swaps : Fin G.n → Bool) (e : Fin G.m) : Fin (splitInstance G).m :=
  splitPaidIndex G ⟨e,splitCoverEnd G special (G.link e).1 e (swaps (G.link e).1),
    splitCoverEnd G special (G.link e).2 e (swaps (G.link e).2)⟩

private theorem splitCoverLabel_projects (G : Instance) (special : SplitIsolate G → Fin G.m)
    (swaps : Fin G.n → Bool) (e : Fin G.m) :
    splitLabelMap G (splitCoverLabel G special swaps e) = e := by
  simp [splitCoverLabel,splitLabelMap]

private def splitCoverEmbedding (G : Instance) (special : SplitIsolate G → Fin G.m)
    (swaps : Fin G.n → Bool) : Fin G.m ↪ Fin (splitInstance G).m :=
  ⟨splitCoverLabel G special swaps,
    fun e f h => by rw [← splitCoverLabel_projects G special swaps e,h,splitCoverLabel_projects]⟩

private def splitAssignedCover (G : Instance) (J : Purchase G) (special : SplitIsolate G → Fin G.m)
    (swaps : Fin G.n → Bool) : Purchase (splitInstance G) :=
  J.map (splitCoverEmbedding G special swaps)

private theorem mem_splitAssignedCover (G : Instance) (J : Purchase G)
    (special : SplitIsolate G → Fin G.m) (swaps : Fin G.n → Bool) (i : Fin (splitInstance G).m) :
    i ∈ splitAssignedCover G J special swaps ↔
      splitLabelMap G i ∈ J ∧ splitCoverLabel G special swaps (splitLabelMap G i) = i := by
  constructor
  · intro hi
    obtain ⟨e,he,rfl⟩ := mem_map.mp hi
    change splitLabelMap G (splitCoverLabel G special swaps e) ∈ J ∧
      splitCoverLabel G special swaps (splitLabelMap G (splitCoverLabel G special swaps e)) =
        splitCoverLabel G special swaps e
    rw [splitCoverLabel_projects]
    exact ⟨he,rfl⟩
  · rintro ⟨hi,he⟩
    exact mem_map.mpr ⟨splitLabelMap G i,hi,he⟩

private theorem isolate_terminal_cover_degree (G : Instance) (J : Purchase G)
    (hJ : G.TerminalCover J) (w : SplitIsolate G) :
    2 ≤ (J ∩ G.cutLinks {w.1}).card := by
  have h := hJ w.1
  simpa [Instance.terminalDemand,show (G.cutFree {w.1}).card = 0 from w.2] using h

private def splitDistinguishedLabel (G : Instance) (J : Purchase G) (hJ : G.TerminalCover J)
    (w : SplitIsolate G) : Fin G.m :=
  Classical.choose (card_pos.mp (by have := isolate_terminal_cover_degree G J hJ w; omega) :
    ∃ e, e ∈ J ∩ G.cutLinks {w.1})

private theorem splitDistinguishedLabel_mem (G : Instance) (J : Purchase G) (hJ : G.TerminalCover J)
    (w : SplitIsolate G) : splitDistinguishedLabel G J hJ w ∈ J ∩ G.cutLinks {w.1} :=
  Classical.choose_spec _

private theorem split_assigned_cover_is_cover (G : Instance) (J : Purchase G)
    (hJ : G.TerminalCover J) (swaps : Fin G.n → Bool) :
    (splitInstance G).TerminalCover (splitAssignedCover G J (splitDistinguishedLabel G J hJ) swaps) := by
  classical
  let H := splitInstance G
  let π := splitVertexMap G
  let V := splitVertexIndex G
  let L := splitPaidIndex G
  let special := splitDistinguishedLabel G J hJ
  let liftEnd (v : Fin G.n) (e : Fin G.m) := splitCoverEnd G special v e (swaps v)
  let liftLabel := splitCoverLabel G special swaps
  let K := splitAssignedCover G J special swaps
  have hend (v : Fin G.n) (e : Fin G.m) (he : e ∈ G.cutLinks {v}) :
      V (liftEnd v e).1 ∈ H.linkEnds (liftLabel e) := by
    let t : SplitPaidLabel G := ⟨e,liftEnd (G.link e).1 e,liftEnd (G.link e).2 e⟩
    have heq : H.link (liftLabel e) = (V (liftEnd (G.link e).1 e).1,V (liftEnd (G.link e).2 e).1) := by
      change splitPaidEnds G (L.symm (L t)) = _
      rw [L.symm_apply_apply]
      rfl
    rw [Instance.linkEnds,heq]
    have h := (cutLinks_singleton_mem G v e).mp he
    simp only [Instance.linkEnds,mem_insert,mem_singleton] at h
    rcases h with h | h
    · subst v
      exact mem_insert_self _ _
    · subst v
      exact mem_insert_of_mem (mem_singleton_self _)
  change H.TerminalCover K
  intro a
  by_cases hzero : H.terminalDemand a = 0
  · rw [hzero]
    exact Nat.zero_le _
  have hdem : H.terminalDemand a ≤ 1 := by
    have hpos : 0 < (H.cutFree {a}).card := split_free_degree_pos G a
    unfold Instance.terminalDemand
    omega
  let v := π a
  suffices ∃ e ∈ J ∩ G.cutLinks {v}, V (liftEnd v e).1 = a by
    obtain ⟨e,he,hLift⟩ := this
    have heK : liftLabel e ∈ K := mem_map.mpr ⟨e,(mem_inter.mp he).1,rfl⟩
    have hcut := (cutLinks_singleton_mem H a (liftLabel e)).mpr (hLift ▸ hend v e (mem_inter.mp he).2)
    exact hdem.trans (card_pos.mpr ⟨liftLabel e,mem_inter.mpr ⟨heK,hcut⟩⟩)
  by_cases hI : IsolatedVertex G v
  · let w : SplitIsolate G := ⟨v,hI⟩
    have hA : a ∈ univ.filter (fun u => π u = v) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    rw [show univ.filter (fun u => π u = v) = {splitCenter G v,splitClone G w} from
      split_fiber_of_isolate G v hI] at hA
    obtain ⟨e,he,hne⟩ : ∃ e ∈ J ∩ G.cutLinks {v}, e ≠ special w := by
      have hpos : 2 ≤ (J ∩ G.cutLinks {v}).card := isolate_terminal_cover_degree G J hJ w
      by_contra! h
      have hsub : J ∩ G.cutLinks {v} ⊆ {special w} := fun e he => mem_singleton.mpr (h e he)
      have hh := card_le_card hsub
      rw [card_singleton] at hh
      omega
    have hs : special w ∈ J ∩ G.cutLinks {v} := splitDistinguishedLabel_mem G J hJ w
    have hn : e ≠ special ⟨v,hI⟩ := hne
    rcases mem_insert.mp hA with hCenter | hClone
    · rw [hCenter]
      cases h : swaps v
      · exact ⟨e,he,by simp [liftEnd,splitCoverEnd,hI,hn,h,V,splitCenter]⟩
      · exact ⟨special w,hs,by simp [liftEnd,splitCoverEnd,hI,h,w,V,splitCenter]⟩
    · rw [mem_singleton.mp hClone]
      cases h : swaps v
      · exact ⟨special w,hs,by simp [liftEnd,splitCoverEnd,hI,h,w,V,splitClone]⟩
      · exact ⟨e,he,by simp [liftEnd,splitCoverEnd,hI,hn,h,V,splitClone,w]⟩
  · have hdegree := split_nonisolated_degree G a hI
    have hDemand : G.terminalDemand v = H.terminalDemand a := by
      unfold Instance.terminalDemand
      rw [hdegree]
    have hJpos : 0 < (J ∩ G.cutLinks {v}).card := by
      have h := hJ v
      omega
    obtain ⟨e,he⟩ := card_pos.mp hJpos
    refine ⟨e,he,?_⟩
    simp only [liftEnd,splitCoverEnd,dite_eq_right hI]
    exact (split_center_of_not_isolated G a hI).symm

private theorem terminalCover_lifts_to_split (G : Instance) (J : Purchase G)
    (hJ : G.TerminalCover J) :
    ∃ K : Purchase (splitInstance G), (splitInstance G).TerminalCover K ∧
      K.image (splitLabelMap G) = J ∧ K.card = J.card := by
  let special := splitDistinguishedLabel G J hJ
  let swaps : Fin G.n → Bool := fun _ => false
  let K := splitAssignedCover G J special swaps
  refine ⟨K,split_assigned_cover_is_cover G J hJ swaps,?_,card_map _⟩
  ext e
  simp only [K,splitAssignedCover,mem_image,mem_map]
  constructor
  · rintro ⟨i,⟨f,hf,rfl⟩,he⟩
    change splitLabelMap G (splitCoverLabel G special swaps f) = e at he
    rw [splitCoverLabel_projects] at he
    exact he ▸ hf
  · intro he
    exact ⟨splitCoverLabel G special swaps e,⟨e,he,rfl⟩,splitCoverLabel_projects G special swaps e⟩

/-- Isolate splitting preserves ordinary cut feasibility and component count.
Original terminal covers lift one label at a time. Duplicate copies fund the
bridge repairs needed when projecting an augmentation. -/
theorem isolate_split_preserves_base_and_projection (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) :
    ∃ (H : Instance) (π : Fin H.n → Fin G.n) (ρ : Fin H.m → Fin G.m),
      IsolateSplit G H π ρ ∧ H.BaseFeasible (splitPoint G H ρ x) ∧
      H.components.card = G.components.card ∧ (∀ C ∈ H.components, 2 ≤ C.card) ∧
      (∀ J : Purchase G, G.TerminalCover J →
        ∃ K : Purchase H, H.TerminalCover K ∧ K.image ρ = J ∧ K.card = J.card) ∧
      (∀ J : Purchase H, H.Augments J → ∃ A : Purchase G, G.RepairsProjection H ρ J A) := by
  exact ⟨splitInstance G,splitVertexMap G,splitLabelMap G,constructed_isolateSplit G,
    split_baseFeasible G x hx,split_components_card G,split_components_size G,terminalCover_lifts_to_split G,
    fun J hJ => projection_repair_of_full_preimage_cuts G _ _ _ (splitVertexMap_onto G)
      (split_full_preimage_cut_count G) (split_projects_link G) (baseFeasible_augments_univ G x hx) J hJ⟩

private theorem splitCoverEnd_bit_count (G : Instance) (special : SplitIsolate G → Fin G.m)
    (v : Fin G.n) (e : Fin G.m) (z : SplitEnd G v) :
    (univ.filter (fun b => splitCoverEnd G special v e b = z)).card *
      Fintype.card (SplitEnd G v) = 2 := by
  classical
  let a : SplitEnd G v := ⟨.inl v,rfl⟩
  have hcases : z = a ∨ ∃ w : SplitIsolate G, ∃ h : w.1 = v, z = ⟨.inr w,h⟩ := by
    obtain ⟨t,ht⟩ := z
    rcases t with u | w
    · left
      apply Subtype.ext
      exact congrArg Sum.inl ht
    · exact Or.inr ⟨w,ht,rfl⟩
  by_cases hv : IsolatedVertex G v
  · let c : SplitEnd G v := ⟨.inr ⟨v,hv⟩,rfl⟩
    have hn : (⟨.inl v,rfl⟩ : SplitEnd G v) ≠ ⟨.inr ⟨v,hv⟩,rfl⟩ :=
      fun h => Sum.inl_ne_inr (congrArg Subtype.val h)
    have hz : z = a ∨ z = c := by
      rcases hcases with h | ⟨w,hw,hz⟩
      · exact Or.inl h
      · right
        rw [hz]
        apply Subtype.ext
        exact congrArg Sum.inr (Subtype.ext hw)
    let P := univ.filter (fun b => splitCoverEnd G special v e b = z)
    have hc : Fintype.card (SplitEnd G v) = 2 := by
      rw [split_end_card,ite_eq_left (show (G.cutFree {v}).card = 0 from hv)]
    have hP : P.card = 1 := by
      apply card_eq_one.mpr
      let b : Bool := decide (e = special ⟨v,hv⟩) != decide (z = c)
      refine ⟨b,?_⟩
      ext k
      cases k <;> rcases hz with rfl | rfl <;>
        by_cases he : e = special ⟨v,hv⟩ <;>
        simp [P,b,splitCoverEnd,hv,he,a,c,hn,Ne.symm hn]
    change P.card * _ = _
    rw [hP,hc,one_mul]
  · have hz : z = a := by
      rcases hcases with h | ⟨w,hw,_⟩
      · exact h
      · exact (hv (hw ▸ w.2)).elim
    have hc : Fintype.card (SplitEnd G v) = 1 := by
      rw [split_end_card,ite_eq_right (show (G.cutFree {v}).card ≠ 0 from hv)]
    simp [hc,splitCoverEnd,hv,hz,a]

private theorem two_bit_choices_count {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (a b : α) (hab : a ≠ b) (f : Bool → β) (g : Bool → γ) (p : β) (q : γ)
    (hf : (univ.filter (fun t => f t = p)).card * Fintype.card β = 2)
    (hg : (univ.filter (fun t => g t = q)).card * Fintype.card γ = 2) :
    (univ.filter (fun s : α → Bool => f (s a) = p ∧ g (s b) = q)).card *
      (Fintype.card β * Fintype.card γ) = Fintype.card (α → Bool) := by
  classical
  let A := univ.filter (fun t => f t = p)
  let B := univ.filter (fun t => g t = q)
  let S (u : α) : Finset Bool := if u = a then A else if u = b then B else univ
  have hS : (univ.filter (fun s : α → Bool => f (s a) = p ∧ g (s b) = q)) = Fintype.piFinset S := by
    ext s
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · rintro ⟨ha,hb⟩ u
      by_cases h : u = a
      · subst u
        simp [S,A,ha]
      · by_cases h' : u = b
        · subst u
          simp [S,B,h,hb]
        · simp [S,h,h']
    · intro hs
      exact ⟨by simpa [S,A] using hs a,by simpa [S,B,hab.symm] using hs b⟩
  let scale (u : α) := (if u = a then Fintype.card β else 1) * (if u = b then Fintype.card γ else 1)
  have hScale : (∏ u, scale u) = Fintype.card β * Fintype.card γ := by
    simp only [scale,prod_mul_distrib,Finset.prod_ite_eq',mem_univ,ite_true]
  have hp (u : α) : (S u).card * scale u = 2 := by
    by_cases h : u = a
    · subst u
      simpa [S,A,scale,hab] using hf
    · by_cases h' : u = b
      · subst u
        simpa [S,B,scale,h] using hg
      · simp [S,scale,h,h']
  rw [hS,Fintype.card_piFinset,← hScale,← prod_mul_distrib]
  simp [hp,prod_const]

private theorem splitCoverLabel_count (G : Instance) (special : SplitIsolate G → Fin G.m)
    (i : Fin (splitInstance G).m) :
    ((univ.filter (fun swaps : Fin G.n → Bool =>
      splitCoverLabel G special swaps (splitLabelMap G i) = i)).card : ℕ) *
      (splitLabelFiber G (splitLabelMap G i)).card = Fintype.card (Fin G.n → Bool) := by
  classical
  let L := splitPaidIndex G
  let j := L.symm i
  let e := j.1
  have he : splitLabelMap G i = e := rfl
  have hi : L j = i := L.apply_symm_apply i
  have hEq (swaps : Fin G.n → Bool) : splitCoverLabel G special swaps e = i ↔
      splitCoverEnd G special (G.link e).1 e (swaps (G.link e).1) = j.2.1 ∧
      splitCoverEnd G special (G.link e).2 e (swaps (G.link e).2) = j.2.2 := by
    change L ⟨e,splitCoverEnd G special (G.link e).1 e (swaps (G.link e).1),
      splitCoverEnd G special (G.link e).2 e (swaps (G.link e).2)⟩ = i ↔ _
    conv_lhs => rw [← hi,L.injective.eq_iff]
    have h (k : SplitPaidLabel G) :
        (⟨k.1,splitCoverEnd G special (G.link k.1).1 k.1 (swaps (G.link k.1).1),
          splitCoverEnd G special (G.link k.1).2 k.1 (swaps (G.link k.1).2)⟩ : SplitPaidLabel G) = k ↔
        splitCoverEnd G special (G.link k.1).1 k.1 (swaps (G.link k.1).1) = k.2.1 ∧
        splitCoverEnd G special (G.link k.1).2 k.1 (swaps (G.link k.1).2) = k.2.2 := by
      cases k
      simp [heq_eq_eq,Prod.ext_iff]
    exact h j
  rw [he,split_label_fiber_card]
  have hfilter : (univ.filter (fun swaps : Fin G.n → Bool => splitCoverLabel G special swaps e = i)) =
      univ.filter (fun swaps : Fin G.n → Bool =>
        splitCoverEnd G special (G.link e).1 e (swaps (G.link e).1) = j.2.1 ∧
        splitCoverEnd G special (G.link e).2 e (swaps (G.link e).2) = j.2.2) := by
    ext swaps
    simp only [mem_filter,mem_univ,true_and,hEq]
  rw [hfilter]
  apply two_bit_choices_count (G.link e).1 (G.link e).2 (G.link_loopless e)
    (splitCoverEnd G special (G.link e).1 e) (splitCoverEnd G special (G.link e).2 e)
    j.2.1 j.2.2
  · convert splitCoverEnd_bit_count G special (G.link e).1 e j.2.1 using 1
  · convert splitCoverEnd_bit_count G special (G.link e).2 e j.2.2 using 1

private theorem exists_minimal_terminal_subcover (G : Instance) (J : Purchase G)
    (hJ : G.TerminalCover J) : ∃ K ⊆ J, G.MinimalTerminalCover K := by
  classical
  let A := J.powerset.filter G.TerminalCover
  have hA : A.Nonempty := ⟨J,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hJ⟩⟩
  obtain ⟨K,hK,hmin⟩ := exists_min_image A card hA
  obtain ⟨hsub,hcover⟩ := mem_filter.mp hK
  refine ⟨K,mem_powerset.mp hsub,hcover,?_⟩
  intro T hT hTcover
  have ht : T ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (hT.trans (mem_powerset.mp hsub)),hTcover⟩
  rw [eq_of_subset_of_card_le hT (hmin T ht)]

private def coverMixtureOfOutcomes (G : Instance) {ι : Type*} {K : Type} [Fintype ι]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : ι → Purchase G) (w : ι → K) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    CoverMixture G K where
  atoms := univ.image A
  weight J := ∑ i ∈ univ.filter (fun i => A i = J), w i
  nonneg _ _ := sum_nonneg fun i _ => hw i
  total := (sum_fiberwise_of_maps_to (fun _i hi => mem_image_of_mem A hi) w).trans ht

private theorem coverMixtureOfOutcomes_marginal (G : Instance) {ι : Type*} {K : Type} [Fintype ι]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : ι → Purchase G) (w : ι → K) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (e : Fin G.m) : (coverMixtureOfOutcomes G A w hw ht).marginal e =
      ∑ i ∈ univ.filter (fun i => e ∈ A i), w i := by
  let S := univ.filter (fun i => e ∈ A i)
  let T := (univ.image A).filter (fun J => e ∈ J)
  have hm : ∀ i ∈ S, A i ∈ T := fun i h => mem_filter.mpr ⟨mem_image_of_mem A (mem_univ _),
    (mem_filter.mp h).2⟩
  unfold CoverMixture.marginal coverMixtureOfOutcomes
  rw [← sum_fiberwise_of_maps_to hm w]
  refine sum_congr rfl (fun J hJ => ?_)
  have hF : univ.filter (fun i => A i = J) = S.filter (fun i => A i = J) := by
    ext i
    simp only [S,mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨h.symm ▸ (mem_filter.mp hJ).2,h⟩,And.right⟩
  change (∑ i ∈ univ.filter (fun i => A i = J), w i) = _
  rw [hF]

private theorem minimalCoverMixtureOfOutcomes (G : Instance) {ι : Type*} {K : Type} [Fintype ι]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : ι → Purchase G) (hA : ∀ i, G.TerminalCover (A i))
    (w : ι → K) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    ∃ ν : CoverMixture G K, (∀ J ∈ ν.atoms, G.MinimalTerminalCover J) ∧
      ∀ e, ν.marginal e ≤ (coverMixtureOfOutcomes G A w hw ht).marginal e := by
  classical
  let B (i : ι) := Classical.choose (exists_minimal_terminal_subcover G (A i) (hA i))
  have hB (i : ι) : B i ⊆ A i ∧ G.MinimalTerminalCover (B i) :=
    Classical.choose_spec (exists_minimal_terminal_subcover G (A i) (hA i))
  refine ⟨coverMixtureOfOutcomes G B w hw ht,?_,?_⟩
  · intro J hJ
    obtain ⟨i,_,rfl⟩ := mem_image.mp hJ
    exact (hB i).2
  · intro e
    have hsub : univ.filter (fun i => e ∈ B i) ⊆ univ.filter (fun i => e ∈ A i) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(hB i).1 (mem_filter.mp hi).2⟩
    rw [coverMixtureOfOutcomes_marginal,coverMixtureOfOutcomes_marginal]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw i)

/-- Uniform clone assignments preserve terminal coverage and split each
original cover marginal equally among its label copies. -/
private theorem split_terminal_mixture_of_original (G : Instance) (μ : CoverMixture G)
    (hcover : ∀ J ∈ μ.atoms, G.TerminalCover J) :
    ∃ ν : CoverMixture (splitInstance G),
      (∀ J ∈ ν.atoms, (splitInstance G).TerminalCover J) ∧
      ∀ i, ν.marginal i = splitPoint G (splitInstance G) (splitLabelMap G) μ.marginal i := by
  classical
  let H := splitInstance G
  let ρ := splitLabelMap G
  let Bits := Fin G.n → Bool
  let Outcomes := (↑μ.atoms : Type) × Bits
  let N : ℚ := Fintype.card Bits
  have hN : 0 < N := by
    change (0 : ℚ) < Fintype.card Bits
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨fun _ => false⟩ : 0 < Fintype.card Bits)
  let w (o : Outcomes) := μ.weight o.1.1 / N
  let A (o : Outcomes) := splitAssignedCover G o.1.1 (splitDistinguishedLabel G _ (hcover _ o.1.2)) o.2
  have hw (o : Outcomes) : 0 ≤ w o := div_nonneg (μ.nonneg _ o.1.2) hN.le
  have hrows (J : (↑μ.atoms : Type)) : (∑ b : Bits, w (J,b)) = μ.weight J.1 := by
    change (∑ _ : Bits, μ.weight J.1 / N) = _
    rw [sum_const,nsmul_eq_mul,card_univ]
    change N * (μ.weight J.1 / N) = _
    rw [mul_comm,div_mul_cancel₀ _ hN.ne']
  have htot : ∑ o, w o = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hrows]
    rw [sum_coe_sort]
    exact μ.total
  refine ⟨coverMixtureOfOutcomes H A w hw htot,?_,?_⟩
  · intro J hJ
    obtain ⟨o,_,rfl⟩ := mem_image.mp hJ
    exact split_assigned_cover_is_cover G _ (hcover _ o.1.2) o.2
  intro i
  have hD : (0 : ℚ) < (splitLabelFiber G (ρ i)).card := by
    exact_mod_cast split_label_fiber_pos G (ρ i)
  rw [coverMixtureOfOutcomes_marginal H A w hw htot]
  have hEq (J : (↑μ.atoms : Type)) : (∑ b : Bits, if i ∈ A (J,b) then w (J,b) else 0) =
      if ρ i ∈ J.1 then μ.weight J.1 / (splitLabelFiber G (ρ i)).card else 0 := by
    let S := splitDistinguishedLabel G J.1 (hcover _ J.2)
    have hmem (b : Bits) : i ∈ A (J,b) ↔ ρ i ∈ J.1 ∧ splitCoverLabel G S b (ρ i) = i :=
      mem_splitAssignedCover G J.1 S b i
    by_cases he : ρ i ∈ J.1
    · have hc := splitCoverLabel_count G S i
      have hqc : ((univ.filter (fun b : Bits => splitCoverLabel G S b (ρ i) = i)).card : ℚ) *
          (splitLabelFiber G (ρ i)).card = N := by
        change _ = (Fintype.card (Fin G.n → Bool) : ℚ)
        exact_mod_cast hc
      simp only [hmem,he,true_and,ite_true]
      change (∑ b : Bits, if splitCoverLabel G S b (ρ i) = i then μ.weight J.1 / N else 0) = _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      rw [← mul_div_assoc]
      apply (div_eq_div_iff hN.ne' hD.ne').2
      rw [← hqc]
      ring
    · simp [hmem,he]
  rw [sum_filter,Fintype.sum_prod_type]
  simp only [hEq]
  rw [sum_coe_sort μ.atoms (fun J : Purchase G =>
    if ρ i ∈ J then μ.weight J / (splitLabelFiber G (ρ i)).card else 0)]
  have hsum : (∑ J ∈ μ.atoms, if ρ i ∈ J then μ.weight J / (splitLabelFiber G (ρ i)).card else 0) =
      μ.marginal (ρ i) / (splitLabelFiber G (ρ i)).card := by
    rw [← sum_filter]
    simp only [CoverMixture.marginal,div_eq_mul_inv,sum_mul]
  exact hsum

/-- The uniform clone assignments split each original marginal equally among
its label copies. Trimming the sampled covers can only reduce the marginals. -/
private theorem split_minimal_mixture_of_original (G : Instance) (x : Point G)
    (μ : CoverMixture G) (hcover : ∀ J ∈ μ.atoms, G.TerminalCover J)
    (hmarginal : ∀ e, μ.marginal e ≤ x e) :
    ∃ ν : CoverMixture (splitInstance G),
      (∀ J ∈ ν.atoms, (splitInstance G).MinimalTerminalCover J) ∧
      ∀ i, ν.marginal i ≤ splitPoint G (splitInstance G) (splitLabelMap G) x i := by
  classical
  let H := splitInstance G
  let ρ := splitLabelMap G
  obtain ⟨ν,hν,hMarginal⟩ := split_terminal_mixture_of_original G μ hcover
  let A (i : ν.atoms) : Purchase H := i.val
  let w (i : ν.atoms) : ℚ := ν.weight i.val
  have hw (i : ν.atoms) : 0 ≤ w i := ν.nonneg i.val i.property
  have ht : ∑ i, w i = 1 := by
    unfold w
    rw [sum_coe_sort]
    exact ν.total
  obtain ⟨η,hη,hTrim⟩ := minimalCoverMixtureOfOutcomes H A (fun i => hν i.val i.property) w hw ht
  refine ⟨η,hη,?_⟩
  intro i
  refine (hTrim i).trans ?_
  have hEq : (coverMixtureOfOutcomes H A w hw ht).marginal i = ν.marginal i := by
    rw [coverMixtureOfOutcomes_marginal,sum_filter]
    simp only [A,w]
    rw [sum_coe_sort (ν.atoms) (fun J : Purchase H => if i ∈ J then ν.weight J else 0),← sum_filter]
    rfl
  rw [hEq,hMarginal i]
  have hD : (0 : ℚ) < (splitLabelFiber G (ρ i)).card := by
    exact_mod_cast split_label_fiber_pos G (ρ i)
  exact div_le_div_of_nonneg_right (hmarginal (ρ i)) hD.le

private theorem point_sum_apply (G : Instance) {ι K : Type*} [Fintype ι] [AddCommMonoid K]
    (a : ι → Fin G.m → K) (e : Fin G.m) : (∑ i, a i) e = ∑ i, a i e :=
  map_sum (Pi.evalAddMonoidHom (fun _ : Fin G.m => K) e) a univ

private def incidenceOver (G : Instance) (K : Type*) [Zero K] [One K]
    (A : Purchase G) (e : Fin G.m) : K := if e ∈ A then 1 else 0

private theorem incidenceOver_rat (G : Instance) (A : Purchase G) :
    incidenceOver G ℚ A = G.incidence A := rfl

/-- Carathéodory's theorem compresses a rational mixture without changing any
label marginal or adding any new purchases. -/
private theorem cover_mixture_compression_over {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : Instance) (μ : CoverMixture G K) :
    ∃ ν : CoverMixture G K, ν.atoms.card ≤ G.m + 1 ∧ ν.atoms ⊆ μ.atoms ∧
      ∀ i, ν.marginal i = μ.marginal i := by
  classical
  let S : Set (Fin G.m → K) := {y | ∃ J ∈ μ.atoms, incidenceOver G K J = y}
  have hmean : (∑ J : (↑μ.atoms : Type), μ.weight J.1 • incidenceOver G K J.1) = μ.marginal := by
    ext e
    rw [point_sum_apply G]
    change (∑ J : (↑μ.atoms : Type), μ.weight J.1 *
      (if e ∈ J.1 then (1 : K) else 0)) = _
    simp only [mul_ite,mul_one,mul_zero]
    rw [sum_coe_sort μ.atoms (fun J : Purchase G => if e ∈ J then μ.weight J else 0),← sum_filter]
    rfl
  have hm : μ.marginal ∈ convexHull K S := by
    apply mem_convexHull_of_exists_fintype (fun J : (↑μ.atoms : Type) => μ.weight J.1)
      (fun J => incidenceOver G K J.1) (fun J => μ.nonneg _ J.2)
    · rw [sum_coe_sort]
      exact μ.total
    · exact fun J => ⟨J.1,J.2,rfl⟩
    · exact hmean
  obtain ⟨ι,inst,z,w,hz,hi,hw,ht,hvalue⟩ := eq_pos_convex_span_of_mem_convexHull hm
  let A (i : ι) : Purchase G := Classical.choose (hz (Set.mem_range_self i))
  have hA (i : ι) : A i ∈ μ.atoms ∧ incidenceOver G K (A i) = z i :=
    Classical.choose_spec (hz (Set.mem_range_self i))
  let ν := coverMixtureOfOutcomes G A w (fun i => (hw i).le) ht
  refine ⟨ν,?_,?_,?_⟩
  · have hn : Fintype.card ι ≤ G.m + 1 := by
      have hh := hi.card_le_finrank_succ
      have hdim : Module.finrank K (vectorSpan K (Set.range z)) ≤ Module.finrank K (Fin G.m → K) :=
        Submodule.finrank_le _
      exact hh.trans (by simpa [Module.finrank_pi] using Nat.add_le_add_right hdim 1)
    exact card_image_le.trans ((card_univ (α := ι)).le.trans hn)
  · intro J hJ
    obtain ⟨i,_,rfl⟩ := mem_image.mp hJ
    exact (hA i).1
  · intro e
    have hv := congrArg (fun p : Fin G.m → K => p e) hvalue
    change (∑ i, w i • z i) e = μ.marginal e at hv
    rw [point_sum_apply G] at hv
    simp only [← (hA _).2] at hv
    change (∑ i, w i * (if e ∈ A i then (1 : K) else 0)) = μ.marginal e at hv
    simp only [mul_ite,mul_one,mul_zero] at hv
    rw [coverMixtureOfOutcomes_marginal G A w,sum_filter]
    exact hv

theorem cover_mixture_compression (G : Instance) (μ : CoverMixture G) :
    ∃ ν : CoverMixture G, ν.atoms.card ≤ G.m + 1 ∧ ν.atoms ⊆ μ.atoms ∧
      ∀ i, ν.marginal i = μ.marginal i :=
  cover_mixture_compression_over G μ

/-- The split instance and its bounded minimal-cover mixture follow from any
dominated terminal-cover mixture of the original guide. -/
theorem isolate_split_and_projection_from_cover_mixture (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (μ : CoverMixture G)
    (hcover : ∀ J ∈ μ.atoms, G.TerminalCover J) (hmarginal : ∀ e, μ.marginal e ≤ x e) :
    ∃ (H : Instance) (π : Fin H.n → Fin G.n) (ρ : Fin H.m → Fin G.m),
      IsolateSplit G H π ρ ∧ H.BaseFeasible (splitPoint G H ρ x) ∧
      H.components.card = G.components.card ∧ (∀ C ∈ H.components, 2 ≤ C.card) ∧
      (∃ ν : CoverMixture H, ν.atoms.card ≤ H.m + 1 ∧
        (∀ J ∈ ν.atoms, H.MinimalTerminalCover J) ∧
        ∀ e, ν.marginal e ≤ splitPoint G H ρ x e) ∧
      (∀ J : Purchase H, H.Augments J → ∃ A : Purchase G, G.RepairsProjection H ρ J A) := by
  let H := splitInstance G
  obtain ⟨η,hη,hηm⟩ := split_minimal_mixture_of_original G x μ hcover hmarginal
  obtain ⟨ν,hn,hsub,heq⟩ := cover_mixture_compression H η
  refine ⟨H,splitVertexMap G,splitLabelMap G,constructed_isolateSplit G,
    split_baseFeasible G x hx,split_components_card G,split_components_size G,
    ⟨ν,hn,fun J hJ => hη J (hsub hJ),fun e => (heq e).trans_le (hηm e)⟩,?_⟩
  intro J hJ
  exact projection_repair_of_full_preimage_cuts G H _ _ (splitVertexMap_onto G)
    (split_full_preimage_cut_count G) (split_projects_link G) (baseFeasible_augments_univ G x hx) J hJ

/-- Given the degree-bounded incidence hull on the complement coordinates,
complementing its atoms yields the exact and dominated cover decompositions. -/
private theorem terminal_cover_decompositions_from_hull_over {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : Instance) (x : Fin G.m → K) (hx : ∀ i, G.validIndex i → (G.baseRow i).Holds x)
    (hHull : (fun e => 1 - x e) ∈ convexHull K {y : Fin G.m → K |
      ∃ M : Purchase G, (∀ v, (M ∩ G.cutLinks {v}).card ≤
        (G.cutLinks {v}).card - G.terminalDemand v) ∧ incidenceOver G K M = y}) :
    (∃ μ : CoverMixture G K, μ.atoms.card ≤ G.m + 1 ∧
      (∀ J ∈ μ.atoms, G.TerminalCover J) ∧ ∀ e, μ.marginal e = x e) ∧
    (∃ ν : CoverMixture G K, ν.atoms.card ≤ G.m + 1 ∧
      (∀ J ∈ ν.atoms, G.MinimalTerminalCover J) ∧ ∀ e, ν.marginal e ≤ x e) := by
  classical
  obtain ⟨ι,inst,w,z,hw,ht,hz,hm⟩ := mem_convexHull_iff_exists_fintype.mp hHull
  let M (i : ι) := Classical.choose (hz i)
  have hM (i : ι) := Classical.choose_spec (hz i)
  let A (i : ι) : Purchase G := univ \ M i
  have hcover (i : ι) : G.TerminalCover (A i) := by
    intro v
    let D := G.cutLinks {v}
    have hl := terminalDemand_le_sum_over G x hx v
    have hr : (∑ e ∈ D, x e) ≤ (D.card : K) := by
      simpa only [sum_const,nsmul_eq_mul,mul_one] using
        (sum_le_sum (fun j (_ : j ∈ D) => (base_boxes_over G x hx j).2))
    have hp : G.terminalDemand v ≤ D.card := by exact_mod_cast hl.trans hr
    have hc := (hM i).1 v
    change (M i ∩ D).card ≤ D.card - G.terminalDemand v at hc
    have hpart : D \ M i = A i ∩ D := by
      ext j
      simp [A,and_comm]
    have he := card_sdiff_add_card_inter D (M i)
    rw [hpart,inter_comm D (M i)] at he
    change G.terminalDemand v ≤ (A i ∩ D).card
    omega
  let μ := coverMixtureOfOutcomes G A w hw ht
  have hμ (e : Fin G.m) : μ.marginal e = x e := by
    rw [coverMixtureOfOutcomes_marginal, sum_filter]
    have heq := congrArg (fun y : Fin G.m → K => y e) hm
    change (∑ i, w i • z i) e = 1 - x e at heq
    rw [point_sum_apply G] at heq
    have hsum : (∑ i, ((if e ∈ A i then w i else 0) + (w i • z i) e)) = ∑ i, w i := by
      apply sum_congr rfl
      intro i _
      rw [← (hM i).2]
      change (if e ∈ A i then w i else 0) + w i * (if e ∈ M i then 1 else 0) = _
      by_cases he : e ∈ M i <;> simp [A,he]
    rw [sum_add_distrib,heq,ht] at hsum
    linarith
  obtain ⟨μ',hμsize,hμsub,hμeq⟩ := cover_mixture_compression_over G μ
  obtain ⟨ν,hν,hνm⟩ := minimalCoverMixtureOfOutcomes G A hcover w hw ht
  obtain ⟨ν',hνsize,hνsub,hνeq⟩ := cover_mixture_compression_over G ν
  refine ⟨⟨μ',hμsize,?_,fun e => (hμeq e).trans (hμ e)⟩,
    ⟨ν',hνsize,fun J hJ => hν J (hνsub hJ),fun e => (hνeq e).trans_le ((hνm e).trans_eq (hμ e))⟩⟩
  intro J hJ
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hμsub hJ)
  exact hcover i
theorem terminal_cover_decompositions_from_b_matching_hull (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x)
    (hHull : (fun e => 1 - x e) ∈ convexHull ℚ {y : Point G |
      ∃ M : Purchase G, (∀ v, (M ∩ G.cutLinks {v}).card ≤
        (G.cutLinks {v}).card - G.terminalDemand v) ∧ G.incidence M = y}) :
    (∃ μ : CoverMixture G, μ.atoms.card ≤ G.m + 1 ∧
      (∀ J ∈ μ.atoms, G.TerminalCover J) ∧ ∀ e, μ.marginal e = x e) ∧
    (∃ ν : CoverMixture G, ν.atoms.card ≤ G.m + 1 ∧
      (∀ J ∈ ν.atoms, G.MinimalTerminalCover J) ∧ ∀ e, ν.marginal e ≤ x e) :=
  terminal_cover_decompositions_from_hull_over G x hx
    (by simpa only [incidenceOver_rat] using hHull)


end

end BoundedWeights.ExactLP
