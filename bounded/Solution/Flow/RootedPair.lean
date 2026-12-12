module

public import Solution.Flow.EnteringArcs

/-! Rooted cuts of capacity two suffice to extend two arc-disjoint partial trees.

Adapted from forest-augmentation, revision ff10561.
-/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

open Classical in
@[expose] noncomputable def missedTree (G : Graph) (R U : Shore G) : ℕ :=
  if Disjoint R U then 1 else 0

private theorem missedTree_antitone (G : Graph) (R S U : Shore G) (h : R ⊆ S) :
    missedTree G S U ≤ missedTree G R U := by
  classical
  by_cases hd : Disjoint S U
  · simp [missedTree,hd,hd.mono_left h]
  · simp [missedTree,hd]

private theorem missedTree_supermodular (G : Graph) (R U W : Shore G) :
    missedTree G R U + missedTree G R W ≤
      missedTree G R (U ∩ W) + missedTree G R (U ∪ W) := by
  classical
  by_cases hu : Disjoint R U <;> by_cases hw : Disjoint R W
  · simp [missedTree,hu,hw,hu.mono_right inter_subset_left]
  · simp [missedTree,hu,hw,hu.mono_right inter_subset_left]
  · simp [missedTree,hu,hw,hw.mono_right inter_subset_right]
  · simp [missedTree,hu,hw]

@[expose] def CanExtendRootedPair (G : Graph) (D : Finset (Arc G)) (R S : Shore G) : Prop :=
  ∀ U : Shore G, U.Nonempty →
    missedTree G R U + missedTree G S U ≤ (enteringArcs G D U).card

private theorem extend_rooted_pair (G : Graph) (D : Finset (Arc G)) (R S : Shore G)
    (hR : R.Nonempty) (hS : S.Nonempty) (hfull : R ≠ univ)
    (hf : CanExtendRootedPair G D R S) :
    ∃ a ∈ D, (G.arcEnds a).1 ∈ R ∧ (G.arcEnds a).2 ∉ R ∧
      CanExtendRootedPair G (D.erase a) (insert (G.arcEnds a).2 R) S := by
  classical
  let demand (U : Shore G) := missedTree G R U + missedTree G S U
  let tight (U : Shore G) := (enteringArcs G D U).card = demand U
  let choices : Finset (Shore G) := univ.filter fun U =>
    U.Nonempty ∧ ¬ Disjoint R U ∧ (U \ R).Nonempty ∧ tight U
  have hit_univ (A : Shore G) (hA : A.Nonempty) : ¬ Disjoint A univ := by
    intro h
    obtain ⟨a,ha⟩ := hA
    exact disjoint_left.mp h ha (mem_univ a)
  have hchoices : choices.Nonempty := by
    refine ⟨univ,mem_filter.mpr ⟨mem_univ _,hR.mono (subset_univ R),hit_univ R hR,?_,?_⟩⟩
    · have hss : R ⊂ (univ : Shore G) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ R,hfull⟩
      obtain ⟨v,hv,hn⟩ := (ssubset_iff_of_subset (subset_univ R)).mp hss
      exact ⟨v,mem_sdiff.mpr ⟨hv,hn⟩⟩
    · have hempty : enteringArcs G D univ = ∅ := by
        ext a
        simp [mem_enteringArcs]
      simp [tight,hempty,demand,missedTree,hit_univ R hR,hit_univ S hS]
  obtain ⟨U,hU,hmin⟩ := exists_min_image choices card hchoices
  obtain ⟨hneU,hhit,hW,htU⟩ := (mem_filter.mp hU).2
  let W := U \ R
  have hRW : Disjoint R W := disjoint_left.mpr (fun _ hv hw => (mem_sdiff.mp hw).2 hv)
  have hl : (enteringArcs G D U).card < (enteringArcs G D W).card := by
    have h := hf W hW
    have hs' : missedTree G S U ≤ missedTree G S W := by
      by_cases hh : Disjoint S U
      · have hh' : Disjoint S W := hh.mono_right sdiff_subset
        simp [missedTree,hh,hh']
      · simp [missedTree,hh]
    have hu : missedTree G R U = 0 := by simp [missedTree,hhit]
    have hw : missedTree G R W = 1 := by simp [missedTree,hRW]
    change (enteringArcs G D U).card = missedTree G R U + missedTree G S U at htU
    omega
  have hsub : ¬ enteringArcs G D W ⊆ enteringArcs G D U := fun h =>
    (not_le_of_gt hl) (card_le_card h)
  obtain ⟨a,ha,haU⟩ := not_subset.mp hsub
  obtain ⟨haD,hta,hha⟩ := (mem_enteringArcs G D W a).mp ha
  have hhead := mem_sdiff.mp hha
  have htailU : (G.arcEnds a).1 ∈ U := by
    by_contra h
    exact haU ((mem_enteringArcs G D U a).mpr ⟨haD,h,hhead.1⟩)
  have htailR : (G.arcEnds a).1 ∈ R := by
    by_contra h
    exact hta (mem_sdiff.mpr ⟨htailU,h⟩)
  refine ⟨a,haD,htailR,hhead.2,?_⟩
  intro Z hneZ
  let R' := insert (G.arcEnds a).2 R
  have hm := missedTree_antitone G R R' Z (subset_insert _ _)
  have hfZ := hf Z hneZ
  have herase : enteringArcs G (D.erase a) Z = (enteringArcs G D Z).erase a := by
    ext b
    simp only [mem_enteringArcs,mem_erase]
    tauto
  change missedTree G R' Z + missedTree G S Z ≤ _
  rw [herase]
  by_cases henter : a ∈ enteringArcs G D Z
  · obtain ⟨_,htZ,hhZ⟩ := (mem_enteringArcs G D Z a).mp henter
    rw [card_erase_of_mem henter]
    by_cases hRZ : Disjoint R Z
    · have hR' : ¬ Disjoint R' Z := fun hd =>
        disjoint_left.mp hd (mem_insert_self _ _) hhZ
      have hzero : missedTree G R' Z = 0 := by simp [missedTree,hR']
      have hone : missedTree G R Z = 1 := by simp [missedTree,hRZ]
      omega
    · have hstrict : demand Z < (enteringArcs G D Z).card := by
        by_contra! hle
        have htZ' : tight Z := le_antisymm hle hfZ
        have hi : (U ∩ Z).Nonempty := ⟨_,mem_inter.mpr ⟨hhead.1,hhZ⟩⟩
        have hi' : ((U ∩ Z) \ R).Nonempty :=
          ⟨_,mem_sdiff.mpr ⟨mem_inter.mpr ⟨hhead.1,hhZ⟩,hhead.2⟩⟩
        have hj : (U ∪ Z).Nonempty := hneU.mono subset_union_left
        have hsubmod := enteringArcs_card_submodular G D U Z
        have hsuperR := missedTree_supermodular G R U Z
        have hsuperS := missedTree_supermodular G S U Z
        have hIcut := hf (U ∩ Z) hi
        have hJcut := hf (U ∪ Z) hj
        unfold tight demand at htU htZ'
        have htI : tight (U ∩ Z) := by unfold tight demand; omega
        have hhitI : ¬ Disjoint R (U ∩ Z) := by
          intro hd
          have h₁ : missedTree G R (U ∩ Z) = 1 := by simp [missedTree,hd]
          have h₂ : missedTree G R U = 0 := by simp [missedTree,hhit]
          have h₃ : missedTree G R Z = 0 := by simp [missedTree,hRZ]
          omega
        have hIchoice : U ∩ Z ∈ choices := mem_filter.mpr
          ⟨mem_univ _,hi,hhitI,hi',htI⟩
        have hlt := card_lt_card ((ssubset_iff_of_subset (inter_subset_left : U ∩ Z ⊆ U)).mpr
          ⟨(G.arcEnds a).1,htailU,fun h => htZ (mem_inter.mp h).2⟩)
        exact (not_lt_of_ge (hmin _ hIchoice)) hlt
      change missedTree G R Z + missedTree G S Z < _ at hstrict
      omega
  · rw [erase_eq_of_notMem henter]
    omega

private def PartialOutTree (G : Graph) (r : Fin G.n) (R : Shore G)
    (T : Finset (Arc G)) : Prop :=
  r ∈ R ∧
    (∀ v, (T.filter fun a => (G.arcEnds a).2 = v).card = if v ∈ R ∧ v ≠ r then 1 else 0) ∧
    ∀ U : Shore G, (U ∩ R).Nonempty → r ∉ U → (enteringArcs G T U).Nonempty

private theorem partialOutTree_insert (G : Graph) (r : Fin G.n) (R : Shore G)
    (T : Finset (Arc G)) (hT : PartialOutTree G r R T) (a : Arc G) (ha : a ∉ T)
    (ht : (G.arcEnds a).1 ∈ R) (hh : (G.arcEnds a).2 ∉ R) :
    PartialOutTree G r (insert (G.arcEnds a).2 R) (insert a T) := by
  classical
  refine ⟨mem_insert_of_mem hT.1,?_,?_⟩
  · intro v
    rw [filter_insert]
    by_cases hv : (G.arcEnds a).2 = v
    · subst v
      have hzero : (T.filter fun b => (G.arcEnds b).2 = (G.arcEnds a).2).card = 0 := by
        simpa [hh] using hT.2.1 (G.arcEnds a).2
      have hne : (G.arcEnds a).2 ≠ r := fun heq => hh (heq.symm ▸ hT.1)
      simp [hzero,hne,ha]
    · simp [hv,Ne.symm hv,hT.2.1 v]
  · intro U hU hr
    by_cases hold : (U ∩ R).Nonempty
    · obtain ⟨b,hb⟩ := hT.2.2 U hold hr
      have hm := (mem_enteringArcs G T U b).mp hb
      exact ⟨b,(mem_enteringArcs G _ U b).mpr ⟨mem_insert_of_mem hm.1,hm.2⟩⟩
    · obtain ⟨v,hv⟩ := hU
      obtain ⟨hvU,hvR⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvR with heq | hm
      · refine ⟨a,(mem_enteringArcs G _ U a).mpr ⟨mem_insert_self _ _,?_,heq ▸ hvU⟩⟩
        exact fun h => hold ⟨_,mem_inter.mpr ⟨h,ht⟩⟩
      · exact (hold ⟨v,mem_inter.mpr ⟨hvU,hm⟩⟩).elim

private theorem partialOutTree_complete (G : Graph) (r : Fin G.n)
    (T : Finset (Arc G)) (hT : PartialOutTree G r univ T) : G.outTree r T := by
  classical
  constructor
  · have hc : (∑ v : V G, (T.filter fun a => (G.arcEnds a).2 = v).card) = T.card :=
      (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
    rw [← hc]
    simp_rw [hT.2.1,mem_univ,true_and]
    rw [← sum_filter]
    have he : (univ : Shore G).filter (· ≠ r) = univ.erase r := by
      ext v
      simp [mem_erase]
    rw [he,sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ r)]
    simp
  · intro U hU hr
    obtain ⟨a,ha⟩ := hT.2.2 U (by simpa using hU) hr
    exact ⟨a,(mem_enteringArcs G T U a).mp ha⟩

private theorem complete_partial_rooted_pair (G : Graph) (r : Fin G.n)
    (D : Finset (Arc G)) (R S : Shore G) (T₁ T₂ : Finset (Arc G))
    (h₁ : PartialOutTree G r R T₁) (h₂ : PartialOutTree G r S T₂)
    (hd : Disjoint T₁ T₂) (hd₁ : Disjoint D T₁) (hd₂ : Disjoint D T₂)
    (hf : CanExtendRootedPair G D R S) :
    ∃ P Q : Finset (Arc G), G.outTree r P ∧ G.outTree r Q ∧
      Disjoint P Q ∧ P ∪ Q ⊆ (T₁ ∪ T₂) ∪ D := by
  classical
  induction D using Finset.strongInductionOn generalizing R S T₁ T₂
  rename_i D ih
  have grow (A B : Shore G) (X Y : Finset (Arc G))
      (hX : PartialOutTree G r A X) (hY : PartialOutTree G r B Y)
      (hXY : Disjoint X Y) (hDX : Disjoint D X) (hDY : Disjoint D Y)
      (hAB : CanExtendRootedPair G D A B) (hA : A ≠ univ) :
      ∃ P Q : Finset (Arc G), G.outTree r P ∧ G.outTree r Q ∧
        Disjoint P Q ∧ P ∪ Q ⊆ (X ∪ Y) ∪ D := by
    obtain ⟨a,ha,ht,hh,hD'⟩ := extend_rooted_pair G D A B ⟨r,hX.1⟩ ⟨r,hY.1⟩ hA hAB
    have hnaX : a ∉ X := fun h => disjoint_left.mp hDX ha h
    have hnaY : a ∉ Y := fun h => disjoint_left.mp hDY ha h
    have hD'X : Disjoint (D.erase a) (insert a X) := by
      rw [disjoint_left]
      intro b hb hi
      rcases mem_insert.mp hi with rfl | h
      · exact (mem_erase.mp hb).1 rfl
      · exact disjoint_left.mp hDX (mem_of_mem_erase hb) h
    obtain ⟨P,Q,hP,hQ,hPQ,hsub⟩ := ih (D.erase a) (erase_ssubset ha)
      (insert (G.arcEnds a).2 A) B (insert a X) Y
      (partialOutTree_insert G r A X hX a hnaX ht hh) hY
      (by simp [hnaY,hXY]) hD'X (hDY.mono_left (erase_subset _ _)) hD'
    refine ⟨P,Q,hP,hQ,hPQ,hsub.trans ?_⟩
    intro b hb
    simp only [mem_union,mem_insert,mem_erase] at hb ⊢
    rcases hb with ((rfl | h) | h) | ⟨_,h⟩
    · exact Or.inr ha
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  by_cases hR : R = univ
  · by_cases hS : S = univ
    · subst R S
      exact ⟨T₁,T₂,partialOutTree_complete G r T₁ h₁,partialOutTree_complete G r T₂ h₂,
        hd,subset_union_left⟩
    · have hf' : CanExtendRootedPair G D S R := by
        intro U hU
        simpa only [add_comm] using hf U hU
      obtain ⟨P,Q,hP,hQ,hPQ,hsub⟩ := grow S R T₂ T₁ h₂ h₁ hd.symm hd₂ hd₁ hf' hS
      exact ⟨Q,P,hQ,hP,hPQ.symm,by simpa only [union_comm T₁ T₂,union_comm Q P] using hsub⟩
  · exact grow R S T₁ T₂ h₁ h₂ hd hd₁ hd₂ hf hR

theorem pack_two_rooted_arborescences (G : Graph) (r : Fin G.n) (D : Finset (Arc G))
    (hf : ∀ U : Shore G, U.Nonempty → r ∉ U → 2 ≤ (enteringArcs G D U).card) :
    ∃ P Q : Finset (Arc G), G.outTree r P ∧ G.outTree r Q ∧
      Disjoint P Q ∧ P ∪ Q ⊆ D := by
  classical
  have htree : PartialOutTree G r {r} ∅ := by
    refine ⟨mem_singleton_self _,?_,?_⟩
    · intro v
      simp
    · intro U hU hr
      obtain ⟨v,hv⟩ := hU
      simp only [mem_inter,mem_singleton] at hv
      exact (hr (hv.2 ▸ hv.1)).elim
  have hcan : CanExtendRootedPair G D {r} {r} := by
    intro U hU
    by_cases hr : r ∈ U
    · simp [missedTree,hr]
    · simpa [missedTree,hr] using hf U hU hr
  simpa using complete_partial_rooted_pair G r D {r} {r} ∅ ∅ htree htree
    (by simp) (by simp) (by simp) hcan

end BoundedWeights
