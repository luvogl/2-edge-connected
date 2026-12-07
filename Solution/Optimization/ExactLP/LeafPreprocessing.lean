module

public import Solution.Optimization.ExactLP.Rounding.Anchorless
public import Solution.Optimization.ExactLP.TerminalCover.Rows
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Rounding.Anchorless
import all Solution.Optimization.ExactLP.TerminalCover.Rows

/-! # Displayed leaf pairs and the preprocessing bounds -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

noncomputable section
open Classical

/-! ### Displayed pairs on an untreated tree -/

private theorem vertices_freeConnected (G : Instance) (C : Shore G) (hC : C ∈ G.components)
    {a b : Fin G.n} (ha : a ∈ C) (hb : b ∈ C) : G.freeConnected univ a b :=
  (freeComponent_eq_iff G a b).mp
    (((component_mem_iff G C hC a).mp ha).symm.trans ((component_mem_iff G C hC b).mp hb))

private theorem free_edge_sides_of_not_cut (G : Instance) (U : Shore G) (i : Fin G.f)
    (hi : i ∉ G.cutFree U) : (G.free i).1 ∈ U ↔ (G.free i).2 ∈ U := by
  rw [cutFree_mem_crosses, crosses_iff_mem_disagrees, not_not] at hi
  exact hi

private theorem one_edge_shores_four_regions (G : Instance) (C U V : Shore G)
    (hC : C ∈ G.components) (hU : (G.cutFree U).card = 1) (hV : (G.cutFree V).card = 1)
    (a b c d : Fin G.n) (ha : a ∈ C ∧ a ∈ U ∧ a ∈ V)
    (hb : b ∈ C ∧ b ∈ U ∧ b ∉ V) (hc : c ∈ C ∧ c ∉ U ∧ c ∈ V)
    (hd : d ∈ C ∧ d ∉ U ∧ d ∉ V) : False := by
  classical
  obtain ⟨i,hi⟩ := card_eq_one.mp hU
  obtain ⟨j,hj⟩ := card_eq_one.mp hV
  by_cases he : i = j
  · have hh : G.cutFree U = G.cutFree V := by rw [hi,hj,he]
    have hn := (same_free_cut_crosses G (vertices_freeConnected G C hC ha.1 hb.1) U V hh).mpr
      (Or.inl ⟨ha.2.2,hb.2.2⟩)
    exact hn.elim (fun h => h.2 hb.2.1) (fun h => h.2 ha.2.1)
  · have hiV := free_edge_sides_of_not_cut G V i (by simp [hj,he])
    have hjU := free_edge_sides_of_not_cut G U j (by simp [hi,Ne.symm he])
    let X : Shore G := univ.filter (fun v =>
      (v ∈ U ↔ (G.free j).1 ∉ U) ∧ (v ∈ V ↔ (G.free i).1 ∉ V))
    have hX (v : Fin G.n) : v ∈ X ↔
        (v ∈ U ↔ (G.free j).1 ∉ U) ∧ (v ∈ V ↔ (G.free i).1 ∉ V) := by
      simp [X]
    have hnoU : (G.free j).1 ∉ X ∧ (G.free j).2 ∉ X := by
      rw [hX,hX,← hjU]
      by_cases h : (G.free j).1 ∈ U <;> simp [h]
    have hnoV : (G.free i).1 ∉ X ∧ (G.free i).2 ∉ X := by
      rw [hX,hX,← hiV]
      by_cases h : (G.free i).1 ∈ V <;> simp [h]
    have hz : G.cutFree X = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e h
      rw [cutFree_mem_crosses, crosses_iff_mem_disagrees] at h
      apply h
      by_cases h₁ : e = i
      · subst e
        simp [hnoV.1,hnoV.2]
      by_cases h₂ : e = j
      · subst e
        simp [hnoU.1,hnoU.2]
      have hu := free_edge_sides_of_not_cut G U e (by simp [hi,h₁])
      have hv := free_edge_sides_of_not_cut G V e (by simp [hj,h₂])
      rw [hX,hX,hu,hv]
    have hbad (s t : Fin G.n) (hs : s ∈ C) (ht : t ∈ C) (hsX : s ∈ X) (htX : t ∉ X) :
        False := by
      have hh := vertices_freeConnected G C hC hs ht X hsX htX
      simp [hz] at hh
    by_cases hU' : (G.free j).1 ∈ U <;> by_cases hV' : (G.free i).1 ∈ V
    · exact hbad d a hd.1 ha.1 (by simp [hX,hU',hV',hd.2.1,hd.2.2])
        (by simp [hX,hU',hV',ha.2.1])
    · exact hbad c b hc.1 hb.1 (by simp [hX,hU',hV',hc.2.1,hc.2.2])
        (by simp [hX,hU',hV',hb.2.1])
    · exact hbad b c hb.1 hc.1 (by simp [hX,hU',hV',hb.2.1,hb.2.2])
        (by simp [hX,hU',hV',hc.2.1])
    · exact hbad a d ha.1 hd.1 (by simp [hX,hU',hV',ha.2.1,ha.2.2])
        (by simp [hX,hU',hV',hd.2.1])

private def displayedPairs (G : Instance) (C : Shore G) : Finset (Shore G) :=
  (G.leaves C).powerset.filter fun D =>
    D.card = 2 ∧ ∃ U ⊆ C, U ∩ G.leaves C = D ∧ (G.cutFree U).card = 1

private theorem displayedPair_properties (G : Instance) (C D : Shore G)
    (hD : D ∈ displayedPairs G C) :
    D ⊆ G.leaves C ∧ D.card = 2 ∧ ∃ U ⊆ C, U ∩ G.leaves C = D ∧ (G.cutFree U).card = 1 := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hD
  exact ⟨mem_powerset.mp h₁,h₂⟩

private theorem leaf_mem_display_shore (G : Instance) (C D U : Shore G)
    (h : U ∩ G.leaves C = D) {v : Fin G.n} (hv : v ∈ G.leaves C) :
    v ∈ U ↔ v ∈ D := by
  rw [← h, mem_inter]
  simp [hv]

private theorem displayed_pairs_disjoint (G : Instance) (C : Shore G) (hC : C ∈ G.components)
    (hleaves : 4 ≤ (G.leaves C).card) (D E : Shore G)
    (hD : D ∈ displayedPairs G C) (hE : E ∈ displayedPairs G C) (hne : D ≠ E) :
    Disjoint D E := by
  classical
  obtain ⟨hDL,hDcard,U,hUC,hUleaf,hU⟩ := displayedPair_properties G C D hD
  obtain ⟨hEL,hEcard,V,hVC,hVleaf,hV⟩ := displayedPair_properties G C E hE
  by_contra hn
  obtain ⟨a,ha⟩ := not_disjoint_iff_nonempty_inter.mp hn
  have choose (X Y : Shore G) (hcard : X.card = Y.card) (he : X ≠ Y) :
      ∃ b ∈ X, b ∉ Y := by
    by_contra! h
    exact he (eq_of_subset_of_card_le h hcard.ge)
  obtain ⟨b,hb,hbE⟩ := choose D E (hDcard.trans hEcard.symm) hne
  obtain ⟨c,hc,hcD⟩ := choose E D (hEcard.trans hDcard.symm) hne.symm
  have hcard := card_union_add_card_inter D E
  have hpos := card_pos.mpr (show (D ∩ E).Nonempty from ⟨a,ha⟩)
  obtain ⟨d,hd,hd'⟩ : ∃ d ∈ G.leaves C, d ∉ D ∪ E := by
    by_contra! h
    have h' := card_le_card (show G.leaves C ⊆ D ∪ E from h)
    omega
  have ha' := mem_inter.mp ha
  have haL := hDL ha'.1
  have hbL := hDL hb
  have hcL := hEL hc
  refine one_edge_shores_four_regions G C U V hC hU hV a b c d ?_ ?_ ?_ ?_
  · exact ⟨(mem_filter.mp haL).1,
      (leaf_mem_display_shore G C D U hUleaf haL).mpr ha'.1,
      (leaf_mem_display_shore G C E V hVleaf haL).mpr ha'.2⟩
  · exact ⟨(mem_filter.mp hbL).1,
      (leaf_mem_display_shore G C D U hUleaf hbL).mpr hb,
      fun h => hbE ((leaf_mem_display_shore G C E V hVleaf hbL).mp h)⟩
  · exact ⟨(mem_filter.mp hcL).1,
      fun h => hcD ((leaf_mem_display_shore G C D U hUleaf hcL).mp h),
      (leaf_mem_display_shore G C E V hVleaf hcL).mpr hc⟩
  · exact ⟨(mem_filter.mp hd).1,
      fun h => hd' (mem_union_left _ ((leaf_mem_display_shore G C D U hUleaf hd).mp h)),
      fun h => hd' (mem_union_right _ ((leaf_mem_display_shore G C E V hVleaf hd).mp h))⟩

private theorem matching_end_sets_disjoint (G : Instance) (x : Point G)
    (J : Purchase G) (hJ : G.LeafMatching x J) :
    (↑J : Set (Fin G.m)).PairwiseDisjoint G.linkEnds := by
  classical
  intro e he f hf hne
  change Disjoint (G.linkEnds e) (G.linkEnds f)
  rw [disjoint_left]
  intro v hv₁ hv₂
  have hsub : ({e,f} : Purchase G) ⊆ J ∩ G.cutLinks {v} := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_inter.mpr ⟨he,(cutLinks_singleton_mem G v _).mpr hv₁⟩
    · obtain rfl := mem_singleton.mp hz
      exact mem_inter.mpr ⟨hf,(cutLinks_singleton_mem G v _).mpr hv₂⟩
  have h := card_le_card hsub
  rw [card_pair hne] at h
  have h' := hJ.2 v
  omega

private theorem matching_end_set_card (G : Instance) (x : Point G)
    (J K : Purchase G) (hJ : G.LeafMatching x J) (hK : K ⊆ J) :
    (K.biUnion G.linkEnds).card = 2 * K.card := by
  have hdisj : (↑K : Set (Fin G.m)).PairwiseDisjoint G.linkEnds :=
    fun e he f hf hne => matching_end_sets_disjoint G x J hJ (hK he) (hK hf) hne
  rw [card_biUnion hdisj]
  have ht (e : Fin G.m) : (G.linkEnds e).card = 2 := card_pair (G.link_loopless e)
  simp [ht,mul_comm]

private theorem leafPairConnected_union_along_link (G : Instance) (x : Point G) (U V : Shore G)
    (hU : G.leafPairConnected x U) (hV : G.leafPairConnected x V)
    (e : Fin G.m) (he : e ∈ G.supportedLeafPairs x) (hi : e ∉ G.external)
    (hsub : G.linkEnds e ⊆ U ∪ V)
    (hUe : (U ∩ G.linkEnds e).Nonempty) (hVe : (V ∩ G.linkEnds e).Nonempty) :
    G.leafPairConnected x (U ∪ V) := by
  have h1 := leafPairConnected_union G x U (G.linkEnds e) hU
    (leafPairConnected_endpoints G x e he hi) hUe
  have h2 : ((U ∪ G.linkEnds e) ∩ V).Nonempty := by
    obtain ⟨v,hv⟩ := hVe
    exact ⟨v,mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hv).2,(mem_inter.mp hv).1⟩⟩
  have h3 := leafPairConnected_union G x (U ∪ G.linkEnds e) V h1 hV h2
  have h : (U ∪ G.linkEnds e) ∪ V = U ∪ V := by
    apply Subset.antisymm
    · exact union_subset (union_subset subset_union_left hsub) subset_union_right
    · exact union_subset (subset_union_left.trans subset_union_left) subset_union_right
  rwa [h] at h3

private theorem displayed_matching_pair_away_from (G : Instance) (x : Point G) (C : Shore G)
    (hC : C ∈ G.components) (hL : G.leafPairConnected x (G.leaves C))
    (hShow : G.DisplaysLeafBipartitions x C) (hFour : 4 ≤ (G.leaves C).card)
    (J : Purchase G) (hJ : G.InternalPerfectMatching x C J)
    (r : Fin G.m) (hr : r ∈ J) :
    ∃ e ∈ J, e ≠ r ∧ G.linkEnds e ∈ displayedPairs G C ∧
      G.leafPairConnected x (G.leaves C \ G.linkEnds e) := by
  classical
  have hJnonext (e : Fin G.m) (he : e ∈ J) : e ∉ G.external := by
    intro hx'
    have hf := (mem_filter.mp (hJ.2.1 he)).2
    exact (mem_filter.mp hx').2 (vertices_freeConnected G C hC hf.1 hf.2)
  have hcard (K : Purchase G) (hK : K ⊆ J) : (K.biUnion G.linkEnds).card = 2 * K.card :=
    matching_end_set_card G x J K hJ.1 hK
  have hJL : (G.leaves C).card = 2 * J.card := hJ.2.2 ▸ hcard J Subset.rfl
  let choices := J.powerset.filter fun K =>
    r ∈ K ∧ K.card < J.card ∧ G.leafPairConnected x (K.biUnion G.linkEnds)
  have hn : choices.Nonempty := by
    refine ⟨{r},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hr),?_⟩⟩
    refine ⟨mem_singleton_self _, ?_,?_⟩
    · rw [card_singleton]
      omega
    · simpa using leafPairConnected_endpoints G x r (hJ.1.1 hr) (hJnonext r hr)
  obtain ⟨K,hK,hmax⟩ := exists_max_image choices Finset.card hn
  have hKsub := mem_powerset.mp (mem_filter.mp hK).1
  let U := K.biUnion G.linkEnds
  obtain ⟨hrK,hKlt,hU⟩ := (mem_filter.mp hK).2
  have hUsub : U ⊆ G.leaves C :=
    hJ.2.2 ▸ (fun v hv => by
      obtain ⟨e,he,he'⟩ := mem_biUnion.mp hv
      exact mem_biUnion.mpr ⟨e,hKsub he,he'⟩)
  have hUcard : U.card = 2 * K.card := hcard K hKsub
  have hKcard : K.card + 1 = J.card := by
    by_contra hn
    have hUproper : U ≠ G.leaves C := fun h => by rw [h,hJL] at hUcard; omega
    obtain ⟨f,hf,hi,hfL,hfCut⟩ := hL.2 U hUsub hU.1 hUproper
    have hattach : ∃ a ∈ U, ∃ b ∉ U, a ∈ G.linkEnds f ∧ b ∈ G.linkEnds f ∧
        G.linkEnds f = {a,b} := by
      rcases (cutLinks_mem_crosses G U f).mp hfCut with h | h
      · exact ⟨_,h.1,_,h.2,by simp [Instance.linkEnds],by simp [Instance.linkEnds],rfl⟩
      · exact ⟨_,h.1,_,h.2,by simp [Instance.linkEnds],by simp [Instance.linkEnds],pair_comm _ _⟩
    obtain ⟨a,ha,b,hb,haf,hbf,heq⟩ := hattach
    have hbL := hfL hbf
    rw [← hJ.2.2] at hbL
    obtain ⟨e,he,hbe⟩ := mem_biUnion.mp hbL
    have heK : e ∉ K := fun h => hb (mem_biUnion.mpr ⟨e,h,hbe⟩)
    have hsub : G.linkEnds f ⊆ U ∪ G.linkEnds e := by
      rw [heq]
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_union_left _ ha
      · exact mem_union_right _ (mem_singleton.mp hv ▸ hbe)
    have hconn : G.leafPairConnected x (U ∪ G.linkEnds e) :=
      leafPairConnected_union_along_link G x U (G.linkEnds e) hU
        (leafPairConnected_endpoints G x e (hJ.1.1 he) (hJnonext e he))
        f hf hi hsub ⟨a,mem_inter.mpr ⟨ha,haf⟩⟩ ⟨b,mem_inter.mpr ⟨hbe,hbf⟩⟩
    have hNew : insert e K ∈ choices := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨he,hKsub⟩),
        mem_insert_of_mem hrK, ?_, ?_⟩
      · rw [card_insert_of_notMem heK]
        omega
      · simpa [biUnion_insert, union_comm, U] using hconn
    have hh := hmax _ hNew
    rw [card_insert_of_notMem heK] at hh
    omega
  obtain ⟨e,he,heK⟩ : ∃ e ∈ J, e ∉ K := by
    by_contra! hn
    have := card_le_card (show J ⊆ K from hn)
    omega
  have hdisj : Disjoint U (G.linkEnds e) := by
    rw [disjoint_left]
    intro v hv hve
    obtain ⟨f,hf,hvf⟩ := mem_biUnion.mp hv
    have hne : f ≠ e := fun h => heK (h ▸ hf)
    exact disjoint_left.mp (matching_end_sets_disjoint G x J hJ.1 (hKsub hf) he hne) hvf hve
  have heL : G.linkEnds e ⊆ G.leaves C :=
    fun v hv => hJ.2.2 ▸ mem_biUnion.mpr ⟨e,he,hv⟩
  have hecard : (G.linkEnds e).card = 2 := card_pair (G.link_loopless e)
  have hUeq : U = G.leaves C \ G.linkEnds e := by
    apply eq_of_subset_of_card_le
    · exact fun v hv => mem_sdiff.mpr ⟨hUsub hv,disjoint_left.mp hdisj hv⟩
    · rw [card_sdiff_of_subset heL,hUcard,hJL,hecard]
      omega
  have hconn := leafPairConnected_endpoints G x e (hJ.1.1 he) (hJnonext e he)
  have hU' : G.leafPairConnected x (G.leaves C \ G.linkEnds e) :=
    hUeq ▸ (show G.leafPairConnected x U from hU)
  obtain ⟨W,hWC,hWleaf,hW⟩ := hShow (G.linkEnds e) heL hconn hU'
  refine ⟨e,he,fun h => heK (h.symm ▸ hrK),?_,hU'⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr heL,hecard,W,hWC,hWleaf,hW⟩

private theorem matching_selects_two_displayed_pairs (G : Instance) (x : Point G) (C : Shore G)
    (hC : C ∈ G.components) (hL : G.leafPairConnected x (G.leaves C))
    (hShow : G.DisplaysLeafBipartitions x C) (hFour : 4 ≤ (G.leaves C).card)
    (J : Purchase G) (hJ : G.InternalPerfectMatching x C J) :
    2 ≤ (J ∩ (displayedPairs G C).biUnion G.internal).card := by
  classical
  have hj : J.Nonempty := by
    obtain ⟨v,hv⟩ := hL.1
    rw [← hJ.2.2] at hv
    obtain ⟨e,he,_⟩ := mem_biUnion.mp hv
    exact ⟨e,he⟩
  obtain ⟨r,hr⟩ := hj
  obtain ⟨e,he,_,heD,_⟩ := displayed_matching_pair_away_from G x C hC hL hShow hFour J hJ r hr
  obtain ⟨f,hf,hne,hfD,_⟩ := displayed_matching_pair_away_from G x C hC hL hShow hFour J hJ e he
  have hp (i : Fin G.m) (hi : i ∈ J) (hiD : G.linkEnds i ∈ displayedPairs G C) :
      i ∈ J ∩ (displayedPairs G C).biUnion G.internal :=
    mem_inter.mpr ⟨hi,mem_biUnion.mpr
      ⟨G.linkEnds i,hiD,(internal_iff_end_subset G _ i).mpr Subset.rfl⟩⟩
  have hsub : ({f,e} : Purchase G) ⊆ J ∩ (displayedPairs G C).biUnion G.internal := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hp _ hf hfD
    · obtain rfl := mem_singleton.mp hz
      exact hp _ he heD
  simpa [card_pair hne] using card_le_card hsub

private theorem cutFree_component_sdiff (G : Instance) (C U : Shore G)
    (hC : C ∈ G.components) (hU : U ⊆ C) : G.cutFree (C \ U) = G.cutFree U := by
  classical
  ext i
  have hi := free_edge_sides_of_not_cut G C i (by simp [freeComponent_cut_empty G C hC])
  rw [cutFree_mem_crosses, cutFree_mem_crosses, crosses_iff_mem_disagrees, crosses_iff_mem_disagrees]
  by_cases h₁ : (G.free i).1 ∈ C
  · have h₂ := hi.mp h₁
    by_cases h₁' : (G.free i).1 ∈ U <;> by_cases h₂' : (G.free i).2 ∈ U <;>
      simp [h₁,h₂,h₁',h₂']
  · have h₂ : (G.free i).2 ∉ C := fun h => h₁ (hi.mpr h)
    have h₁' : (G.free i).1 ∉ U := fun h => h₁ (hU h)
    have h₂' : (G.free i).2 ∉ U := fun h => h₂ (hU h)
    simp [h₁,h₂,h₁',h₂']

private theorem large_display_shores_disjoint (G : Instance) (C : Shore G)
    (hC : C ∈ G.components) (hLarge : 5 ≤ (G.leaves C).card)
    (D E U V : Shore G) (hD : D ∈ displayedPairs G C) (hE : E ∈ displayedPairs G C)
    (hne : D ≠ E) (hUC : U ⊆ C)
    (hUD : U ∩ G.leaves C = D) (hVE : V ∩ G.leaves C = E)
    (hU : (G.cutFree U).card = 1) (hV : (G.cutFree V).card = 1) :
    Disjoint U V := by
  have hdisj := displayed_pairs_disjoint G C hC (by omega) D E hD hE hne
  have ⟨hDL,hDcard,_⟩ := displayedPair_properties G C D hD
  have ⟨hEL,hEcard,_⟩ := displayedPair_properties G C E hE
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨d,hd,hd'⟩ : ∃ d ∈ G.leaves C, d ∉ D ∪ E := by
    by_contra! hn
    have hcard := card_le_card (show G.leaves C ⊆ D ∪ E from hn)
    have h' := card_union_le D E
    omega
  by_contra hn
  obtain ⟨a,ha⟩ := not_disjoint_iff_nonempty_inter.mp hn
  have ha' := mem_inter.mp ha
  have hbL := hDL hb
  have hcL := hEL hc
  refine one_edge_shores_four_regions G C U V hC hU hV a b c d ⟨hUC ha'.1,ha'.1,ha'.2⟩ ?_ ?_ ?_
  · exact ⟨(mem_filter.mp hbL).1,
      (leaf_mem_display_shore G C D U hUD hbL).mpr hb,
      fun h => disjoint_left.mp hdisj hb ((leaf_mem_display_shore G C E V hVE hbL).mp h)⟩
  · exact ⟨(mem_filter.mp hcL).1,
      fun h => disjoint_left.mp hdisj ((leaf_mem_display_shore G C D U hUD hcL).mp h) hc,
      (leaf_mem_display_shore G C E V hVE hcL).mpr hc⟩
  · exact ⟨(mem_filter.mp hd).1,
      fun h => hd' (mem_union_left _ ((leaf_mem_display_shore G C D U hUD hd).mp h)),
      fun h => hd' (mem_union_right _ ((leaf_mem_display_shore G C E V hVE hd).mp h))⟩

private theorem disjoint_display_shores (G : Instance) (C : Shore G) (hC : C ∈ G.components)
    (hFour : 4 ≤ (G.leaves C).card) :
    ∃ U : Shore G → Shore G,
      (∀ D ∈ displayedPairs G C, U D ⊆ C ∧ U D ∩ G.leaves C = D ∧ (G.cutFree (U D)).card = 1) ∧
      (↑(displayedPairs G C) : Set (Shore G)).PairwiseDisjoint U := by
  classical
  have hShow (D : Shore G) (hD : D ∈ displayedPairs G C) :
      ∃ U ⊆ C, U ∩ G.leaves C = D ∧ (G.cutFree U).card = 1 :=
    (displayedPair_properties G C D hD).2.2
  by_cases hLarge : 5 ≤ (G.leaves C).card
  · let U (D : Shore G) := if hD : D ∈ displayedPairs G C then (hShow D hD).choose else ∅
    have hU (D : Shore G) (hD : D ∈ displayedPairs G C) :
        U D ⊆ C ∧ U D ∩ G.leaves C = D ∧ (G.cutFree (U D)).card = 1 := by
      simpa only [U,dite_eq_left hD] using (hShow D hD).choose_spec
    refine ⟨U,hU,?_⟩
    intro D hD E hE hne
    exact large_display_shores_disjoint G C hC hLarge D E _ _ hD hE hne
      (hU D hD).1 (hU D hD).2.1 (hU E hE).2.1 (hU D hD).2.2 (hU E hE).2.2
  · have hcard : (G.leaves C).card = 4 := by omega
    by_cases hnon : (displayedPairs G C).Nonempty
    · obtain ⟨D,hD⟩ := hnon
      obtain ⟨hDL,hDcard,V,hVC,hVD,hV⟩ := displayedPair_properties G C D hD
      let U (E : Shore G) := if E = D then V else C \ V
      have hother (E : Shore G) (hE : E ∈ displayedPairs G C) (hne : E ≠ D) :
          E = G.leaves C \ D := by
        obtain ⟨hEL,hEcard,_⟩ := displayedPair_properties G C E hE
        have hdisj := displayed_pairs_disjoint G C hC hFour E D hE hD hne
        apply eq_of_subset_of_card_le
        · exact fun v hv => mem_sdiff.mpr ⟨hEL hv,disjoint_left.mp hdisj hv⟩
        · rw [card_sdiff_of_subset hDL,hcard,hDcard,hEcard]
      refine ⟨U,?_,?_⟩
      · intro E hE
        by_cases he : E = D
        · subst E
          simpa [U] using And.intro hVC (And.intro hVD hV)
        · have hsdiff : (C \ V) ∩ G.leaves C = G.leaves C \ D := by
            ext v
            by_cases hv : v ∈ G.leaves C
            · have hvC := (mem_filter.mp hv).1
              simp [hv,hvC,← hVD]
            · simp [hv]
          simp only [U,ite_eq_right he]
          exact ⟨sdiff_subset,hsdiff.trans (hother E hE he).symm, by
            rw [cutFree_component_sdiff G C V hC hVC,hV]⟩
      · have hdV : Disjoint V (C \ V) :=
          disjoint_left.mpr (fun _ hv hn => (mem_sdiff.mp hn).2 hv)
        intro E hE E' hE' hne
        change Disjoint (U E) (U E')
        by_cases h₁ : E = D <;> by_cases h₂ : E' = D
        · exact (hne (h₁.trans h₂.symm)).elim
        · simpa [U,h₁,h₂] using hdV
        · simpa [U,h₁,h₂] using hdV.symm
        · exact (hne ((hother E hE h₁).trans (hother E' hE' h₂).symm)).elim
    · have heq := not_nonempty_iff_eq_empty.mp hnon
      refine ⟨fun _ => ∅,?_,?_⟩
      · simp [heq]
      · simp [heq]

private theorem sum_singleton_mass_internal_cut (G : Instance) (x : Point G) (U : Shore G) :
    (∑ v ∈ U, G.mass x (G.cutLinks {v})) =
      2 * G.mass x (G.internal U) + G.mass x (G.cutLinks U) := by
  rw [sum_singleton_link_mass, mass_as_sum G x (G.internal U), mass_as_sum G x (G.cutLinks U),
    mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [link_endpoint_count]
  by_cases hi : e ∈ G.internal U <;> by_cases hc : e ∈ G.cutLinks U <;>
    simp [hi,hc]
  ring

private def vertexLeafSurplus (G : Instance) (x : Point G) (C : Shore G) (v : Fin G.n) : ℚ :=
  G.mass x (G.cutLinks {v}) - if v ∈ G.leaves C then 1 else 0

private theorem vertexLeafSurplus_nonneg (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (C : Shore G) (v : Fin G.n) : 0 ≤ vertexLeafSurplus G x C v := by
  unfold vertexLeafSurplus
  by_cases hv : v ∈ G.leaves C
  · have hc := base_cut G x hx {v} (singleton_proper G v)
    rw [(mem_filter.mp hv).2, Nat.cast_one] at hc
    rw [ite_eq_left hv]
    linarith
  · rw [ite_eq_right hv, sub_zero]
    exact sum_nonneg fun e _ => (base_boxes G x hx e).1

private theorem sum_vertexLeafSurplus (G : Instance) (x : Point G) (C : Shore G) :
    (∑ v ∈ C, vertexLeafSurplus G x C v) = G.leafSurplus x C := by
  unfold vertexLeafSurplus Instance.leafSurplus
  rw [sum_sub_distrib, sum_singleton_mass_internal_cut, sum_boole]
  have hs : C.filter (· ∈ G.leaves C) = G.leaves C := by
    ext v
    rw [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  rw [hs]

private theorem displayed_pair_mass_le_shore (G : Instance) (x : Point G) (hx : G.HalfFeasible x)
    (C D U : Shore G) (hD : D ∈ displayedPairs G C)
    (hUD : U ∩ G.leaves C = D) (hU : (G.cutFree U).card = 1) :
    G.mass x (G.internal D) ≤ ∑ v ∈ U, vertexLeafSurplus G x C v := by
  classical
  obtain ⟨hDL,hDcard,_⟩ := displayedPair_properties G C D hD
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hDcard
  have haD : a ∈ ({a,b} : Shore G) := by simp
  have hbD : b ∈ ({a,b} : Shore G) := by simp
  have haL := hDL haD
  have hbL := hDL hbD
  have hsub : ({a,b} : Shore G) ⊆ U := hUD ▸ inter_subset_left
  have hmass := pair_mass_on_one_edge_shore G x hx a b hab (mem_filter.mp haL).2
    (mem_filter.mp hbL).2 U (hsub haD) (hsub hbD) hU
  have hrest : (∑ v ∈ U \ {a,b}, vertexLeafSurplus G x C v) =
      ∑ v ∈ U \ {a,b}, G.mass x (G.cutLinks {v}) := by
    apply sum_congr rfl
    intro v hv
    have hn : v ∉ G.leaves C := fun h => (mem_sdiff.mp hv).2
      (hUD ▸ mem_inter.mpr ⟨(mem_sdiff.mp hv).1,h⟩)
    simp [vertexLeafSurplus,hn]
  rw [← sum_sdiff (f := vertexLeafSurplus G x C) hsub, hrest,
    sum_insert (notMem_singleton.mpr hab), sum_singleton]
  simp only [vertexLeafSurplus, ite_eq_left haL, ite_eq_left hbL]
  linarith

private theorem displayed_pair_mass_sum (G : Instance) (x : Point G) (hx : G.HalfFeasible x)
    (C : Shore G) (hC : C ∈ G.components) (hFour : 4 ≤ (G.leaves C).card) :
    G.mass x ((displayedPairs G C).biUnion G.internal) ≤ G.leafSurplus x C := by
  classical
  obtain ⟨U,hU,hdU⟩ := disjoint_display_shores G C hC hFour
  have hEdges : (↑(displayedPairs G C) : Set (Shore G)).PairwiseDisjoint G.internal := by
    intro D hD E hE hne
    change Disjoint (G.internal D) (G.internal E)
    rw [disjoint_left]
    intro e heD heE
    exact disjoint_left.mp (displayed_pairs_disjoint G C hC hFour D E hD hE hne)
      (mem_filter.mp heD).2.1 (mem_filter.mp heE).2.1
  have hs : (displayedPairs G C).biUnion U ⊆ C :=
    biUnion_subset.mpr (fun D hD => (hU D hD).1)
  calc
    G.mass x ((displayedPairs G C).biUnion G.internal) =
        ∑ D ∈ displayedPairs G C, G.mass x (G.internal D) := sum_biUnion hEdges
    _ ≤ ∑ D ∈ displayedPairs G C, ∑ v ∈ U D, vertexLeafSurplus G x C v :=
      sum_le_sum (fun D hD => displayed_pair_mass_le_shore G x hx C D (U D) hD
        (hU D hD).2.1 (hU D hD).2.2)
    _ = ∑ v ∈ (displayedPairs G C).biUnion U, vertexLeafSurplus G x C v :=
      (sum_biUnion hdU).symm
    _ ≤ ∑ v ∈ C, vertexLeafSurplus G x C v :=
      sum_le_sum_of_subset_of_nonneg hs (fun v _ _ => vertexLeafSurplus_nonneg G x (half_base G x hx) C v)
    _ = G.leafSurplus x C := sum_vertexLeafSurplus G x C

private theorem cover_event_card_bound (G : Instance) (x : Point G) (μ : CoverMixture G)
    (T : Finset (Purchase G)) (hT : T ⊆ μ.atoms) (P : Purchase G) (k : ℕ)
    (hk : ∀ J ∈ T, k ≤ (J ∩ P).card) (hm : ∀ e, μ.marginal e ≤ x e) :
    (k : ℚ) * (∑ J ∈ T, μ.weight J) ≤ G.mass x P := by
  classical
  have hsum (J : Purchase G) :
      ((J ∩ P).card : ℚ) * μ.weight J =
        ∑ e ∈ P, if e ∈ J then μ.weight J else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_comm P J]
  calc
    (k : ℚ) * (∑ J ∈ T, μ.weight J) ≤ ∑ J ∈ T, ((J ∩ P).card : ℚ) * μ.weight J := by
      rw [mul_sum]
      exact sum_le_sum (fun J hJ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk J hJ) (μ.nonneg J (hT hJ)))
    _ = ∑ e ∈ P, ∑ J ∈ T.filter (fun J => e ∈ J), μ.weight J := by
      simp only [hsum]
      rw [sum_comm]
      simp_rw [sum_filter]
    _ ≤ ∑ e ∈ P, μ.marginal e := by
      apply sum_le_sum
      intro e _
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hT)
        (fun J hJ _ => μ.nonneg J (mem_filter.mp hJ).1)
    _ ≤ G.mass x P := sum_le_sum (fun e _ => hm e)

theorem exceptional_perfect_matching_probability (G : Instance) (x : Point G)
    (hx : G.HalfFeasible x) (hk : 3 ≤ G.components.card)
    (C : Shore G) (hC : C ∈ G.untreatedTrees x)
    (μ : CoverMixture G) (_hcover : ∀ J ∈ μ.atoms, G.TerminalCover J)
    (hmarginal : ∀ e, μ.marginal e ≤ x e) :
    (∑ J ∈ μ.atoms.filter (fun J => G.InternalPerfectMatching x C (J ∩ G.internal C) ∧
        J ∩ G.cutLinks C = ∅), μ.weight J) ≤ G.leafSurplus x C / 2 := by
  classical
  obtain ⟨hComp,hConn,hEven,hShow,_,_⟩ := mem_filter.mp hC
  let T := μ.atoms.filter (fun J => G.InternalPerfectMatching x C (J ∩ G.internal C) ∧
    J ∩ G.cutLinks C = ∅)
  change (∑ J ∈ T, μ.weight J) ≤ _
  have hT : T ⊆ μ.atoms := filter_subset _ _
  have hnon := card_pos.mpr hConn.1
  by_cases htwo : (G.leaves C).card = 2
  · have hcount : ∀ J ∈ T, 1 ≤ (J ∩ G.internal C).card := by
      intro J hJ
      obtain ⟨v,hv⟩ := hConn.1
      have heq := (mem_filter.mp hJ).2.1.2.2
      rw [← heq] at hv
      obtain ⟨e,he,_⟩ := mem_biUnion.mp hv
      exact card_pos.mpr ⟨e,he⟩
    have hm := cover_event_card_bound G x μ T hT (G.internal C) 1 hcount hmarginal
    have hExterior := (leaf_exterior_mass G x (half_base G x hx) (by omega)).1 C hComp
    unfold Instance.leafSurplus
    rw [htwo]
    push_cast at hm ⊢
    linarith
  · have hFour : 4 ≤ (G.leaves C).card := by
      obtain ⟨n,hn⟩ := hEven
      omega
    let P := (displayedPairs G C).biUnion G.internal
    have hcount : ∀ J ∈ T, 2 ≤ (J ∩ P).card := by
      intro J hJ
      have hM := (mem_filter.mp hJ).2.1
      have hh := matching_selects_two_displayed_pairs G x C hComp hConn hShow hFour
        (J ∩ G.internal C) hM
      have hs : ((J ∩ G.internal C) ∩ P) ⊆ J ∩ P := fun _ h =>
        mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩
      exact hh.trans (card_le_card hs)
    have hm := cover_event_card_bound G x μ T hT P 2 hcount hmarginal
    have hs := displayed_pair_mass_sum G x hx C hComp hFour
    change G.mass x P ≤ G.leafSurplus x C at hs
    push_cast at hm
    linarith


/-! ### The local spanning purchases in leaf preprocessing -/

private theorem internal_shores_disjoint (G : Instance) {D E : Shore G}
    (h : Disjoint D E) : Disjoint (G.internal D) (G.internal E) := by
  rw [disjoint_left]
  intro e heD heE
  exact disjoint_left.mp h (mem_filter.mp heD).2.1 (mem_filter.mp heE).2.1

private def leafPreprocessingAt (G : Instance) (x : Point G) (C : Shore G) (K : Purchase G) :
    Prop :=
  let L := G.leaves C
  if C ∈ G.untreatedTrees x then K = ∅
  else if ¬ G.leafPairConnected x L then
    ∀ D ∈ G.leafPairComponents x C, G.LinkTree D (K ∩ G.internal D)
  else if Even L.card ∧ ¬ G.DisplaysLeafBipartitions x C then
    ∃ S ⊆ L, G.leafPairConnected x S ∧ G.leafPairConnected x (L \ S) ∧
      (¬ ∃ U ⊆ C, U ∩ L = S ∧ (G.cutFree U).card = 1) ∧
      K = (K ∩ G.internal S) ∪ (K ∩ G.internal (L \ S)) ∧
      G.LinkTree S (K ∩ G.internal S) ∧ G.LinkTree (L \ S) (K ∩ G.internal (L \ S))
  else G.LinkTree L K

private theorem leaf_preprocessing_exists_at (G : Instance) (x : Point G) (C : Shore G) :
    ∃ K : Purchase G, K ⊆ G.supportedLeafPairs x ∧ K ⊆ G.internal C ∧
      leafPreprocessingAt G x C K := by
  classical
  let L := G.leaves C
  have hLC : L ⊆ C := filter_subset _ _
  have hfold (K : Purchase G) (hK : ∀ e ∈ K, G.linkEnds e ⊆ L) : K ⊆ G.internal C :=
    fun e he => (internal_iff_end_subset G C e).mpr ((hK e he).trans hLC)
  by_cases hU : C ∈ G.untreatedTrees x
  · refine ⟨∅,empty_subset _,empty_subset _,?_⟩
    simp [leafPreprocessingAt,hU]
  by_cases hConn : G.leafPairConnected x L
  · by_cases hShow : Even L.card ∧ ¬ G.DisplaysLeafBipartitions x C
    · have hnot := hShow.2
      unfold Instance.DisplaysLeafBipartitions at hnot
      push Not at hnot
      obtain ⟨S,hS,hSconn,hTconn,hNo⟩ := hnot
      let T := L \ S
      let sides : Finset (Shore G) := {S,T}
      have hconn : ∀ D ∈ sides, G.leafPairConnected x D := by
        intro D hD
        rcases mem_insert.mp hD with rfl | hD
        · exact hSconn
        · exact mem_singleton.mp hD ▸ hTconn
      have hdisj : Disjoint (G.internal S) (G.internal T) :=
        internal_shores_disjoint G (disjoint_left.mpr (fun _ hs ht => (mem_sdiff.mp ht).2 hs))
      have hp : (↑sides : Set (Shore G)).PairwiseDisjoint G.internal := by
        intro D hD E hE hne
        have hd := mem_insert.mp (show D ∈ sides from hD)
        have he := mem_insert.mp (show E ∈ sides from hE)
        rcases hd with rfl | hD <;> rcases he with rfl | hE
        · exact (hne rfl).elim
        · exact mem_singleton.mp hE ▸ hdisj
        · exact mem_singleton.mp hD ▸ hdisj.symm
        · exact (hne ((mem_singleton.mp hD).trans (mem_singleton.mp hE).symm)).elim
      obtain ⟨K,hK,hlocal,hTrees⟩ := leaf_pair_family_spanning_purchase G x sides hconn hp
      have hKside : ∀ e ∈ K, e ∈ G.internal S ∨ e ∈ G.internal T := by
        intro e he
        obtain ⟨D,hD,hde⟩ := hlocal e he
        rcases mem_insert.mp hD with rfl | hD
        · exact Or.inl hde
        · exact Or.inr (mem_singleton.mp hD ▸ hde)
      have hKC : K ⊆ G.internal C := hfold K (fun e he => (hKside e he).elim
        (fun h => ((internal_iff_end_subset G S e).mp h).trans hS)
        (fun h => ((internal_iff_end_subset G T e).mp h).trans sdiff_subset))
      have hKeq : K = (K ∩ G.internal S) ∪ (K ∩ G.internal T) := by
        ext e
        constructor
        · intro he
          exact (hKside e he).elim (fun h => mem_union_left _ (mem_inter.mpr ⟨he,h⟩))
            (fun h => mem_union_right _ (mem_inter.mpr ⟨he,h⟩))
        · intro he
          exact (mem_union.mp he).elim (fun h => (mem_inter.mp h).1) (fun h => (mem_inter.mp h).1)
      refine ⟨K,hK,hKC,?_⟩
      unfold leafPreprocessingAt
      dsimp only
      rw [ite_eq_right hU,ite_eq_right (not_not.mpr hConn),ite_eq_left hShow]
      exact ⟨S,hS,hSconn,hTconn,by push Not; exact hNo,hKeq,
        hTrees S (mem_insert_self _ _),hTrees T (mem_insert_of_mem (mem_singleton_self _))⟩
    · obtain ⟨K,hK,hKt⟩ := leafPairConnected_has_linkTree G x L hConn
      have hKC := hfold K (fun e he => (internal_iff_end_subset G L e).mp (hKt.1 he))
      refine ⟨K,hK,hKC,?_⟩
      unfold leafPreprocessingAt
      dsimp only
      rw [ite_eq_right hU,ite_eq_right (not_not.mpr hConn),ite_eq_right hShow]
      exact hKt
  · let parts := G.leafPairComponents x C
    have hconn : ∀ D ∈ parts, G.leafPairConnected x D :=
      fun D hD => (mem_filter.mp hD).2.1
    have hp : (↑parts : Set (Shore G)).PairwiseDisjoint G.internal :=
      fun D hD E hE hne => internal_shores_disjoint G (leafPairComponents_disjoint G x C D E hD hE hne)
    obtain ⟨K,hK,hlocal,hTrees⟩ := leaf_pair_family_spanning_purchase G x parts hconn hp
    have hKC : K ⊆ G.internal C := hfold K (fun e he => by
      obtain ⟨D,hD,hde⟩ := hlocal e he
      exact ((internal_iff_end_subset G D e).mp hde).trans (mem_powerset.mp (mem_filter.mp hD).1))
    refine ⟨K,hK,hKC,?_⟩
    unfold leafPreprocessingAt
    dsimp only
    rw [ite_eq_right hU,ite_eq_left hConn]
    exact hTrees

private theorem leaf_preprocessing_combines_tree_purchases (G : Instance) (x : Point G) (K : Shore G → Purchase G)
    (hK : ∀ C ∈ G.components, K C ⊆ G.supportedLeafPairs x ∧ K C ⊆ G.internal C ∧ leafPreprocessingAt G x C (K C)) :
    let J := G.components.biUnion K
    G.LeafPreprocessing x J ∧ J ⊆ G.supportedLeafPairs x ∧
      ∀ e ∈ J, ∃ C ∈ G.components \ G.untreatedTrees x, e ∈ G.internal C := by
  classical
  intro J
  have hs : J ⊆ G.supportedLeafPairs x := biUnion_subset.mpr (fun C hC => (hK C hC).1)
  have hlocal : ∀ C ∈ G.components, J ∩ G.internal C = K C := by
    intro C hC
    ext e
    constructor
    · intro he
      obtain ⟨D,hD,heD⟩ := mem_biUnion.mp (mem_inter.mp he).1
      by_cases hd : D = C
      · exact hd ▸ heD
      · exact (disjoint_left.mp (internal_shores_disjoint G (component_disjoint_of_ne G D C hD hC hd))
          ((hK D hD).2.1 heD) ((mem_inter.mp he).2)).elim
    · intro he
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨C,hC,he⟩,(hK C hC).2.1 he⟩
  have ht : ∀ e ∈ J, ∃ C ∈ G.components \ G.untreatedTrees x, e ∈ G.internal C := by
    intro e he
    obtain ⟨C,hC,heC⟩ := mem_biUnion.mp he
    have hn : C ∉ G.untreatedTrees x := by
      intro h
      have hh := (hK C hC).2.2
      simp only [leafPreprocessingAt,h,ite_true] at hh
      exact notMem_empty e (hh ▸ heC)
    exact ⟨C,mem_sdiff.mpr ⟨hC,hn⟩,(hK C hC).2.1 heC⟩
  refine ⟨⟨?_,?_⟩,hs,ht⟩
  · intro e he
    obtain ⟨C,hC,heC⟩ := ht e he
    refine mem_sdiff.mpr ⟨hs he,?_⟩
    intro hh
    exact (mem_filter.mp hh).2 (internal_ends_freeConnected G C (mem_sdiff.mp hC).1 e heC)
  · intro C hC
    change leafPreprocessingAt G x C (J ∩ G.internal C)
    rw [hlocal C hC]
    exact (hK C hC).2.2

/-- The preprocessing purchases can be chosen on the supported leaf pairs in
the processed trees, with the local spanning conditions of Appendix B. -/
theorem leaf_preprocessing_exists (G : Instance) (x : Point G) :
    ∃ J : Purchase G, G.LeafPreprocessing x J ∧ J ⊆ G.supportedLeafPairs x ∧
      ∀ e ∈ J, ∃ C ∈ G.components \ G.untreatedTrees x, e ∈ G.internal C := by
  let K (C : Shore G) := (leaf_preprocessing_exists_at G x C).choose
  exact ⟨G.components.biUnion K,leaf_preprocessing_combines_tree_purchases G x K
    (fun C _ => (leaf_preprocessing_exists_at G x C).choose_spec)⟩


/-! ### Free components and degrees after preprocessing -/

private def freeWithin (G : Instance) (U : Shore G) : Finset (Fin G.f) :=
  univ.filter fun i => (G.free i).1 ∈ U ∧ (G.free i).2 ∈ U

private theorem freeWithin_connected_of_closed (G : Instance) (C : Shore G)
    (hC : C ∈ G.components) {a b : Fin G.n} (ha : a ∈ C) (hb : b ∈ C) :
    G.freeConnected (freeWithin G C) a b := by
  intro U haU hbU
  obtain ⟨i,hi⟩ := vertices_freeConnected G C hC ha hb (U ∩ C)
    (mem_inter.mpr ⟨haU,ha⟩) (fun h => hbU (mem_inter.mp h).1)
  have hcross := (cutFree_mem_crosses G (U ∩ C) i).mp (mem_inter.mp hi).1
  have hsame := free_edge_sides_of_not_cut G C i (by simp [freeComponent_cut_empty G C hC])
  have hboth : (G.free i).1 ∈ C ∧ (G.free i).2 ∈ C := by
    rcases hcross with h | h
    · exact ⟨(mem_inter.mp h.1).2,hsame.mp (mem_inter.mp h.1).2⟩
    · exact ⟨hsame.mpr (mem_inter.mp h.1).2,(mem_inter.mp h.1).2⟩
  have hiU : G.crosses U (G.free i) := by
    simpa [Instance.crosses,crossesShore,hboth.1,hboth.2] using hcross
  exact ⟨i,mem_inter.mpr ⟨(cutFree_mem_crosses G U i).mpr hiU,
    mem_filter.mpr ⟨mem_univ _,hboth⟩⟩⟩

private theorem card_freeWithin (G : Instance) (U : Shore G) (hU : U.Nonempty)
    (hconn : ∀ a ∈ U, ∀ b ∈ U, G.freeConnected (freeWithin G U) a b) :
    (freeWithin G U).card + 1 = U.card := by
  classical
  by_cases h₂ : 2 ≤ U.card
  · let V := {v // v ∈ U}
    let L := {i // i ∈ freeWithin G U}
    let f (e : L) : V × V :=
      (⟨(G.free e.val).1,(mem_filter.mp e.property).2.1⟩,
        ⟨(G.free e.val).2,(mem_filter.mp e.property).2.2⟩)
    have hV : 2 ≤ Fintype.card V := by simpa [V] using h₂
    have hforest (i : L) : ∃ S : Finset V, ∀ j : L, separatesEndpoints S (f j) ↔ j = i := by
      obtain ⟨S,hS⟩ := G.forest i.val
      let W : Finset V := univ.filter fun v => v.val ∈ S
      have hW (v : V) : v ∈ W ↔ v.val ∈ S := by simp [W]
      refine ⟨W,?_⟩
      intro j
      have heq : j.val = i.val ↔ j = i := Subtype.ext_iff.symm
      simpa only [separatesEndpoints,f,hW,heq,crossesShore] using hS j.val
    have hconnected (S : Finset V) (hS : S.Nonempty) (hproper : S ≠ univ) :
        ∃ j : L, separatesEndpoints S (f j) := by
      obtain ⟨a,ha⟩ := hS
      obtain ⟨b,hb⟩ : ∃ b : V, b ∉ S := by
        by_contra! h
        exact hproper (eq_univ_of_forall h)
      let emb : V ↪ Fin G.n := ⟨Subtype.val,Subtype.val_injective⟩
      let W := S.map emb
      have hmem (v : V) : v.val ∈ W ↔ v ∈ S := mem_map' emb
      obtain ⟨i,hi⟩ := hconn a.val a.property b.val b.property W
        ((hmem a).mpr ha) (fun h => hb ((hmem b).mp h))
      let j : L := ⟨i,(mem_inter.mp hi).2⟩
      have hn := (cutFree_mem_crosses G W i).mp (mem_inter.mp hi).1
      refine ⟨j,?_⟩
      simpa only [separatesEndpoints,f,j,Instance.crosses,crossesShore,← hmem] using hn
    simpa [L,V] using connected_forest_card f hV hforest hconnected
  · have hcard : U.card = 1 := by have := card_pos.mpr hU; omega
    obtain ⟨a,rfl⟩ := card_eq_one.mp hcard
    have hempty : freeWithin G {a} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro i hi
      have hh := (mem_filter.mp hi).2
      exact free_loopless G i ((mem_singleton.mp hh.1).trans (mem_singleton.mp hh.2).symm)
    simp [hempty]

private theorem free_endpoint_count (G : Instance) (U : Shore G) (i : Fin G.f) :
    (U ∩ {(G.free i).1,(G.free i).2}).card =
      2 * (if i ∈ freeWithin G U then 1 else 0 : ℕ) +
      (if i ∈ G.cutFree U then 1 else 0 : ℕ) := by
  classical
  let a := (G.free i).1
  let b := (G.free i).2
  have heq : U ∩ ({a,b} : Shore G) = ({a,b} : Shore G).filter (· ∈ U) := by
    ext v
    simp [and_comm]
  rw [heq, ← sum_indicator_nat, sum_insert (notMem_singleton.mpr (free_loopless G i)), sum_singleton]
  simp only [cutFree_mem_crosses]
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
    simp [freeWithin,Instance.crosses,crossesShore,a,b,ha,hb]

private theorem sum_free_degrees (G : Instance) (U : Shore G) :
    (∑ v ∈ U, (G.cutFree {v}).card) =
      2 * (freeWithin G U).card + (G.cutFree U).card := by
  have hi (v : Fin G.n) :
      (G.cutFree {v}).card = ∑ i : Fin G.f, (if i ∈ G.cutFree {v} then 1 else 0 : ℕ) := by
    rw [sum_indicator_nat, filter_mem_eq_inter, univ_inter]
  have hset (i : Fin G.f) : U.filter (fun v => i ∈ G.cutFree {v}) =
      U ∩ {(G.free i).1,(G.free i).2} := by
    ext v
    have hne := free_loopless G i
    by_cases h₁ : (G.free i).1 = v <;> by_cases h₂ : (G.free i).2 = v <;>
      simp_all [cutFree_mem_crosses, Instance.crosses,crossesShore,eq_comm]
  simp only [hi]
  rw [sum_comm]
  simp_rw [sum_indicator_nat,hset,free_endpoint_count]
  rw [sum_add_distrib, ← mul_sum]
  simp only [sum_indicator_nat, filter_mem_eq_inter, univ_inter]

private theorem component_demand_at_least_two (G : Instance) (C : Shore G)
    (hC : C ∈ G.components) :
    2 ≤ ∑ v ∈ C, G.terminalDemand v := by
  have hnon : C.Nonempty := by
    obtain ⟨v,_,h⟩ := mem_image.mp hC
    exact ⟨v,h ▸ freeComponent_self G v⟩
  have hcard := card_freeWithin G C hnon (fun _ ha _ hb =>
    freeWithin_connected_of_closed G C hC ha hb)
  have hs : (∑ v ∈ C, (2 : ℕ)) ≤
      ∑ v ∈ C, ((G.cutFree {v}).card + G.terminalDemand v) :=
    sum_le_sum (fun v _ => by unfold Instance.terminalDemand; omega)
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_free_degrees,
    freeComponent_cut_empty G C hC, card_empty] at hs
  change C.card * 2 ≤ 2 * (freeWithin G C).card + 0 + ∑ v ∈ C, G.terminalDemand v at hs
  omega

private theorem component_vertex_degree_positive (G : Instance) (C : Shore G)
    (hC : C ∈ G.components) (hcard : 2 ≤ C.card) (v : Fin G.n) (hv : v ∈ C) :
    1 ≤ (G.cutFree {v}).card := by
  obtain ⟨w,hw,hne⟩ : ∃ w ∈ C, w ≠ v := by
    by_contra! hn
    have h := card_le_card (show C ⊆ {v} from fun u hu => mem_singleton.mpr (hn u hu))
    rw [card_singleton] at h
    omega
  have h := vertices_freeConnected G C hC hv hw {v} (mem_singleton_self _)
    (fun h => hne (mem_singleton.mp h))
  exact card_pos.mpr (by simpa using h)

private theorem component_demand_eq_leaves (G : Instance) (C : Shore G)
    (hC : C ∈ G.components) (h₂ : 2 ≤ C.card) :
    (∑ v ∈ C, G.terminalDemand v) = (G.leaves C).card := by
  have hsum (v : Fin G.n) (hv : v ∈ C) : G.terminalDemand v =
      if (G.cutFree {v}).card = 1 then 1 else 0 := by
    have h := component_vertex_degree_positive G C hC h₂ v hv
    unfold Instance.terminalDemand
    split <;> omega
  rw [sum_congr rfl hsum,sum_indicator_nat]
  rfl

private theorem leaf_nonempty_component_card (G : Instance) (C : Shore G)
    (hC : C ∈ G.components) (hL : (G.leaves C).Nonempty) :
    2 ≤ C.card := by
  obtain ⟨v,hv⟩ := hL
  have ⟨hvC,hvD⟩ := mem_filter.mp hv
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (G.cutFree {v}).card)
  have hsame := free_edge_sides_of_not_cut G C i (by simp [freeComponent_cut_empty G C hC])
  have hcut := (cutFree_mem_crosses G {v} i).mp hi
  have hsub : ({(G.free i).1,(G.free i).2} : Shore G) ⊆ C := by
    have hb : (G.free i).1 ∈ C ∧ (G.free i).2 ∈ C := by
      rcases hcut with h | h
      · have h₁ : (G.free i).1 ∈ C := mem_singleton.mp h.1 ▸ hvC
        exact ⟨h₁,hsame.mp h₁⟩
      · have h₂ : (G.free i).2 ∈ C := mem_singleton.mp h.1 ▸ hvC
        exact ⟨hsame.mpr h₂,h₂⟩
    exact insert_subset_iff.mpr ⟨hb.1,singleton_subset_iff.mpr hb.2⟩
  simpa [card_pair (free_loopless G i)] using card_le_card hsub

private theorem shorePreimage_saturated (G H : Instance) (π : Fin G.n → Fin H.n) (C : Shore G)
    (hs : ∀ a ∈ C, ∀ b, π a = π b → b ∈ C) :
    shorePreimage π (C.image π) = C := by
  ext v
  simp only [shorePreimage,mem_filter,mem_univ,true_and]
  constructor
  · intro hv
    obtain ⟨u,hu,h⟩ := mem_image.mp hv
    exact hs u hu v h
  · intro h
    exact mem_image.mpr ⟨v,h,rfl⟩

private theorem contraction_free_cut_card (G H : Instance) (π : Fin G.n → Fin H.n)
    (κ : Fin H.f → Fin G.f) (ι : Fin H.m → Fin G.m) (h : FreeContraction G H π κ ι)
    (U : Shore H) :
    (G.cutFree (shorePreimage π U)).card = (H.cutFree U).card := by
  let k : Fin H.f ↪ Fin G.f := ⟨κ,h.freeInj⟩
  have heq : G.cutFree (shorePreimage π U) = (H.cutFree U).map k :=
    contraction_cut G H π k G.free H.free h.freeEnds h.allFree U
  rw [heq,card_map]

private theorem contraction_cut_mass (G H : Instance) (π : Fin G.n → Fin H.n)
    (κ : Fin H.f → Fin G.f) (ι : Fin H.m → Fin G.m) (h : FreeContraction G H π κ ι)
    (x : Point G) (U : Shore H) :
    G.mass x (G.cutLinks (shorePreimage π U)) = H.mass (fun i => x (ι i)) (H.cutLinks U) := by
  let l : Fin H.m ↪ Fin G.m := ⟨ι,h.linkInj⟩
  have heq : G.cutLinks (shorePreimage π U) = (H.cutLinks U).map l :=
    contraction_cut G H π l G.link H.link h.linkEnds h.allLinks U
  rw [heq,Instance.mass,Instance.mass,sum_map]
  rfl

private theorem freeConnected_contraction_iff (G H : Instance) (π : Fin G.n → Fin H.n)
    (κ : Fin H.f → Fin G.f) (ι : Fin H.m → Fin G.m) (h : FreeContraction G H π κ ι)
    (a b : Fin G.n) :
    H.freeConnected univ (π a) (π b) ↔ G.freeConnected univ a b := by
  classical
  constructor
  · intro hc U ha hb
    by_contra hzero
    rw [inter_univ,not_nonempty_iff_eq_empty] at hzero
    have hs (u : Fin G.n) (hu : u ∈ U) (v : Fin G.n) (heq : π u = π v) : v ∈ U := by
      by_contra hv
      have hh := h.connectedFibers u v heq U hu hv
      simp [hzero] at hh
    have hpre := shorePreimage_saturated G H π U hs
    have ha' : π a ∈ U.image π := mem_image.mpr ⟨a,ha,rfl⟩
    have hb' : π b ∉ U.image π := by
      intro hh
      obtain ⟨v,hv,heq⟩ := mem_image.mp hh
      exact hb (hs v hv b heq)
    have ht := card_pos.mpr (hc _ ha' hb')
    rw [inter_univ, ← contraction_free_cut_card G H π κ ι h, hpre, hzero, card_empty] at ht
    omega
  · intro hc U ha hb
    let W := shorePreimage π U
    have ha' : a ∈ W := by simp [W,shorePreimage,ha]
    have hb' : b ∉ W := by simp [W,shorePreimage,hb]
    have ht := card_pos.mpr (hc W ha' hb')
    rw [inter_univ, contraction_free_cut_card G H π κ ι h U] at ht
    exact card_pos.mp (by simpa using ht)

private theorem freeComponent_contraction (G H : Instance) (π : Fin G.n → Fin H.n)
    (κ : Fin H.f → Fin G.f) (ι : Fin H.m → Fin G.m) (h : FreeContraction G H π κ ι)
    (a : Fin G.n) : (freeComponent G a).image π = freeComponent H (π a) := by
  ext v
  constructor
  · intro hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _,(freeConnected_contraction_iff G H π κ ι h a b).mpr
      (mem_filter.mp hb).2⟩
  · intro hv
    obtain ⟨b,rfl⟩ := h.onto v
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,
      (freeConnected_contraction_iff G H π κ ι h a b).mp (mem_filter.mp hv).2⟩,rfl⟩

private theorem component_saturated (G H : Instance) (π : Fin G.n → Fin H.n)
    (κ : Fin H.f → Fin G.f) (ι : Fin H.m → Fin G.m) (h : FreeContraction G H π κ ι)
    (C : Shore G) (hC : C ∈ G.components) :
    shorePreimage π (C.image π) = C := by
  apply shorePreimage_saturated G H π C
  intro a ha b heq
  have hconn := freeConnected_mono' G (subset_univ _) (h.connectedFibers a b heq)
  exact (component_mem_iff G C hC b).mpr
    (((component_mem_iff G C hC a).mp ha).trans ((freeComponent_eq_iff G a b).mpr hconn))

private theorem components_contraction_image (G H : Instance) (π : Fin G.n → Fin H.n)
    (κ : Fin H.f → Fin G.f) (ι : Fin H.m → Fin G.m) (h : FreeContraction G H π κ ι) :
    G.components.image (fun C => C.image π) = H.components := by
  ext U
  constructor
  · intro hU
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hU
    obtain ⟨a,_,rfl⟩ := mem_image.mp hC
    exact mem_image.mpr ⟨π a,mem_univ _,(freeComponent_contraction G H π κ ι h a).symm⟩
  · intro hU
    obtain ⟨v,_,rfl⟩ := mem_image.mp hU
    obtain ⟨a,rfl⟩ := h.onto v
    exact mem_image.mpr ⟨freeComponent G a,freeComponent_mem G a,freeComponent_contraction G H π κ ι h a⟩

private theorem sum_components_contraction {M : Type} [AddCommMonoid M]
    (G H : Instance) (π : Fin G.n → Fin H.n) (κ : Fin H.f → Fin G.f) (ι : Fin H.m → Fin G.m)
    (h : FreeContraction G H π κ ι) (f : Shore H → M) :
    (∑ D ∈ H.components, f D) = ∑ C ∈ G.components, f (C.image π) := by
  rw [← components_contraction_image G H π κ ι h]
  apply sum_image
  intro A hA B hB heq
  have hp := congrArg (shorePreimage π (G := G) (H := H)) heq
  rwa [component_saturated G H π κ ι h A hA, component_saturated G H π κ ι h B hB] at hp

private theorem contraction_residual_stats (G H : Instance) (x : Point G) (J : Purchase G)
    (π : Fin G.n → Fin H.n) (κ : Fin H.f → Fin G.f) (ι : Fin H.m → Fin G.m)
    (h : FreeContraction G H π κ ι)
    (hπ : ∀ a b, π a = π b ↔ G.freeConnected (G.protectedByPairs J) a b) :
    G.splitResidualLeafCount J = ∑ v, H.terminalDemand v ∧
      G.residualNonleafIncidence x J =
        ∑ v, if 2 ≤ (H.cutFree {v}).card then H.mass (fun i => x (ι i)) (H.cutLinks {v}) else 0 := by
  classical
  let φ (v : Fin H.n) := shorePreimage π ({v} : Shore H)
  have hφ : Function.Injective φ := fun _ _ h' =>
    singleton_injective ((shorePreimage_injective h.onto) h')
  have hcell (a : Fin G.n) : freeCell G (G.protectedByPairs J) a = φ (π a) := by
    ext b
    simp [freeCell,φ,shorePreimage,← hπ a b,eq_comm]
  have hset : G.contractedCells J = univ.image φ := by
    ext C
    constructor
    · intro hC
      obtain ⟨a,_,ha⟩ := mem_image.mp hC
      change freeCell G (G.protectedByPairs J) a = C at ha
      exact mem_image.mpr ⟨π a,mem_univ _,(hcell a).symm.trans ha⟩
    · intro hC
      obtain ⟨v,_,rfl⟩ := mem_image.mp hC
      obtain ⟨a,rfl⟩ := h.onto v
      exact mem_image.mpr ⟨a,mem_univ _,hcell a⟩
  have hf (v : Fin H.n) : (G.cutFree (φ v)).card = (H.cutFree {v}).card :=
    contraction_free_cut_card G H π κ ι h {v}
  have hm (v : Fin H.n) : G.mass x (G.cutLinks (φ v)) =
      H.mass (fun i => x (ι i)) (H.cutLinks {v}) :=
    contraction_cut_mass G H π κ ι h x {v}
  constructor
  · rw [Instance.splitResidualLeafCount,hset,sum_image (fun _ _ _ _ he => hφ he)]
    simp only [hf,Instance.terminalDemand]
  · rw [Instance.residualNonleafIncidence,sum_filter,hset,sum_image (fun _ _ _ _ he => hφ he)]
    simp only [hf,hm]

private theorem freePath_within_component (G : Instance) (C : Shore G) (hC : C ∈ G.components)
    {a b : Fin G.n} (ha : a ∈ C) (hb : b ∈ C) :
    G.freePathVertices a b ⊆ C := by
  intro v hv
  by_contra hn
  have hconn : G.freeConnected (univ.filter fun i =>
      (G.free i).1 ≠ v ∧ (G.free i).2 ≠ v) a b := by
    apply freeConnected_mono' G _ (freeWithin_connected_of_closed G C hC ha hb)
    intro i hi
    have ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,fun he => hn (he ▸ h₁),fun he => hn (he ▸ h₂)⟩
  rcases (mem_filter.mp hv).2 with h | h | h
  · exact hn (h.symm ▸ ha)
  · exact hn (h.symm ▸ hb)
  · exact h hconn

private theorem protected_within_treated (G : Instance) (x : Point G) (J : Purchase G)
    (hJ : ∀ e ∈ J, ∃ C ∈ G.components \ G.untreatedTrees x, e ∈ G.internal C)
    (i : Fin G.f) (hi : i ∈ G.protectedByPairs J) :
    ∃ C ∈ G.components \ G.untreatedTrees x, i ∈ freeWithin G C := by
  obtain ⟨e,he,h₁,h₂⟩ := (mem_filter.mp hi).2
  obtain ⟨C,hC,heC⟩ := hJ e he
  have hends := (mem_filter.mp heC).2
  have hs := freePath_within_component G C (mem_sdiff.mp hC).1 hends.1 hends.2
  exact ⟨C,hC,mem_filter.mpr ⟨mem_univ _,hs h₁,hs h₂⟩⟩

private theorem untreated_protected_cell_singleton (G : Instance) (x : Point G) (J : Purchase G)
    (hJ : ∀ e ∈ J, ∃ C ∈ G.components \ G.untreatedTrees x, e ∈ G.internal C)
    (C : Shore G) (hC : C ∈ G.untreatedTrees x)
    (a b : Fin G.n) (ha : a ∈ C) (h : G.freeConnected (G.protectedByPairs J) a b) :
    a = b := by
  by_contra heq
  obtain ⟨i,hi⟩ := h {a} (mem_singleton_self _) (by simpa [eq_comm] using heq)
  obtain ⟨D,hD,hiD⟩ := protected_within_treated G x J hJ i (mem_inter.mp hi).2
  have hn : C ≠ D := fun h => (mem_sdiff.mp hD).2 (h ▸ hC)
  have hd := component_disjoint_of_ne G C D (mem_filter.mp hC).1 (mem_sdiff.mp hD).1 hn
  have hDends := (mem_filter.mp hiD).2
  have hc := (cutFree_mem_crosses G {a} i).mp (mem_inter.mp hi).1
  have haD : a ∈ D := hc.elim (fun h => mem_singleton.mp h.1 ▸ hDends.1)
    (fun h => mem_singleton.mp h.1 ▸ hDends.2)
  exact disjoint_left.mp hd ha haD

private theorem contraction_untreated_demand (G H : Instance) (x : Point G) (J : Purchase G)
    (π : Fin G.n → Fin H.n) (κ : Fin H.f → Fin G.f) (ι : Fin H.m → Fin G.m)
    (h : FreeContraction G H π κ ι)
    (hπ : ∀ a b, π a = π b ↔ G.freeConnected (G.protectedByPairs J) a b)
    (hJ : ∀ e ∈ J, ∃ C ∈ G.components \ G.untreatedTrees x, e ∈ G.internal C)
    (C : Shore G) (hC : C ∈ G.untreatedTrees x) :
    (∑ v ∈ C.image π, H.terminalDemand v) = (G.leaves C).card := by
  have hInj (a b : Fin G.n) (ha : a ∈ C) (heq : π a = π b) : a = b :=
    untreated_protected_cell_singleton G x J hJ C hC a b ha ((hπ a b).mp heq)
  have hG := (mem_filter.mp hC).1
  have hnon := (mem_filter.mp hC).2.1.1
  have hcard := leaf_nonempty_component_card G C hG hnon
  rw [sum_image (fun a ha b _ he => hInj a b ha he), ← component_demand_eq_leaves G C hG hcard]
  apply sum_congr rfl
  intro a ha
  have heq : shorePreimage π ({π a} : Shore H) = {a} := by
    ext b
    simp only [shorePreimage,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun h => (hInj a b ha h.symm).symm,fun h => by rw [h]⟩
  have hd := contraction_free_cut_card G H π κ ι h {π a}
  rw [heq] at hd
  unfold Instance.terminalDemand
  rw [hd]

private theorem contraction_internal_mass (G H : Instance) (x : Point G) (J : Purchase G)
    (π : Fin G.n → Fin H.n) (κ : Fin H.f → Fin G.f) (ι : Fin H.m → Fin G.m)
    (h : FreeContraction G H π κ ι)
    (hπ : ∀ a b, π a = π b ↔ G.freeConnected (G.protectedByPairs J) a b)
    (C : Shore G) (hC : C ∈ G.components) :
    H.mass (fun i => x (ι i)) (H.internal (C.image π)) =
      G.mass x (G.internal C \ G.eliminatedLinks J) := by
  classical
  let l : Fin H.m ↪ Fin G.m := ⟨ι,h.linkInj⟩
  have hpre := component_saturated G H π κ ι h C hC
  have hmem (a : Fin G.n) : π a ∈ C.image π ↔ a ∈ C := by
    calc
      π a ∈ C.image π ↔ a ∈ shorePreimage π (C.image π) := by simp [shorePreimage]
      _ ↔ a ∈ C := by rw [hpre]
  have hI (e : Fin H.m) : ι e ∈ G.internal C ↔ e ∈ H.internal (C.image π) := by
    simp only [Instance.internal,mem_filter,mem_univ,true_and]
    rcases h.linkEnds e with he | he
    · rw [← he]
      simp [hmem]
    · rw [← he]
      simp [hmem,and_comm]
  have hSurvive := (surviving_mass_after_contraction G H x J π κ ι h hπ).2
  have heq : (H.internal (C.image π)).map l = G.internal C \ G.eliminatedLinks J := by
    ext e
    rw [mem_map,mem_sdiff]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(hI i).mpr hi,hSurvive i⟩
    · intro he
      have hn : π (G.link e).1 ≠ π (G.link e).2 := fun hp =>
        he.2 (mem_filter.mpr ⟨mem_univ _,(hπ _ _).mp hp⟩)
      obtain ⟨i,rfl⟩ := h.allLinks e hn
      exact ⟨i,(hI i).mp he.1,rfl⟩
  rw [← heq, Instance.mass, Instance.mass, sum_map]
  rfl

private theorem leaf_on_one_edge_shore (G : Instance) (C U : Shore G)
    (hC : C ∈ G.components) (hUC : U ⊆ C) (hU : (G.cutFree U).card = 1) :
    (U ∩ G.leaves C).Nonempty := by
  obtain ⟨i,hi⟩ := card_eq_one.mp hU
  have hic := (cutFree_mem_crosses G U i).mp (hi.symm ▸ mem_singleton_self i)
  have hnon : U.Nonempty := hic.elim (fun h => ⟨_,h.1⟩) (fun h => ⟨_,h.1⟩)
  have hc := free_edge_sides_of_not_cut G C i (by simp [freeComponent_cut_empty G C hC])
  have hends : (G.free i).1 ∈ C ∧ (G.free i).2 ∈ C :=
    hic.elim (fun h => ⟨hUC h.1,hc.mp (hUC h.1)⟩) (fun h => ⟨hc.mpr (hUC h.1),hUC h.1⟩)
  have hs : ({(G.free i).1,(G.free i).2} : Shore G) ⊆ C :=
    insert_subset_iff.mpr ⟨hends.1,singleton_subset_iff.mpr hends.2⟩
  have hcard : 2 ≤ C.card := by simpa [card_pair (free_loopless G i)] using card_le_card hs
  have hconn (a : Fin G.n) (ha : a ∈ U) (b : Fin G.n) (hb : b ∈ U) :
      G.freeConnected (freeWithin G U) a b := by
    have h := vertices_freeConnected G C hC (hUC ha) (hUC hb)
    have hpath := freePath_subset_bridge_side G U i hi h ha hb
    exact freeConnected_mono' G (fun j hj =>
      mem_filter.mpr ⟨mem_univ _,hpath (mem_filter.mp hj).2.1,hpath (mem_filter.mp hj).2.2⟩)
      (free_path_connects G h)
  have hlocal := card_freeWithin G U hnon hconn
  by_contra hnone
  have hl (v : Fin G.n) (hv : v ∈ U) : 2 ≤ (G.cutFree {v}).card := by
    have hpos := component_vertex_degree_positive G C hC hcard v (hUC hv)
    have hn : (G.cutFree {v}).card ≠ 1 := fun heq =>
      hnone ⟨v,mem_inter.mpr ⟨hv, mem_filter.mpr ⟨hUC hv,heq⟩⟩⟩
    omega
  have hsum := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul,sum_free_degrees,hU] at hsum
  change U.card * 2 ≤ 2 * (freeWithin G U).card + 1 at hsum
  omega

private theorem fundamental_cut_in_component (G : Instance) (C : Shore G)
    (hC : C ∈ G.components) (i : Fin G.f) (hi : i ∈ freeWithin G C) :
    ∃ U ⊆ C, G.cutFree U = {i} := by
  obtain ⟨W,hW⟩ := G.forest i
  refine ⟨W ∩ C,inter_subset_right,?_⟩
  ext e
  rw [cutFree_mem_crosses,mem_singleton]
  have hsame := free_edge_sides_of_not_cut G C e (by simp [freeComponent_cut_empty G C hC])
  by_cases h : (G.free e).1 ∈ C
  · have h₂ := hsame.mp h
    simpa [Instance.crosses,crossesShore,h,h₂] using hW e
  · have h₂ : (G.free e).2 ∉ C := fun h' => h (hsame.mpr h')
    have hn : e ≠ i := fun he => h (he.symm ▸ (mem_filter.mp hi).2.1)
    simp [Instance.crosses,crossesShore,h,h₂,hn]

private theorem leaf_connected_subset_extends (G : Instance) (x : Point G) (C S : Shore G)
    (hS : S ⊆ G.leaves C) (hconn : G.leafPairConnected x S) :
    ∃ D ∈ G.leafPairComponents x C, S ⊆ D := by
  classical
  let choices := (G.leaves C).powerset.filter fun U =>
    S ⊆ U ∧ G.leafPairConnected x U
  have hnon : choices.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hS,Subset.rfl,hconn⟩⟩
  obtain ⟨D,hD,hmax⟩ := exists_max_image choices Finset.card hnon
  have ⟨hpow,hsub,hconn⟩ := mem_filter.mp hD
  refine ⟨D,mem_filter.mpr ⟨hpow,hconn,?_⟩,hsub⟩
  intro U hUL hDU hU
  have hm := hmax U (mem_filter.mpr ⟨mem_powerset.mpr hUL,hsub.trans hDU,hU⟩)
  exact (eq_of_subset_of_card_le hDU hm).symm

private theorem supported_pair_in_leaf_component (G : Instance) (x : Point G) (C : Shore G)
    (e : Fin G.m) (he : e ∈ G.supportedLeafPairs x) (hn : e ∉ G.external)
    (hL : G.linkEnds e ⊆ G.leaves C) :
    ∃ D ∈ G.leafPairComponents x C, G.linkEnds e ⊆ D :=
  leaf_connected_subset_extends G x C _ hL (leafPairConnected_endpoints G x e he hn)

private theorem nondisplayed_sides_protect_free_edges (G : Instance) (J : Purchase G)
    (C S : Shore G) (hC : C ∈ G.components) (hS : S ⊆ G.leaves C)
    (hNo : ¬ ∃ U ⊆ C, U ∩ G.leaves C = S ∧ (G.cutFree U).card = 1)
    (hSTree : G.LinkTree S (J ∩ G.internal C ∩ G.internal S))
    (hTTree : G.LinkTree (G.leaves C \ S) (J ∩ G.internal C ∩ G.internal (G.leaves C \ S)))
    (hlinks : ∀ e ∈ J, G.freeConnected (G.protectedByPairs J) (G.link e).1 (G.link e).2) :
    freeWithin G C ⊆ G.protectedByPairs J := by
  classical
  intro i hi
  by_contra h
  obtain ⟨U,hUC,hcut⟩ := fundamental_cut_in_component G C hC i hi
  have hUcard : (G.cutFree U).card = 1 := by rw [hcut, card_singleton]
  have hVcard : (G.cutFree (C \ U)).card = 1 := by
    rw [cutFree_component_sdiff G C U hC hUC,hUcard]
  obtain ⟨a,ha⟩ := leaf_on_one_edge_shore G C U hC hUC hUcard
  obtain ⟨b,hb⟩ := leaf_on_one_edge_shore G C (C \ U) hC sdiff_subset hVcard
  have haU := (mem_inter.mp ha).1
  have haL := (mem_inter.mp ha).2
  have hbU := (mem_sdiff.mp (mem_inter.mp hb).1).2
  have hbL := (mem_inter.mp hb).2
  have same (D : Shore G) (hD : G.LinkTree D (J ∩ G.internal C ∩ G.internal D))
      (v w : Fin G.n) (hv : v ∈ D) (hw : w ∈ D) : v ∈ U ↔ w ∈ U := by
    have hc := linkTree_free_connected G (G.protectedByPairs J) D _ hD
      (fun e he => hlinks e (mem_inter.mp (mem_inter.mp he).1).1) v w hv hw
    by_contra hn
    have ht := freeConnected_cut_nonempty G _ hc U ((crosses_iff_mem_disagrees G U (v,w)).mpr hn)
    rw [hcut] at ht
    obtain ⟨j,hj⟩ := ht
    exact h (mem_singleton.mp (mem_inter.mp hj).1 ▸ (mem_inter.mp hj).2)
  by_cases haS : a ∈ S
  · have hSU : S ⊆ U := fun v hv => (same S hSTree a v haS hv).mp haU
    have hbT : b ∈ G.leaves C \ S := mem_sdiff.mpr ⟨hbL,fun hbS => hbU (hSU hbS)⟩
    apply hNo
    refine ⟨U,hUC,?_,hUcard⟩
    apply Subset.antisymm
    · intro v hv
      by_contra hvS
      have hvT : v ∈ G.leaves C \ S := mem_sdiff.mpr ⟨(mem_inter.mp hv).2,hvS⟩
      exact hbU ((same _ hTTree v b hvT hbT).mp (mem_inter.mp hv).1)
    · exact fun v hv => mem_inter.mpr ⟨hSU hv,hS hv⟩
  · have haT : a ∈ G.leaves C \ S := mem_sdiff.mpr ⟨haL,haS⟩
    have hTU : G.leaves C \ S ⊆ U := fun v hv => (same _ hTTree a v haT hv).mp haU
    have hbS : b ∈ S := by
      by_contra hn
      exact hbU (hTU (mem_sdiff.mpr ⟨hbL,hn⟩))
    apply hNo
    refine ⟨C \ U,sdiff_subset,?_,hVcard⟩
    apply Subset.antisymm
    · intro v hv
      by_contra hvS
      exact (mem_sdiff.mp (mem_inter.mp hv).1).2 (hTU (mem_sdiff.mpr ⟨(mem_inter.mp hv).2,hvS⟩))
    · intro v hv
      have hvU : v ∉ U := fun h' => hbU ((same S hSTree v b hv hbS).mp h')
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp (hS hv)).1,hvU⟩,hS hv⟩

private theorem preprocessing_protected_links_connect (G : Instance) (x : Point G) (J : Purchase G)
    (hJ : ∀ e ∈ J, ∃ C ∈ G.components \ G.untreatedTrees x, e ∈ G.internal C)
    (e : Fin G.m) (he : e ∈ J) :
    G.freeConnected (G.protectedByPairs J) (G.link e).1 (G.link e).2 := by
  obtain ⟨C,hC,heC⟩ := hJ e he
  exact protected_link_connected G J e he (internal_ends_freeConnected G C (mem_sdiff.mp hC).1 e heC)

private theorem preprocessing_eliminates_supported_pairs (G : Instance) (x : Point G) (J : Purchase G)
    (hprep : G.LeafPreprocessing x J)
    (hJ : ∀ e ∈ J, ∃ C ∈ G.components \ G.untreatedTrees x, e ∈ G.internal C)
    (C : Shore G) (hC : C ∈ G.components \ G.untreatedTrees x)
    (e : Fin G.m) (heC : e ∈ G.internal C) (hx : 0 < x e) (heL : G.linkEnds e ⊆ G.allFreeLeaves) :
    e ∈ G.eliminatedLinks J := by
  classical
  have hlinks := preprocessing_protected_links_connect G x J hJ
  have hc := (mem_sdiff.mp hC).1
  have ht := hprep.2 C hc
  dsimp only at ht
  rw [ite_eq_right (mem_sdiff.mp hC).2] at ht
  have hL : G.linkEnds e ⊆ G.leaves C := fun v hv =>
    (leaf_mem_iff G C v).mpr ⟨(internal_iff_end_subset G C e).mp heC hv,heL hv⟩
  have hs : e ∈ G.supportedLeafPairs x := mem_filter.mpr ⟨mem_univ _,hx,heL⟩
  have hn : e ∉ G.external := fun h => (mem_filter.mp h).2 (internal_ends_freeConnected G C hc e heC)
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have hends (D : Shore G) (hD : G.linkEnds e ⊆ D) :
      (G.link e).1 ∈ D ∧ (G.link e).2 ∈ D := (mem_filter.mp ((internal_iff_end_subset G D e).mpr hD)).2
  by_cases hConn : G.leafPairConnected x (G.leaves C)
  · rw [ite_eq_right (not_not.mpr hConn)] at ht
    by_cases hShow : Even (G.leaves C).card ∧ ¬ G.DisplaysLeafBipartitions x C
    · rw [ite_eq_left hShow] at ht
      obtain ⟨S,hS,_,_,hNo,_,hSTree,hTTree⟩ := ht
      have hF := nondisplayed_sides_protect_free_edges G J C S hc hS hNo hSTree hTTree hlinks
      exact freeConnected_mono' G hF
        (freeWithin_connected_of_closed G C hc (mem_filter.mp heC).2.1 (mem_filter.mp heC).2.2)
    · rw [ite_eq_right hShow] at ht
      exact linkTree_free_connected G _ _ _ ht (fun i hi => hlinks i (mem_inter.mp hi).1)
        _ _ (hends _ hL).1 (hends _ hL).2
  · rw [ite_eq_left hConn] at ht
    obtain ⟨D,hD,heD⟩ := supported_pair_in_leaf_component G x C e hs hn hL
    exact linkTree_free_connected G _ _ _ (ht D hD)
      (fun i hi => hlinks i (mem_inter.mp (mem_inter.mp hi).1).1)
      _ _ (hends _ heD).1 (hends _ heD).2

private theorem sum_over_components {M : Type} [AddCommMonoid M] (G : Instance)
    (f : Fin G.n → M) :
    (∑ v, f v) = ∑ C ∈ G.components, ∑ v ∈ C, f v := by
  have hdisj : (↑G.components : Set (Shore G)).PairwiseDisjoint id :=
    fun C hC D hD hn => component_disjoint_of_ne G C D hC hD hn
  have hUnion : G.components.biUnion id = univ := eq_univ_of_forall fun v =>
    mem_biUnion.mpr ⟨freeComponent G v,freeComponent_mem G v,freeComponent_self G v⟩
  calc
    (∑ v, f v) = ∑ v ∈ G.components.biUnion id, f v := by rw [hUnion]
    _ = _ := sum_biUnion hdisj

private theorem preprocessed_internal_mass_le_nonleaf (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (J : Purchase G) (hprep : G.LeafPreprocessing x J)
    (hJ : ∀ e ∈ J, ∃ C ∈ G.components \ G.untreatedTrees x, e ∈ G.internal C)
    (C : Shore G) (hC : C ∈ G.components \ G.untreatedTrees x) :
    G.mass x (G.internal C \ G.eliminatedLinks J) ≤ G.treeInternalNonleafMass x C := by
  classical
  let E := G.internal C \ G.eliminatedLinks J
  let P := E.filter fun e => 0 < x e
  have hmass : G.mass x P = G.mass x E := by
    apply sum_subset (filter_subset _ _)
    intro e he hn
    exact le_antisymm (not_lt.mp (fun h => hn (mem_filter.mpr ⟨he,h⟩))) (base_boxes G x hx e).1
  have hs : P ⊆ (G.internal C).filter (fun e => ¬ G.linkEnds e ⊆ G.allFreeLeaves) := by
    intro e he
    obtain ⟨heE,hpos⟩ := mem_filter.mp he
    obtain ⟨heC,hen⟩ := mem_sdiff.mp heE
    exact mem_filter.mpr ⟨heC,fun hl =>
      hen (preprocessing_eliminates_supported_pairs G x J hprep hJ C hC e heC hpos hl)⟩
  rw [show G.internal C \ G.eliminatedLinks J = E from rfl, ← hmass]
  exact sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => (base_boxes G x hx e).1)

/-- Contracting the preprocessing purchases gives the two residual bounds
(B3). The degree deficit counts both leaves of an isolate after its split. -/
theorem leaf_preprocessing_residual_bounds (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (hk : 2 ≤ G.components.card) (J : Purchase G) (hprep : G.LeafPreprocessing x J)
    (hJ : ∀ e ∈ J, ∃ C ∈ G.components \ G.untreatedTrees x, e ∈ G.internal C) :
    let treated := G.components \ G.untreatedTrees x
    let g := ∑ C ∈ treated, (G.mass x (G.cutLinks C) - 2)
    let u := G.leafInternalNonleafMass x
    let W := G.mass x (G.eliminatedLinks J)
    (2 * (G.cost x - W) - G.splitResidualLeafCount J ≤ G.untreatedSurplus x + g + 2 * u) ∧
    G.residualNonleafIncidence x J ≤ G.untreatedSurplus x + g + 2 * u := by
  classical
  dsimp only
  obtain ⟨H,π,κ,ι,h,hπ⟩ := free_subforest_contraction G (G.protectedByPairs J) hk
  let y : Point H := fun i => x (ι i)
  have hy : H.BaseFeasible y := (free_contraction_lifts_rows G H π κ ι h).2.1 x hx
  let f (v : Fin H.n) : ℚ := H.mass y (H.cutLinks {v}) - H.terminalDemand v
  have hf (v : Fin H.n) : 0 ≤ f v := sub_nonneg.mpr (terminalDemand_le_mass H y hy v)
  have hvalue (D : Shore H) :
      (∑ v ∈ D, f v) = 2 * H.mass y (H.internal D) + H.mass y (H.cutLinks D) -
        ((∑ v ∈ D, H.terminalDemand v : ℕ) : ℚ) := by
    simp only [f,sum_sub_distrib,sum_singleton_mass_internal_cut,Nat.cast_sum]
  have hstats := contraction_residual_stats G H x J π κ ι h hπ
  have hcost := (surviving_mass_after_contraction G H x J π κ ι h hπ).1
  have htotal : 2 * (G.cost x - G.mass x (G.eliminatedLinks J)) -
      G.splitResidualLeafCount J = ∑ v, f v := by
    rw [hstats.1,← hcost,hvalue]
    have hI : H.internal univ = univ := by ext i; simp [Instance.internal]
    have hC : H.cutLinks univ = ∅ := by
      ext i
      simp [cutLinks_mem_crosses,Instance.crosses,crossesShore]
    simp [hI,hC,Instance.mass,Instance.cost,y]
  let allowance (C : Shore G) :=
    if C ∈ G.untreatedTrees x then G.leafSurplus x C else G.mass x (G.cutLinks C) - 2
  have hlocal (C : Shore G) (hC : C ∈ G.components) :
      (∑ v ∈ C.image π, f v) ≤ allowance C + 2 * G.treeInternalNonleafMass x C := by
    have hcut : H.mass y (H.cutLinks (C.image π)) = G.mass x (G.cutLinks C) := by
      have hv := contraction_cut_mass G H π κ ι h x (C.image π)
      rw [component_saturated G H π κ ι h C hC] at hv
      exact hv.symm
    rw [hvalue,hcut,contraction_internal_mass G H x J π κ ι h hπ C hC]
    have ha : allowance C =
        if C ∈ G.untreatedTrees x then G.leafSurplus x C else G.mass x (G.cutLinks C) - 2 := rfl
    rw [ha]
    by_cases hu : C ∈ G.untreatedTrees x
    · rw [contraction_untreated_demand G H x J π κ ι h hπ hJ C hu,ite_eq_left hu]
      have hr : G.mass x (G.internal C \ G.eliminatedLinks J) ≤ G.mass x (G.internal C) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ => (base_boxes G x hx e).1)
      have hn : 0 ≤ G.treeInternalNonleafMass x C := sum_nonneg fun e _ => (base_boxes G x hx e).1
      unfold Instance.leafSurplus
      linarith
    · have hC' : C.image π ∈ H.components := by
        rw [← components_contraction_image G H π κ ι h]
        exact mem_image.mpr ⟨C,hC,rfl⟩
      have hn : (2 : ℚ) ≤ ((∑ v ∈ C.image π, H.terminalDemand v : ℕ) : ℚ) := by
        exact_mod_cast component_demand_at_least_two H _ hC'
      have hr := preprocessed_internal_mass_le_nonleaf G x hx J hprep hJ C (mem_sdiff.mpr ⟨hC,hu⟩)
      rw [ite_eq_right hu]
      linarith
  have hselected : G.components.filter (· ∈ G.untreatedTrees x) = G.untreatedTrees x := by
    ext C
    rw [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  have hunselected : G.components.filter (· ∉ G.untreatedTrees x) = G.components \ G.untreatedTrees x := by
    ext C
    simp
  have hAllow :
      (∑ C ∈ G.components, allowance C) = G.untreatedSurplus x +
        ∑ C ∈ G.components \ G.untreatedTrees x, (G.mass x (G.cutLinks C) - 2) := by
    unfold allowance
    rw [sum_ite,hselected,hunselected]
    rfl
  have hbound : (∑ v, f v) ≤ G.untreatedSurplus x +
      (∑ C ∈ G.components \ G.untreatedTrees x, (G.mass x (G.cutLinks C) - 2)) +
        2 * G.leafInternalNonleafMass x := by
    rw [sum_over_components H f,sum_components_contraction G H π κ ι h]
    have hs := sum_le_sum hlocal
    rw [sum_add_distrib,← mul_sum,hAllow] at hs
    exact hs
  refine ⟨htotal ▸ hbound,?_⟩
  rw [hstats.2]
  refine le_trans ?_ hbound
  apply sum_le_sum
  intro v _
  by_cases hv : 2 ≤ (H.cutFree {v}).card
  · simp only [ite_eq_left hv]
    change H.mass y (H.cutLinks {v}) ≤ H.mass y (H.cutLinks {v}) - H.terminalDemand v
    rw [Instance.terminalDemand,Nat.sub_eq_zero_of_le hv,Nat.cast_zero,sub_zero]
  · simpa only [ite_eq_right hv] using hf v


/-! ### Purchase accounting before the port-test charge -/

private theorem leafPairComponents_cover (G : Instance) (x : Point G) (C : Shore G) :
    (G.leafPairComponents x C).biUnion id = G.leaves C := by
  ext v
  rw [mem_biUnion]
  constructor
  · rintro ⟨D,hD,hv⟩
    exact mem_powerset.mp (mem_filter.mp hD).1 hv
  · intro hv
    have hconn : G.leafPairConnected x {v} := by
      refine ⟨singleton_nonempty _,?_⟩
      intro S hS hnon hne
      obtain ⟨w,hw⟩ := hnon
      have he := mem_singleton.mp (hS hw)
      exact (hne (Subset.antisymm hS (singleton_subset_iff.mpr (he ▸ hw)))).elim
    obtain ⟨D,hD,hVD⟩ := leaf_connected_subset_extends G x C {v}
      (singleton_subset_iff.mpr hv) hconn
    exact ⟨D,hD,hVD (mem_singleton_self _)⟩

private theorem card_preprocessing_disconnected (G : Instance) (x : Point G) (C : Shore G)
    (K : Purchase G) (hK : K ⊆ G.internal C) (hs : K ⊆ G.supportedLeafPairs x \ G.external)
    (hTrees : ∀ D ∈ G.leafPairComponents x C, G.LinkTree D (K ∩ G.internal D)) :
    K.card + (G.leafPairComponents x C).card = (G.leaves C).card := by
  classical
  let parts := G.leafPairComponents x C
  have hcov : K = parts.biUnion (fun D => K ∩ G.internal D) := by
    ext e
    constructor
    · intro he
      have hse := mem_sdiff.mp (hs he)
      have hl (v : Fin G.n) (hv : v ∈ G.linkEnds e) : v ∈ G.leaves C :=
        (leaf_mem_iff G C v).mpr ⟨(internal_iff_end_subset G C e).mp (hK he) hv,
          (mem_filter.mp hse.1).2.2 hv⟩
      obtain ⟨D,hD,hEnd⟩ := supported_pair_in_leaf_component G x C e hse.1 hse.2 hl
      exact mem_biUnion.mpr ⟨D,hD,mem_inter.mpr ⟨he,(internal_iff_end_subset G D e).mpr hEnd⟩⟩
    · rintro he
      obtain ⟨_,_,ht⟩ := mem_biUnion.mp he
      exact (mem_inter.mp ht).1
  have hd : (↑parts : Set (Shore G)).PairwiseDisjoint id :=
    fun A hA B hB hn => leafPairComponents_disjoint G x C A B hA hB hn
  have hdK : (↑parts : Set (Shore G)).PairwiseDisjoint (fun D => K ∩ G.internal D) :=
    fun A hA B hB hn => Disjoint.mono inter_subset_right inter_subset_right
      (internal_shores_disjoint G (leafPairComponents_disjoint G x C A B hA hB hn))
  have hsum : ∑ D ∈ parts, ((K ∩ G.internal D).card + 1) = ∑ D ∈ parts, D.card :=
    sum_congr rfl (fun D hD => (hTrees D hD).2.1)
  have hparts : (∑ D ∈ parts, D.card) = (G.leaves C).card := by
    have ht : (parts.biUnion id).card = ∑ D ∈ parts, D.card := card_biUnion hd
    have he : parts.biUnion id = G.leaves C := leafPairComponents_cover G x C
    rw [he] at ht
    exact ht.symm
  rw [sum_add_distrib,← card_biUnion hdK,← hcov, sum_const, nsmul_eq_mul, mul_one, hparts] at hsum
  exact hsum

private theorem disconnected_leaves_at_least_two_components (G : Instance) (x : Point G) (C : Shore G)
    (hn : ¬ G.leafPairConnected x (G.leaves C)) (hL : (G.leaves C).Nonempty) :
    2 ≤ (G.leafPairComponents x C).card := by
  have hparts : (G.leafPairComponents x C).Nonempty := by
    rw [← leafPairComponents_cover G x C] at hL
    obtain ⟨v,hv⟩ := hL
    obtain ⟨D,hD,_⟩ := mem_biUnion.mp hv
    exact ⟨D,hD⟩
  by_contra h
  have hcard : (G.leafPairComponents x C).card = 1 := by
    have := card_pos.mpr hparts
    omega
  obtain ⟨D,hD⟩ := card_eq_one.mp hcard
  have h := leafPairComponents_cover G x C
  rw [hD] at h
  have he : D = G.leaves C := by simpa using h
  have ht : D ∈ G.leafPairComponents x C := hD.symm ▸ mem_singleton_self D
  exact hn (he ▸ (mem_filter.mp ht).2.1)

private theorem card_preprocessing_two_sides (G : Instance) (L S : Shore G) (K : Purchase G)
    (hS : S ⊆ L) (heq : K = (K ∩ G.internal S) ∪ (K ∩ G.internal (L \ S)))
    (h₁ : G.LinkTree S (K ∩ G.internal S))
    (h₂ : G.LinkTree (L \ S) (K ∩ G.internal (L \ S))) :
    K.card + 2 = L.card := by
  have hd := internal_shores_disjoint G
    (disjoint_left.mpr (fun _ hs ht => (mem_sdiff.mp ht).2 hs) : Disjoint S (L \ S))
  have hd' : Disjoint (K ∩ G.internal S) (K ∩ G.internal (L \ S)) :=
    Disjoint.mono inter_subset_right inter_subset_right hd
  have hK := congrArg Finset.card heq
  rw [card_union_of_disjoint hd'] at hK
  have hS₁ := h₁.2.1
  have hS₂ := h₂.2.1
  have hCount := card_sdiff_add_card_eq_card hS
  omega

/-- The charge for a processed tree that passes the structural and surplus
tests but fails the matching-port test. -/
noncomputable def preprocessingPortCharge (G : Instance) (x : Point G) (C : Shore G) : ℚ :=
  if G.leafPairConnected x (G.leaves C) ∧ Even (G.leaves C).card ∧
      G.DisplaysLeafBipartitions x C ∧ G.leafSurplus x C + 6 * G.treeInternalNonleafMass x C < 1 ∧
      ¬ G.PassesPortTest x C
    then 1 - G.leafSurplus x C else 0

private theorem preprocessingPortCharge_nonneg (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (C : Shore G) : 0 ≤ preprocessingPortCharge G x C := by
  unfold preprocessingPortCharge
  split
  · rename_i h
    have hn : 0 ≤ G.treeInternalNonleafMass x C := sum_nonneg fun e _ => (base_boxes G x hx e).1
    linarith [h.2.2.2.1]
  · exact le_rfl

private theorem preprocessing_local_purchase_bound (G : Instance) (x : Point G)
    (hx : G.HalfFeasible x) (hk : 2 ≤ G.components.card)
    (J : Purchase G) (hprep : G.LeafPreprocessing x J)
    (C : Shore G) (hC : C ∈ G.components \ G.untreatedTrees x) :
    ((J ∩ G.internal C).card : ℚ) ≤
      2 * G.mass x (G.internal C) + 2 * (G.mass x (G.cutLinks C) - 2) +
        6 * G.treeInternalNonleafMass x C + preprocessingPortCharge G x C := by
  classical
  let K := J ∩ G.internal C
  let L := G.leaves C
  let w := G.mass x (G.internal C)
  let e := G.mass x (G.cutLinks C)
  let u := G.treeInternalNonleafMass x C
  let c := preprocessingPortCharge G x C
  change (K.card : ℚ) ≤ 2 * w + 2 * (e - 2) + 6 * u + c
  have hb := half_base G x hx
  have hC' := (mem_sdiff.mp hC).1
  have hn := (mem_sdiff.mp hC).2
  have hh := hprep.2 C hC'
  change leafPreprocessingAt G x C K at hh
  unfold leafPreprocessingAt at hh
  dsimp only at hh
  rw [ite_eq_right hn] at hh
  have hW : 0 ≤ w := sum_nonneg fun j _ => (base_boxes G x hb j).1
  have hE : 2 ≤ e := (leaf_exterior_mass G x hb hk).1 C hC'
  have hU : 0 ≤ u := sum_nonneg fun j _ => (base_boxes G x hb j).1
  have hCharge : 0 ≤ c := preprocessingPortCharge_nonneg G x hb C
  have ⟨hSurplus,hOdd⟩ := leaf_component_mass G x hx hk C hC'
  have hLeaf : (L.card : ℚ) ≤ 2 * w + e := by
    unfold Instance.leafSurplus at hSurplus
    linarith
  by_cases hconn : G.leafPairConnected x L
  · rw [ite_eq_right (not_not.mpr hconn)] at hh
    by_cases hShow : Even L.card ∧ ¬ G.DisplaysLeafBipartitions x C
    · rw [ite_eq_left hShow] at hh
      obtain ⟨S,hS,_,_,_,heq,h₁,h₂⟩ := hh
      have hs : (K.card : ℚ) + 2 = L.card := by
        exact_mod_cast card_preprocessing_two_sides G L S K hS heq h₁ h₂
      linarith
    · rw [ite_eq_right hShow] at hh
      have hcard : (K.card : ℚ) + 1 = L.card := by exact_mod_cast hh.2.1
      by_cases hEven : Even L.card
      · have hDisplays : G.DisplaysLeafBipartitions x C := not_not.mp (fun h => hShow ⟨hEven,h⟩)
        by_cases hSmall : G.leafSurplus x C + 6 * u < 1
        · have hPort : ¬ G.PassesPortTest x C := fun h =>
            hn (mem_filter.mpr ⟨hC',hconn,hEven,hDisplays,hSmall,h⟩)
          have hc : c = 1 - G.leafSurplus x C := by
            unfold c preprocessingPortCharge
            rw [ite_eq_left (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨hconn,hEven,hDisplays,hSmall,hPort⟩)]
          unfold Instance.leafSurplus at hc
          linarith
        · have hs : 1 ≤ G.leafSurplus x C + 6 * u := not_lt.mp hSmall
          unfold Instance.leafSurplus at hs
          linarith
      · have odd : Odd L.card := Nat.not_even_iff_odd.mp hEven
        have hs : ((L.card : ℚ) + 3) / 2 ≤ w + e := hOdd odd
        linarith
  · rw [ite_eq_left hconn] at hh
    have ht := card_preprocessing_disconnected G x C K inter_subset_right
      (fun _ h => hprep.1 (mem_inter.mp h).1) hh
    change K.card + (G.leafPairComponents x C).card = L.card at ht
    by_cases hL : L.Nonempty
    · have hc := disconnected_leaves_at_least_two_components G x C hconn hL
      have hcard : (K.card : ℚ) + 2 ≤ L.card := by
        exact_mod_cast (show K.card + 2 ≤ L.card by omega)
      linarith
    · have hzero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hL)
      have hk₀ : K.card = 0 := by omega
      rw [hk₀,Nat.cast_zero]
      linarith

/-- All preprocessing purchases are paid for by eliminated mass, processed-tree
excess, nonleaf mass, and the explicit final port-test charges. -/
theorem leaf_preprocessing_purchase_bound (G : Instance) (x : Point G)
    (hx : G.HalfFeasible x) (hk : 2 ≤ G.components.card)
    (J : Purchase G) (hprep : G.LeafPreprocessing x J)
    (hJ : ∀ e ∈ J, ∃ C ∈ G.components \ G.untreatedTrees x, e ∈ G.internal C) :
    let treated := G.components \ G.untreatedTrees x
    let g := ∑ C ∈ treated, (G.mass x (G.cutLinks C) - 2)
    (J.card : ℚ) ≤ 2 * G.mass x (G.eliminatedLinks J) + 2 * g +
      8 * G.leafInternalNonleafMass x + ∑ C ∈ treated, preprocessingPortCharge G x C := by
  classical
  dsimp only
  let T := G.components \ G.untreatedTrees x
  let E := G.eliminatedLinks J
  let K (C : Shore G) := J ∩ G.internal C
  let u (C : Shore G) := G.treeInternalNonleafMass x C
  let g := ∑ C ∈ T, (G.mass x (G.cutLinks C) - 2)
  let charge := ∑ C ∈ T, preprocessingPortCharge G x C
  change (J.card : ℚ) ≤ 2 * G.mass x E + 2 * g + 8 * G.leafInternalNonleafMass x + charge
  have hb := half_base G x hx
  have hpos (e : Fin G.m) : 0 ≤ x e := (base_boxes G x hb e).1
  have hd : (↑T : Set (Shore G)).PairwiseDisjoint G.internal :=
    fun C hC D hD hn => internal_shores_disjoint G
      (component_disjoint_of_ne G C D (mem_sdiff.mp hC).1 (mem_sdiff.mp hD).1 hn)
  have hkdisj : (↑T : Set (Shore G)).PairwiseDisjoint K :=
    fun C hC D hD hn => Disjoint.mono inter_subset_right inter_subset_right (hd hC hD hn)
  have hcov : T.biUnion K = J := by
    ext e
    rw [mem_biUnion]
    exact ⟨fun ⟨_,_,he⟩ => (mem_inter.mp he).1,
      fun he => by
        obtain ⟨C,hC,heC⟩ := hJ e he
        exact ⟨C,hC,mem_inter.mpr ⟨he,heC⟩⟩⟩
  have hJcard : (J.card : ℚ) = ∑ C ∈ T, ((K C).card : ℚ) := by
    rw [← hcov, card_biUnion hkdisj,Nat.cast_sum]
  have hElim :
      (∑ C ∈ T, G.mass x (G.internal C ∩ E)) ≤ G.mass x E := by
    have hdisj : (↑T : Set (Shore G)).PairwiseDisjoint (fun C => G.internal C ∩ E) :=
      fun C hC D hD hn => Disjoint.mono inter_subset_left inter_subset_left (hd hC hD hn)
    unfold Instance.mass
    rw [← sum_biUnion hdisj]
    exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr (fun _ _ => inter_subset_right))
      (fun e _ _ => hpos e)
  have hMass (C : Shore G) (hC : C ∈ T) :
      G.mass x (G.internal C) ≤ G.mass x (G.internal C ∩ E) + u C := by
    have heq : G.internal C \ (G.internal C ∩ E) = G.internal C \ E := by
      ext i
      simp only [mem_sdiff,mem_inter]
      tauto
    have hd := sum_sdiff (f := x) (inter_subset_left : G.internal C ∩ E ⊆ G.internal C)
    rw [heq] at hd
    change G.mass x (G.internal C \ E) + G.mass x (G.internal C ∩ E) = G.mass x (G.internal C) at hd
    have hs := preprocessed_internal_mass_le_nonleaf G x hb J hprep hJ C hC
    change G.mass x (G.internal C \ E) ≤ u C at hs
    linarith
  have hInt : (∑ C ∈ T, G.mass x (G.internal C)) ≤ G.mass x E + ∑ C ∈ T, u C := by
    have hs := sum_le_sum hMass
    rw [sum_add_distrib] at hs
    linarith
  have hu : (∑ C ∈ T, u C) ≤ G.leafInternalNonleafMass x :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun C _ _ => sum_nonneg fun e _ => hpos e)
  have hcost := sum_le_sum (fun C hC => preprocessing_local_purchase_bound G x hx hk J hprep C hC)
  simp only [sum_add_distrib,← mul_sum] at hcost
  change (∑ C ∈ T, ((K C).card : ℚ)) ≤
    2 * (∑ C ∈ T, G.mass x (G.internal C)) + 2 * g + 6 * (∑ C ∈ T, u C) + charge at hcost
  rw [← hJcard] at hcost
  linarith

/-- The two residual bounds and all other purchase costs in (B2)–(B3) follow
once the total final port-test charge is bounded. -/
theorem leaf_preprocessing_bounds_from_port_charge (G : Instance) (x : Point G)
    (hx : G.HalfFeasible x) (hk : 3 ≤ G.components.card)
    (hPort : (∑ C ∈ G.components \ G.untreatedTrees x, preprocessingPortCharge G x C) ≤
      2 * G.leafExteriorExcess x) :
    let treated := G.components \ G.untreatedTrees x
    let g := ∑ C ∈ treated, (G.mass x (G.cutLinks C) - 2)
    let u := G.leafInternalNonleafMass x
    ∃ J : Finset (Fin G.m),
      G.LeafPreprocessing x J ∧
      J ⊆ G.supportedLeafPairs x ∧ (∀ e ∈ J, ∃ C ∈ treated, e ∈ G.internal C) ∧
      let W := G.mass x (G.eliminatedLinks J)
      (J.card : ℚ) ≤ 2*W + 2*g + 2*G.leafExteriorExcess x + 8*u ∧
      2*(G.cost x - W) - G.splitResidualLeafCount J ≤ G.untreatedSurplus x + g + 2*u ∧
      G.residualNonleafIncidence x J ≤ G.untreatedSurplus x + g + 2*u := by
  obtain ⟨J,hprep,hsupp,hJ⟩ := leaf_preprocessing_exists G x
  have hk' : 2 ≤ G.components.card := by omega
  have hcost := leaf_preprocessing_purchase_bound G x hx hk' J hprep hJ
  have hResidual := leaf_preprocessing_residual_bounds G x (half_base G x hx) hk' J hprep hJ
  exact ⟨J,hprep,hsupp,hJ,by linarith,hResidual.1,hResidual.2⟩


private theorem freePath_subset_cell (G : Instance) (F : Finset (Fin G.f)) {a b : Fin G.n}
    (hc : G.freeConnected F a b) : G.freePathVertices a b ⊆ freeCell G F a := by
  intro v hv
  let D := freeCell G F a
  have haD : a ∈ D := mem_filter.mpr ⟨mem_univ _,freeConnected_refl G a⟩
  have hbD : b ∈ D := mem_filter.mpr ⟨mem_univ _,hc⟩
  by_contra hn
  have hconn : G.freeConnected (univ.filter fun i =>
      (G.free i).1 ≠ v ∧ (G.free i).2 ≠ v) a b := by
    intro U ha hb
    obtain ⟨e,he⟩ := hc (U ∩ D) (mem_inter.mpr ⟨ha,haD⟩)
      (fun h => hb (mem_inter.mp h).1)
    have heF := (mem_inter.mp he).2
    have hcross := (cutFree_mem_crosses G (U ∩ D) e).mp (mem_inter.mp he).1
    have hsides : (G.free e).1 ∈ D ↔ (G.free e).2 ∈ D := by
      have hf := freeLabel_connects G F e heF
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,
          freeConnected_trans G (mem_filter.mp h).2 hf⟩,
        fun h => mem_filter.mpr ⟨mem_univ _,
          freeConnected_trans G (mem_filter.mp h).2 (freeConnected_symm G hf)⟩⟩
    have hboth : (G.free e).1 ∈ D ∧ (G.free e).2 ∈ D := hcross.elim
      (fun h => ⟨(mem_inter.mp h.1).2,hsides.mp (mem_inter.mp h.1).2⟩)
      (fun h => ⟨hsides.mpr (mem_inter.mp h.1).2,(mem_inter.mp h.1).2⟩)
    have hU : G.crosses U (G.free e) := by
      simpa [Instance.crosses,crossesShore,hboth.1,hboth.2] using hcross
    exact ⟨e,mem_inter.mpr ⟨(cutFree_mem_crosses G U e).mpr hU,
      mem_filter.mpr ⟨mem_univ _,fun h => hn (h ▸ hboth.1),fun h => hn (h ▸ hboth.2)⟩⟩⟩
  rcases (mem_filter.mp hv).2 with h | h | h
  · exact hn (h.symm ▸ haD)
  · exact hn (h.symm ▸ hbD)
  · exact h hconn

private theorem freePath_induced_connected (G : Instance) {a b : Fin G.n}
    (hc : G.freeConnected univ a b) :
    ∀ v ∈ G.freePathVertices a b, ∀ w ∈ G.freePathVertices a b,
      G.freeConnected (freeWithin G (G.freePathVertices a b)) v w := by
  have ht : G.freeConnected (freeWithin G (G.freePathVertices a b)) a b := free_path_connects G hc
  have h := freePath_subset_cell G _ ht
  intro v hv w hw
  exact freeConnected_trans G (freeConnected_symm G (mem_filter.mp (h hv)).2) (mem_filter.mp (h hw)).2

/-- When a one-edge cut displays two leaves, the free path between those
leaves has a single free boundary edge. -/
theorem displayed_leaf_pair_path_is_pendant (G : Instance) (C U : Shore G)
    (hC : C ∈ G.components) (hUC : U ⊆ C) (a b : Fin G.n) (hab : a ≠ b)
    (hLeaf : U ∩ G.leaves C = {a,b}) (hU : (G.cutFree U).card = 1) :
    (G.cutFree (G.freePathVertices a b)).card = 1 := by
  classical
  let P := G.freePathVertices a b
  have ha : a ∈ U ∩ G.leaves C := hLeaf.symm ▸ mem_insert_self _ _
  have hb : b ∈ U ∩ G.leaves C := hLeaf.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have haU := (mem_inter.mp ha).1
  have hbU := (mem_inter.mp hb).1
  have haC := hUC haU
  have hbC := hUC hbU
  have habC := vertices_freeConnected G C hC haC hbC
  have hcardC : 2 ≤ C.card := by
    have hs : ({a,b} : Shore G) ⊆ C := insert_subset_iff.mpr ⟨haC,singleton_subset_iff.mpr hbC⟩
    simpa [card_pair hab] using card_le_card hs
  obtain ⟨i,hi⟩ := card_eq_one.mp hU
  have hPU : P ⊆ U := freePath_subset_bridge_side G U i hi habC haU hbU
  have haP : a ∈ P := by simp [P,Instance.freePathVertices]
  have hbP : b ∈ P := by simp [P,Instance.freePathVertices]
  have hcardP := card_freeWithin G P ⟨a,haP⟩ (freePath_induced_connected G habC)
  have hUconn (v : Fin G.n) (hv : v ∈ U) (w : Fin G.n) (hw : w ∈ U) :
      G.freeConnected (freeWithin G U) v w := by
    have hc := vertices_freeConnected G C hC (hUC hv) (hUC hw)
    have hp := freePath_subset_bridge_side G U i hi hc hv hw
    exact freeConnected_mono' G (fun e he =>
      mem_filter.mpr ⟨mem_univ _,hp (mem_filter.mp he).2.1,hp (mem_filter.mp he).2.2⟩)
      (free_path_connects G hc)
  have hcardU := card_freeWithin G U ⟨a,haU⟩ hUconn
  have hExtra : ((U \ P).card * 2) ≤ ∑ v ∈ U \ P, (G.cutFree {v}).card := by
    have h : (∑ v ∈ U \ P, (2 : ℕ)) ≤ ∑ v ∈ U \ P, (G.cutFree {v}).card :=
      sum_le_sum (fun v hv => by
      have ⟨hvU,hvP⟩ := mem_sdiff.mp hv
      have hpos := component_vertex_degree_positive G C hC hcardC v (hUC hvU)
      have hn : (G.cutFree {v}).card ≠ 1 := fun he => by
        have ht : v ∈ ({a,b} : Shore G) := hLeaf ▸ mem_inter.mpr
          ⟨hvU,mem_filter.mpr ⟨hUC hvU,he⟩⟩
        rcases mem_insert.mp ht with h | h
        · exact hvP (h.symm ▸ haP)
        · exact hvP ((mem_singleton.mp h).symm ▸ hbP)
      omega)
    rwa [sum_const,nsmul_eq_mul] at h
  have hcount := sum_sdiff (f := fun v => (G.cutFree {v}).card) hPU
  rw [sum_free_degrees G P,sum_free_degrees G U,hU] at hcount
  have hSizes := card_sdiff_add_card_eq_card hPU
  have hLower : 1 ≤ (G.cutFree P).card := by
    have hcross := (cutFree_mem_crosses G U i).mp (hi.symm ▸ mem_singleton_self _)
    have hside := free_edge_sides_of_not_cut G C i (by simp [freeComponent_cut_empty G C hC])
    obtain ⟨v,hvC,hvU⟩ : ∃ v ∈ C, v ∉ U := hcross.elim
      (fun h => ⟨_,hside.mp (hUC h.1),h.2⟩) (fun h => ⟨_,hside.mpr (hUC h.1),h.2⟩)
    have hn := vertices_freeConnected G C hC haC hvC P haP (fun h => hvU (hPU h))
    exact card_pos.mpr (by simpa using hn)
  change (G.cutFree P).card = 1
  omega


private theorem mass_cut_union_disjoint (G : Instance) (x : Point G) (C D : Shore G)
    (h : Disjoint C D) :
    G.mass x (G.cutLinks (C ∪ D)) + 2 * G.mass x (G.cutLinks C ∩ G.cutLinks D) =
      G.mass x (G.cutLinks C) + G.mass x (G.cutLinks D) := by
  have hsym : (C \ D) ∪ (D \ C) = C ∪ D := by
    ext v
    have he : v ∈ C → v ∈ D → False := fun hc hd => disjoint_left.mp h hc hd
    simp only [mem_union,mem_sdiff]
    tauto
  have hrep (e : Fin G.m) :
      e ∈ G.cutLinks (C ∪ D) ↔
        (e ∈ G.cutLinks C ∧ e ∉ G.cutLinks D) ∨
          (e ∈ G.cutLinks D ∧ e ∉ G.cutLinks C) := by
    simp only [cutLinks_mem_crosses]
    rw [← hsym,crosses_symmetric_difference]
  simp only [mass_as_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hC : e ∈ G.cutLinks C <;> by_cases hD : e ∈ G.cutLinks D <;>
    simp [hrep,hC,hD]
  ring

private theorem two_component_cut_mass (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (hk : 3 ≤ G.components.card) (C D : Shore G) (hC : C ∈ G.components)
    (hD : D ∈ G.components) (hne : C ≠ D) :
    2 ≤ G.mass x (G.cutLinks (C ∪ D)) := by
  have hproper : G.Proper (C ∪ D) := by
    constructor
    · obtain ⟨v,_,he⟩ := mem_image.mp hC
      exact ⟨v,mem_union_left _ (he ▸ freeComponent_self G v)⟩
    · intro hFull
      have hSub : G.components ⊆ {C,D} := by
        intro E hE
        obtain ⟨v,_,he⟩ := mem_image.mp hE
        have hv : v ∈ E := he ▸ freeComponent_self G v
        have hvCD : v ∈ C ∪ D := hFull ▸ mem_univ _
        rcases mem_union.mp hvCD with hv' | hv'
        · exact mem_insert.mpr (Or.inl (((component_mem_iff G E hE v).mp hv).trans
            ((component_mem_iff G C hC v).mp hv').symm))
        · exact mem_insert_of_mem (mem_singleton.mpr (((component_mem_iff G E hE v).mp hv).trans
            ((component_mem_iff G D hD v).mp hv').symm))
      have hs := card_le_card hSub
      rw [card_pair hne] at hs
      omega
  have hz : G.cutFree (C ∪ D) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro i hi
    have heC := free_edge_sides_of_not_cut G C i (by simp [freeComponent_cut_empty G C hC])
    have heD := free_edge_sides_of_not_cut G D i (by simp [freeComponent_cut_empty G D hD])
    have hS := (cutFree_mem_crosses G (C ∪ D) i).mp hi
    rw [crosses_iff_mem_disagrees] at hS
    exact hS (by simpa only [mem_union] using or_congr heC heD)
  simpa [hz] using base_cut G x hx (C ∪ D) hproper

private theorem neighbor_link_sets_disjoint (G : Instance) (V C D : Shore G)
    (hV : V ∈ G.components) (hC : C ∈ G.components) (hD : D ∈ G.components)
    (hc : C ≠ V) (hd : D ≠ V) (hne : C ≠ D) :
    Disjoint (G.cutLinks C ∩ G.cutLinks V) (G.cutLinks D ∩ G.cutLinks V) := by
  rw [disjoint_left]
  intro e heC heD
  have hCV := component_disjoint_of_ne G C V hC hV hc
  have hDV := component_disjoint_of_ne G D V hD hV hd
  have hCD := component_disjoint_of_ne G C D hC hD hne
  have hC' := cut_link_meets G C e (mem_inter.mp heC).1
  have hD' := cut_link_meets G D e (mem_inter.mp heD).1
  rcases (cutLinks_mem_crosses G V e).mp (mem_inter.mp heC).2 with h | h
  · exact disjoint_left.mp hCD
      (hC'.resolve_left (fun hc => disjoint_left.mp hCV hc h.1))
      (hD'.resolve_left (fun hd => disjoint_left.mp hDV hd h.1))
  · exact disjoint_left.mp hCD
      (hC'.resolve_right (fun hc => disjoint_left.mp hCV hc h.1))
      (hD'.resolve_right (fun hd => disjoint_left.mp hDV hd h.1))

/-- A neighbor carrying at least the exterior mass minus surplus can pay for
each positive preprocessing port-test charge. -/
theorem preprocessing_port_charge_bound_of_neighbors (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (hk : 3 ≤ G.components.card)
    (neighbor : Shore G → Shore G)
    (hNeighbor : ∀ C ∈ G.components \ G.untreatedTrees x, 0 < preprocessingPortCharge G x C →
      neighbor C ∈ G.components ∧ C ≠ neighbor C ∧
        G.mass x (G.cutLinks C) - G.leafSurplus x C ≤
          G.mass x (G.cutLinks C ∩ G.cutLinks (neighbor C))) :
    (∑ C ∈ G.components \ G.untreatedTrees x, preprocessingPortCharge G x C) ≤
      2 * G.leafExteriorExcess x := by
  classical
  let T := G.components \ G.untreatedTrees x
  let c := preprocessingPortCharge G x
  let A := T.filter fun C => 0 < c C
  let bucket (V : Shore G) := A.filter (fun C => neighbor C = V)
  let e (C : Shore G) := G.mass x (G.cutLinks C)
  let m (C V : Shore G) := G.mass x (G.cutLinks C ∩ G.cutLinks V)
  have hExt := leaf_exterior_mass G x hx (by omega : 2 ≤ G.components.card)
  have hA (C : Shore G) (hC : C ∈ A) :
      C ∈ G.components ∧ neighbor C ∈ G.components ∧ C ≠ neighbor C ∧
        e C - G.leafSurplus x C ≤ m C (neighbor C) := by
    obtain ⟨ht,hc⟩ := mem_filter.mp hC
    exact ⟨(mem_sdiff.mp ht).1,hNeighbor C ht hc⟩
  have hcharge (C : Shore G) (hC : C ∈ A) : c C = 1 - G.leafSurplus x C := by
    have hp := (mem_filter.mp hC).2
    change 0 < c C at hp
    unfold c preprocessingPortCharge
    split
    · rfl
    · rename_i hn
      simp [c,preprocessingPortCharge,hn] at hp
  have hbucket (V : Shore G) (hV : V ∈ G.components) :
      (∑ C ∈ bucket V, c C) ≤ e V - 2 := by
    have hVmass : 2 ≤ e V := hExt.1 V hV
    have hdetails (C : Shore G) (hC : C ∈ bucket V) :
        C ∈ G.components ∧ C ≠ V ∧ e C - G.leafSurplus x C ≤ m C V := by
      have ht := hA C (mem_filter.mp hC).1
      have heq := (mem_filter.mp hC).2
      rw [heq] at ht
      exact ⟨ht.1,ht.2.2⟩
    by_cases hnon : (bucket V).Nonempty
    · by_cases hcard : (bucket V).card = 1
      · obtain ⟨C,hC⟩ := card_eq_one.mp hcard
        have hmem : C ∈ bucket V := hC.symm ▸ mem_singleton_self C
        obtain ⟨hComp,hne,hMass⟩ := hdetails C hmem
        have ht := two_component_cut_mass G x hx hk C V hComp hV hne
        have heq := mass_cut_union_disjoint G x C V (component_disjoint_of_ne G C V hComp hV hne)
        have hc := hcharge C (mem_filter.mp hmem).1
        have hpos : 0 < c C := (mem_filter.mp (mem_filter.mp hmem).1).2
        have hCmass : 2 ≤ e C := hExt.1 C hComp
        change G.mass x (G.cutLinks (C ∪ V)) + 2 * m C V = e C + e V at heq
        rw [hC,sum_singleton]
        linarith
      · have hcard₂ : 2 ≤ (bucket V).card := by have := card_pos.mpr hnon; omega
        have hdisj : (↑(bucket V) : Set (Shore G)).PairwiseDisjoint
            (fun C => G.cutLinks C ∩ G.cutLinks V) := by
          intro C hC D hD hn
          obtain ⟨hCompC,hneC,_⟩ := hdetails C hC
          obtain ⟨hCompD,hneD,_⟩ := hdetails D hD
          exact neighbor_link_sets_disjoint G V C D hV hCompC hCompD hneC hneD hn
        have hmass : (∑ C ∈ bucket V, m C V) ≤ e V := by
          unfold m e Instance.mass
          rw [← sum_biUnion hdisj]
          exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr fun _ _ => inter_subset_right)
            (fun i _ _ => (base_boxes G x hx i).1)
        have hh : (∑ C ∈ bucket V, (c C + 1)) ≤ ∑ C ∈ bucket V, m C V := by
          apply sum_le_sum
          intro C hC
          obtain ⟨hC',_,hcv⟩ := hdetails C hC
          have hp := hcharge C (mem_filter.mp hC).1
          have hEmass : 2 ≤ e C := hExt.1 C hC'
          linarith
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hh
        have hbq : (2 : ℚ) ≤ (bucket V).card := by exact_mod_cast hcard₂
        linarith
    · rw [not_nonempty_iff_eq_empty.mp hnon,sum_empty]
      linarith
  have hmaps (C : Shore G) (hC : C ∈ A) : neighbor C ∈ G.components := (hA C hC).2.1
  have hfib := sum_fiberwise_of_maps_to hmaps c
  change (∑ V ∈ G.components, ∑ C ∈ bucket V, c C) = ∑ C ∈ A, c C at hfib
  have hall : (∑ C ∈ T, c C) = ∑ C ∈ A, c C := by
    symm
    apply sum_subset (filter_subset _ _)
    intro C hC hn
    exact le_antisymm (not_lt.mp (fun h => hn (mem_filter.mpr ⟨hC,h⟩)))
      (preprocessingPortCharge_nonneg G x hx C)
  change (∑ C ∈ T, c C) ≤ _
  rw [hall,← hfib]
  have hb := sum_le_sum hbucket
  refine hb.trans_eq ?_
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  change (∑ C ∈ G.components, G.mass x (G.cutLinks C)) - (G.components.card : ℚ) * 2 = _
  rw [hExt.2.1]
  unfold Instance.leafExteriorExcess
  ring


/-! ### Exterior neighbors in the final preprocessing test -/

private def supportedLeafAdjacent (G : Instance) (x : Point G) (a b : Fin G.n) : Prop :=
  ∃ e ∈ G.supportedLeafPairs x, e ∉ G.external ∧ G.linkEnds e = {a,b}

private theorem leafPairConnected_singleton (G : Instance) (x : Point G) (v : Fin G.n) :
    G.leafPairConnected x {v} := by
  refine ⟨singleton_nonempty _,?_⟩
  intro S hS hnon hne
  obtain ⟨w,hw⟩ := hnon
  have hwv := mem_singleton.mp (hS hw)
  exact (hne (Subset.antisymm hS (singleton_subset_iff.mpr (hwv ▸ hw)))).elim

private theorem leafPairConnected_attach (G : Instance) (x : Point G) (A : Shore G)
    (hA : G.leafPairConnected x A) (u v : Fin G.n) (hu : u ∈ A)
    (h : supportedLeafAdjacent G x u v) : G.leafPairConnected x (insert v A) := by
  obtain ⟨e,he,hn,heq⟩ := h
  have hsub : G.linkEnds e ⊆ A ∪ {v} := by
    rw [heq]
    exact insert_subset_iff.mpr ⟨mem_union_left _ hu,
      singleton_subset_iff.mpr (mem_union_right _ (mem_singleton_self _))⟩
  have h := leafPairConnected_union_along_link G x A {v} hA
    (leafPairConnected_singleton G x v) e he hn hsub
    ⟨u,mem_inter.mpr ⟨hu,heq.symm ▸ mem_insert_self _ _⟩⟩
    ⟨v,mem_inter.mpr ⟨mem_singleton_self _,heq.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩⟩
  simpa [union_comm,singleton_union] using h

private theorem leaf_connected_partition_with_roots (G : Instance) (x : Point G)
    (T : Shore G) (hT : G.leafPairConnected x T) (u v : Fin G.n)
    (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) :
    ∃ A B : Shore G, A ∪ B = T ∧ Disjoint A B ∧ u ∈ A ∧ v ∈ B ∧
      G.leafPairConnected x A ∧ G.leafPairConnected x B := by
  classical
  -- Any uncovered vertex adjacent to the union can be added to one of the two shores.
  let good (p : Shore G × Shore G) :=
    p.1 ∪ p.2 ⊆ T ∧ Disjoint p.1 p.2 ∧ u ∈ p.1 ∧ v ∈ p.2 ∧
      G.leafPairConnected x p.1 ∧ G.leafPairConnected x p.2
  let choices := univ.filter good
  have hnon : choices.Nonempty := by
    refine ⟨({u},{v}),mem_filter.mpr ⟨mem_univ _,union_subset (singleton_subset_iff.mpr hu)
      (singleton_subset_iff.mpr hv),?_,mem_singleton_self _,mem_singleton_self _,
      leafPairConnected_singleton G x u,leafPairConnected_singleton G x v⟩⟩
    exact disjoint_left.mpr (fun _ h₁ h₂ => hne ((mem_singleton.mp h₁).symm.trans (mem_singleton.mp h₂)))
  obtain ⟨⟨A,B⟩,hAB,hmax⟩ := exists_max_image choices (fun p => (p.1 ∪ p.2).card) hnon
  have ⟨hsub,hd,huA,hvB,hA,hB⟩ := (mem_filter.mp hAB).2
  have hfull : A ∪ B = T := by
    by_contra hneq
    obtain ⟨e,he,hn,heT,hcut⟩ := hT.2 (A ∪ B) hsub ⟨u,mem_union_left _ huA⟩ hneq
    have hex : ∃ s ∈ A ∪ B, ∃ t ∉ A ∪ B, t ∈ T ∧ supportedLeafAdjacent G x s t := by
      rcases (cutLinks_mem_crosses G (A ∪ B) e).mp hcut with h | h
      · exact ⟨_,h.1,_,h.2,heT (by simp [Instance.linkEnds]),e,he,hn,rfl⟩
      · exact ⟨_,h.1,_,h.2,heT (by simp [Instance.linkEnds]),e,he,hn,pair_comm _ _⟩
    obtain ⟨s,hs,t,ht,htT,he'⟩ := hex
    have hrt : insert t (A ∪ B) ⊆ T := insert_subset_iff.mpr ⟨htT,hsub⟩
    have heqA : insert t A ∪ B = insert t (A ∪ B) := by ext z; simp
    have heqB : A ∪ insert t B = insert t (A ∪ B) := by
      ext z
      simp only [mem_insert,mem_union]
      tauto
    have hdA : Disjoint (insert t A) B := by
      rw [disjoint_left]
      intro z hz hzB
      rcases mem_insert.mp hz with rfl | hz
      · exact ht (mem_union_right _ hzB)
      · exact disjoint_left.mp hd hz hzB
    have hdB : Disjoint A (insert t B) := by
      rw [disjoint_left]
      intro z hzA hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ht (mem_union_left _ hzA)
      · exact disjoint_left.mp hd hzA hz
    rcases mem_union.mp hs with hs | hs
    · have hg : (insert t A, B) ∈ choices := by
        refine mem_filter.mpr ⟨mem_univ _,?_,hdA,mem_insert_of_mem huA,hvB,
          leafPairConnected_attach G x A hA s t hs he',hB⟩
        rwa [heqA]
      have hh := hmax _ hg
      change (insert t A ∪ B).card ≤ (A ∪ B).card at hh
      rw [heqA,card_insert_of_notMem ht] at hh
      omega
    · have hg : (A, insert t B) ∈ choices := by
        refine mem_filter.mpr ⟨mem_univ _,?_,hdB,huA,mem_insert_of_mem hvB,hA,
          leafPairConnected_attach G x B hB s t hs he'⟩
        rwa [heqB]
      have hh := hmax _ hg
      change (A ∪ insert t B).card ≤ (A ∪ B).card at hh
      rw [heqB,card_insert_of_notMem ht] at hh
      omega
  exact ⟨A,B,hfull,hd,huA,hvB,hA,hB⟩

private theorem displayed_pair_neighbors_coincide (G : Instance) (x : Point G)
    (C U : Shore G) (hC : C ∈ G.components) (hShow : G.DisplaysLeafBipartitions x C)
    (a b : Fin G.n) (hab : a ≠ b) (hUL : U ∩ G.leaves C = {a,b}) (hU : (G.cutFree U).card = 1)
    (hConn : G.leafPairConnected x (G.leaves C \ {a,b}))
    (u v : Fin G.n) (hu : u ∈ G.leaves C \ {a,b}) (hv : v ∈ G.leaves C \ {a,b})
    (hA : supportedLeafAdjacent G x a u) (hB : supportedLeafAdjacent G x b v) :
    u = v := by
  classical
  by_contra hne
  let P : Shore G := {a,b}
  let L := G.leaves C
  obtain ⟨A,B,hcover,hdisj,huA,hvB,hConnA,hConnB⟩ :=
    leaf_connected_partition_with_roots G x (L \ P) hConn u v hu hv hne
  let R := insert a A
  let S := insert b B
  have hA' : A ⊆ L \ P := hcover ▸ subset_union_left
  have hB' : B ⊆ L \ P := hcover ▸ subset_union_right
  have hA'no (z : Fin G.n) (hz : z ∈ P) : z ∉ A := fun h => (mem_sdiff.mp (hA' h)).2 hz
  have hB'no (z : Fin G.n) (hz : z ∈ P) : z ∉ B := fun h => (mem_sdiff.mp (hB' h)).2 hz
  have haP : a ∈ P := mem_insert_self _ _
  have hbP : b ∈ P := mem_insert_of_mem (mem_singleton_self _)
  have haL : a ∈ L := (mem_inter.mp (hUL.symm ▸ (show a ∈ ({a,b} : Shore G) from haP))).2
  have hbL : b ∈ L := (mem_inter.mp (hUL.symm ▸ (show b ∈ ({a,b} : Shore G) from hbP))).2
  have hRsub : R ⊆ L := insert_subset_iff.mpr ⟨haL,hA'.trans sdiff_subset⟩
  have hSsub : S ⊆ L := insert_subset_iff.mpr ⟨hbL,hB'.trans sdiff_subset⟩
  have hUnion : R ∪ S = L := by
    apply Subset.antisymm (union_subset hRsub hSsub)
    intro z hz
    by_cases hzP : z ∈ P
    · rcases mem_insert.mp hzP with rfl | hzP
      · exact mem_union_left _ (mem_insert_self _ _)
      · exact mem_union_right _ (mem_insert.mpr (Or.inl (mem_singleton.mp hzP)))
    · have hz' : z ∈ A ∪ B := hcover.symm ▸ mem_sdiff.mpr ⟨hz,hzP⟩
      exact (mem_union.mp hz').elim (fun h => mem_union_left _ (mem_insert_of_mem h))
        (fun h => mem_union_right _ (mem_insert_of_mem h))
  have hsep : Disjoint R S := by
    rw [disjoint_left]
    intro z hz hz'
    rcases mem_insert.mp hz with rfl | hz <;> rcases mem_insert.mp hz' with h | hz'
    · exact hab h
    · exact hB'no z haP hz'
    · exact hA'no b hbP (h ▸ hz)
    · exact disjoint_left.mp hdisj hz hz'
  have hS : L \ R = S := by
    ext z
    rw [mem_sdiff]
    constructor
    · intro ⟨hz,hn⟩
      exact (mem_union.mp (hUnion.symm ▸ hz)).resolve_left hn
    · exact fun h => ⟨hSsub h,fun h' => disjoint_left.mp hsep h' h⟩
  have hRConn : G.leafPairConnected x R := leafPairConnected_attach G x A hConnA u a huA (by
    obtain ⟨e,he,hn,heq⟩ := hA
    exact ⟨e,he,hn,heq.trans (pair_comm _ _)⟩)
  have hSConn : G.leafPairConnected x S := leafPairConnected_attach G x B hConnB v b hvB (by
    obtain ⟨e,he,hn,heq⟩ := hB
    exact ⟨e,he,hn,heq.trans (pair_comm _ _)⟩)
  -- Attaching the two leaves to different rooted shores forces crossing displayed cuts.
  obtain ⟨W,_,hWleaf,hW⟩ := hShow R hRsub hRConn (hS.symm ▸ hSConn)
  have huL := (mem_sdiff.mp hu).1
  have hvL := (mem_sdiff.mp hv).1
  have hUa := leaf_mem_display_shore G C P U hUL haL
  have hUb := leaf_mem_display_shore G C P U hUL hbL
  have hUu := leaf_mem_display_shore G C P U hUL huL
  have hUv := leaf_mem_display_shore G C P U hUL hvL
  have hWa := leaf_mem_display_shore G C R W hWleaf haL
  have hWb := leaf_mem_display_shore G C R W hWleaf hbL
  have hWu := leaf_mem_display_shore G C R W hWleaf huL
  have hWv := leaf_mem_display_shore G C R W hWleaf hvL
  exact one_edge_shores_four_regions G C U W hC hU hW a b u v
    ⟨(mem_filter.mp haL).1,hUa.mpr haP,hWa.mpr (mem_insert_self _ _)⟩
    ⟨(mem_filter.mp hbL).1,hUb.mpr hbP,fun h =>
      disjoint_left.mp hsep (hWb.mp h) (mem_insert_self _ _)⟩
    ⟨(mem_filter.mp huL).1,fun h => (mem_sdiff.mp hu).2 (hUu.mp h),hWu.mpr (mem_insert_of_mem huA)⟩
    ⟨(mem_filter.mp hvL).1,fun h => (mem_sdiff.mp hv).2 (hUv.mp h),fun h =>
      disjoint_left.mp hsep (hWv.mp h) (mem_insert_of_mem hvB)⟩


private theorem mass_le_three_sets (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (S A B C : Purchase G) (hcover : ∀ e ∈ S, 0 < x e → e ∈ A ∨ e ∈ B ∨ e ∈ C) :
    G.mass x S ≤ G.mass x A + G.mass x B + G.mass x C := by
  classical
  simp only [mass_as_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have hpos := (base_boxes G x hx e).1
  by_cases hs : e ∈ S
  · by_cases hp : 0 < x e
    · rcases hcover e hs hp with h | h | h <;> simp [hs,h] <;>
        split_ifs <;> linarith
    · simp [le_antisymm (not_lt.mp hp) hpos]
  · simp only [ite_eq_right hs]
    positivity

private def HasExteriorPort (G : Instance) (x : Point G) (C P : Shore G) : Prop :=
  ∃ e ∈ G.cutLinks C, 0 < x e ∧ linkMeets G P e

private theorem linkMeets_iff_inter (G : Instance) (U : Shore G) (e : Fin G.m) :
    linkMeets G U e ↔ (G.linkEnds e ∩ U).Nonempty := by
  simp only [linkMeets, Instance.linkEnds, Finset.Nonempty, mem_inter, mem_insert, mem_singleton]
  constructor
  · rintro (h | h)
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  · rintro ⟨v,(rfl | rfl),h⟩
    · exact Or.inl h
    · exact Or.inr h

private theorem no_port_internal (G : Instance) (x : Point G) (C P : Shore G) (hPC : P ⊆ C)
    (h : ¬ HasExteriorPort G x C P) (e : Fin G.m) (he : 0 < x e) (hm : linkMeets G P e) :
    e ∈ G.internal C := by
  classical
  have hn : e ∉ G.cutLinks C := fun hc => h ⟨e,hc,he,hm⟩
  rw [cutLinks_mem_crosses, crosses_iff_mem_disagrees, not_not] at hn
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact hm.elim (fun hl => ⟨hPC hl,hn.mp (hPC hl)⟩) (fun hr => ⟨hn.mpr (hPC hr),hPC hr⟩)

private theorem leaf_cut_at_least_one (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (C : Shore G) (v : Fin G.n) (hv : v ∈ G.leaves C) :
    1 ≤ G.mass x (G.cutLinks {v}) := by
  simpa [Instance.terminalDemand,(mem_filter.mp hv).2] using terminalDemand_le_mass G x hx v

private theorem leaf_pair_contact (G : Instance) (C : Shore G) (a b : Fin G.n) (e : Fin G.m)
    (he : G.linkEnds e ⊆ G.leaves C) (hm : linkMeets G {a,b} e)
    (hn : e ∉ G.internal {a,b}) :
    ∃ v ∈ G.leaves C \ {a,b}, G.linkEnds e = {a,v} ∨ G.linkEnds e = {b,v} := by
  have hn' (h : (G.link e).1 ∈ ({a,b} : Shore G) ∧ (G.link e).2 ∈ ({a,b} : Shore G)) :=
    hn (mem_filter.mpr ⟨mem_univ _,h⟩)
  rcases hm with h | h
  · refine ⟨(G.link e).2,mem_sdiff.mpr ⟨he (by simp [Instance.linkEnds]),fun h' => hn' ⟨h,h'⟩⟩,?_⟩
    rcases mem_insert.mp h with h | h
    · exact Or.inl (by simp only [Instance.linkEnds,h])
    · exact Or.inr (by simp only [Instance.linkEnds,mem_singleton.mp h])
  · refine ⟨(G.link e).1,mem_sdiff.mpr ⟨he (by simp [Instance.linkEnds]),fun h' => hn' ⟨h',h⟩⟩,?_⟩
    rcases mem_insert.mp h with h | h
    · exact Or.inl ((pair_comm _ _).trans (by simp only [h]))
    · exact Or.inr ((pair_comm _ _).trans (by simp only [mem_singleton.mp h]))

private theorem leaf_paid_mass_no_other_neighbor (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (C P : Shore G) (hC : C ∈ G.components)
    (hPC : P ⊆ C) (hPort : ¬ HasExteriorPort G x C P)
    (a b : Fin G.n) (hab : a ≠ b) (haP : a ∈ P)
    (hNoAdj : ∀ v ∈ G.leaves C \ {a,b}, ¬ supportedLeafAdjacent G x a v) :
    G.mass x (G.cutLinks {a}) ≤
      G.mass x (G.internal {a,b}) + G.treeInternalNonleafMass x C := by
  classical
  have h := mass_le_three_sets G x hx (G.cutLinks {a}) (G.internal {a,b})
    ((G.internal C).filter fun e => ¬ G.linkEnds e ⊆ G.allFreeLeaves) ∅ (by
      intro e he hp
      have ha := (cutLinks_singleton_mem G a e).mp he
      have hm : linkMeets G P e := (linkMeets_iff_inter G P e).mpr ⟨a,mem_inter.mpr ⟨ha,haP⟩⟩
      have hi := no_port_internal G x C P hPC hPort e hp hm
      by_cases hL : G.linkEnds e ⊆ G.allFreeLeaves
      · by_cases hpair : e ∈ G.internal {a,b}
        · exact Or.inl hpair
        · have hleaves : G.linkEnds e ⊆ G.leaves C := fun v hv =>
            (leaf_mem_iff G C v).mpr ⟨(internal_iff_end_subset G C e).mp hi hv,hL hv⟩
          obtain ⟨v,hv,hends⟩ := leaf_pair_contact G C a b e hleaves
            ((linkMeets_iff_inter G {a,b} e).mpr ⟨a,mem_inter.mpr ⟨ha,mem_insert_self _ _⟩⟩)
            hpair
          rcases hends with hends | hends
          · exact (hNoAdj v hv ⟨e,mem_filter.mpr ⟨mem_univ _,hp,hL⟩,
              fun h => (mem_filter.mp h).2 (internal_ends_freeConnected G C hC e hi),hends⟩).elim
          · rw [hends,mem_insert,mem_singleton] at ha
            exact (ha.elim hab (fun h => (mem_sdiff.mp hv).2 (h ▸ mem_insert_self _ _))).elim
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨hi,hL⟩)))
  simpa [Instance.treeInternalNonleafMass, Instance.mass] using h

private theorem displayed_pair_has_exterior_port (G : Instance) (x : Point G)
    (hx : G.HalfFeasible x) (C U : Shore G) (hC : C ∈ G.components) (hUC : U ⊆ C)
    (hShow : G.DisplaysLeafBipartitions x C)
    (hsmall : G.leafSurplus x C + 6 * G.treeInternalNonleafMass x C < 1)
    (a b : Fin G.n) (hab : a ≠ b) (hUL : U ∩ G.leaves C = {a,b}) (hU : (G.cutFree U).card = 1)
    (hConn : G.leafPairConnected x (G.leaves C \ {a,b})) :
    HasExteriorPort G x C (G.freePathVertices a b) := by
  classical
  let P := G.freePathVertices a b
  let B := half_base G x hx
  have hu : 0 ≤ G.treeInternalNonleafMass x C := sum_nonneg fun e _ => (base_boxes G x B e).1
  have ha : a ∈ U ∩ G.leaves C := hUL.symm ▸ mem_insert_self _ _
  have hb : b ∈ U ∩ G.leaves C := hUL.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have haL := (mem_inter.mp ha).2
  have hbL := (mem_inter.mp hb).2
  have hD : ({a,b} : Shore G) ∈ displayedPairs G C := mem_filter.mpr
    ⟨mem_powerset.mpr (hUL ▸ inter_subset_right),card_pair hab,U,hUC,hUL,hU⟩
  obtain ⟨i,hi⟩ := card_eq_one.mp hU
  have hPU : P ⊆ U := freePath_subset_bridge_side G U i hi
    (vertices_freeConnected G C hC (hUC (mem_inter.mp ha).1) (hUC (mem_inter.mp hb).1))
    (mem_inter.mp ha).1 (mem_inter.mp hb).1
  have haP : a ∈ P := by simp [P,Instance.freePathVertices]
  have hbP : b ∈ P := by simp [P,Instance.freePathVertices]
  have hcut := displayed_leaf_pair_path_is_pendant G C U hC hUC a b hab hUL hU
  have hp := displayed_pair_mass_le_shore G x hx C {a,b} U hD hUL hU
  have hsum := sum_le_sum_of_subset_of_nonneg hUC (fun v _ _ => vertexLeafSurplus_nonneg G x B C v)
  rw [sum_vertexLeafSurplus G x C] at hsum
  by_contra hPort
  have hAdjA : ∃ v ∈ G.leaves C \ {a,b}, supportedLeafAdjacent G x a v := by
    by_contra! hn
    have hm := leaf_paid_mass_no_other_neighbor G x B C P hC (hPU.trans hUC) hPort a b hab haP hn
    linarith [leaf_cut_at_least_one G x B C a haL]
  have hAdjB : ∃ v ∈ G.leaves C \ {a,b}, supportedLeafAdjacent G x b v := by
    by_contra! hn
    rw [pair_comm a b] at hn
    have hm := leaf_paid_mass_no_other_neighbor G x B C P hC (hPU.trans hUC) hPort b a hab.symm hbP hn
    rw [pair_comm b a] at hm
    linarith [leaf_cut_at_least_one G x B C b hbL]
  obtain ⟨r,hr,hAr⟩ := hAdjA
  obtain ⟨s,hs,hBs⟩ := hAdjB
  have hcoincide := displayed_pair_neighbors_coincide G x C U hC hShow a b hab hUL hU hConn
  have hBr : supportedLeafAdjacent G x b r := (hcoincide r s hr hs hAr hBs).symm ▸ hBs
  -- The rounded row counts each link once, including those incident to the common neighbor.
  have hlower := pair_cut_cover_on_one_edge_shore G x hx a b hab (mem_filter.mp haL).2
    (mem_filter.mp hbL).2 P haP hbP hcut
  have hupper := mass_le_three_sets G x B (G.cutLinks P ∪ G.cutLinks {a} ∪ G.cutLinks {b})
    (G.internal {a,b}) ((G.internal C).filter fun e => ¬ G.linkEnds e ⊆ G.allFreeLeaves)
    (G.cutLinks {r}) (by
      intro e he hepos
      have hm : linkMeets G P e := by
        rw [linkMeets_iff_inter]
        rcases mem_union.mp he with he | he
        · rcases mem_union.mp he with he | he
          · exact (linkMeets_iff_inter G P e).mp (cut_link_meets G P e he)
          · exact ⟨a,mem_inter.mpr ⟨(cutLinks_singleton_mem G a e).mp he,haP⟩⟩
        · exact ⟨b,mem_inter.mpr ⟨(cutLinks_singleton_mem G b e).mp he,hbP⟩⟩
      have heC := no_port_internal G x C P (hPU.trans hUC) hPort e hepos hm
      by_cases hL : G.linkEnds e ⊆ G.allFreeLeaves
      · by_cases heD : e ∈ G.internal {a,b}
        · exact Or.inl heD
        · have hleaves : G.linkEnds e ⊆ G.leaves C := fun v hv =>
            (leaf_mem_iff G C v).mpr ⟨(internal_iff_end_subset G C e).mp heC hv,hL hv⟩
          have hm' : linkMeets G {a,b} e := (linkMeets_iff_inter G {a,b} e).mpr (by
            obtain ⟨v,hv⟩ := (linkMeets_iff_inter G P e).mp hm
            exact ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv).1,
              hUL ▸ mem_inter.mpr ⟨hPU (mem_inter.mp hv).2,hleaves (mem_inter.mp hv).1⟩⟩⟩)
          obtain ⟨v,hv,hvends⟩ := leaf_pair_contact G C a b e hleaves hm' heD
          have hes : e ∈ G.supportedLeafPairs x := mem_filter.mpr ⟨mem_univ _,hepos,hL⟩
          have hen : e ∉ G.external := fun h =>
            (mem_filter.mp h).2 (internal_ends_freeConnected G C hC e heC)
          refine Or.inr (Or.inr ((cutLinks_singleton_mem G r e).mpr ?_))
          rcases hvends with hvends | hvends
          · have hvr := hcoincide v r hv hr ⟨e,hes,hen,hvends⟩ hBr
            rw [hvends,hvr]
            exact mem_insert_of_mem (mem_singleton_self _)
          · have hrv := hcoincide r v hr hv hAr ⟨e,hes,hen,hvends⟩
            rw [hvends,← hrv]
            exact mem_insert_of_mem (mem_singleton_self _)
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨heC,hL⟩)))
  change G.mass x _ ≤ G.mass x (G.internal {a,b}) + G.treeInternalNonleafMass x C +
    G.mass x (G.cutLinks {r}) at hupper
  have hrL := (mem_sdiff.mp hr).1
  have hrU : r ∉ U := fun h => (mem_sdiff.mp hr).2 (hUL ▸ mem_inter.mpr ⟨h,hrL⟩)
  have hsum' := sum_le_sum_of_subset_of_nonneg
    (insert_subset_iff.mpr ⟨(mem_filter.mp hrL).1,hUC⟩)
    (fun v _ _ => vertexLeafSurplus_nonneg G x B C v)
  rw [sum_insert hrU,sum_vertexLeafSurplus G x C] at hsum'
  rw [show vertexLeafSurplus G x C r = G.mass x (G.cutLinks {r}) - 1 by
    simp [vertexLeafSurplus,hrL]] at hsum'
  linarith

private theorem two_leaf_has_exterior_port (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (hk : 2 ≤ G.components.card) (C : Shore G) (hC : C ∈ G.components)
    (htwo : (G.leaves C).card = 2)
    (hsmall : G.leafSurplus x C + 6 * G.treeInternalNonleafMass x C < 1)
    (v : Fin G.n) (hv : v ∈ G.leaves C) :
    HasExteriorPort G x C {v} := by
  classical
  have hu : 0 ≤ G.treeInternalNonleafMass x C := sum_nonneg fun e _ => (base_boxes G x hx e).1
  have he := (leaf_exterior_mass G x hx hk).1 C hC
  unfold Instance.leafSurplus at hsmall
  rw [htwo, Nat.cast_ofNat] at hsmall
  by_contra hn
  have hm := mass_le_three_sets G x hx (G.cutLinks {v}) (G.internal C) ∅ ∅ (by
    intro e he hp
    exact Or.inl (no_port_internal G x C {v} (singleton_subset_iff.mpr (mem_filter.mp hv).1)
      hn e hp (cut_link_meets G {v} e he)))
  simp only [Instance.mass,sum_empty,add_zero] at hm
  change G.mass x (G.cutLinks {v}) ≤ G.mass x (G.internal C) at hm
  have hvMass := leaf_cut_at_least_one G x hx C v hv
  linarith only [hsmall,hu,he,hm,hvMass]

private theorem exterior_link_neighbor (G : Instance) (C : Shore G) (hC : C ∈ G.components)
    (e : Fin G.m) (he : e ∈ G.cutLinks C) :
    ∃ D ∈ G.components, D ≠ C ∧ e ∈ G.cutLinks D := by
  have hother (u v : Fin G.n) (hu : u ∈ C) (hv : v ∉ C) :
      ∃ D ∈ G.components, D ≠ C ∧ v ∈ D ∧ u ∉ D := by
    let D := freeComponent G v
    have hD := freeComponent_mem G v
    have hvD := freeComponent_self G v
    have hd : D ≠ C := fun h => hv (h ▸ hvD)
    exact ⟨D,hD,hd,hvD,fun h => disjoint_left.mp (component_disjoint_of_ne G D C hD hC hd) h hu⟩
  rcases (cutLinks_mem_crosses G C e).mp he with h | h
  · obtain ⟨D,hD,hd,hv,hu⟩ := hother _ _ h.1 h.2
    exact ⟨D,hD,hd,(cutLinks_mem_crosses G D e).mpr (Or.inr ⟨hv,hu⟩)⟩
  · obtain ⟨D,hD,hd,hv,hu⟩ := hother _ _ h.1 h.2
    exact ⟨D,hD,hd,(cutLinks_mem_crosses G D e).mpr (Or.inl ⟨hv,hu⟩)⟩

private theorem failed_ports_concentrate (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (C red blue : Shore G) (hC : C ∈ G.components) (hcover : G.leaves C ⊆ red ∪ blue)
    (hred : HasExteriorPort G x C red) (hblue : HasExteriorPort G x C blue)
    (hfail : ¬ G.HasDistinctPortNeighbors x C red blue) :
    ∃ D ∈ G.components, C ≠ D ∧ G.mass x (G.cutLinks C) - G.leafSurplus x C ≤
        G.mass x (G.cutLinks C ∩ G.cutLinks D) := by
  classical
  obtain ⟨er,her,hrp,hr⟩ := hred
  obtain ⟨eb,heb,hbp,hb⟩ := hblue
  obtain ⟨D,hD,hd,hrD⟩ := exterior_link_neighbor G C hC er her
  obtain ⟨E,hE,he,hbE⟩ := exterior_link_neighbor G C hC eb heb
  have hunique (i j : Fin G.m) (hi : 0 < x i) (hj : 0 < x j)
      (hr : linkMeets G red i) (hb : linkMeets G blue j)
      (V W : Shore G) (hV : V ∈ G.components) (hW : W ∈ G.components)
      (hv : V ≠ C) (hw : W ≠ C) (hiV : i ∈ G.cutLinks V) (hjW : j ∈ G.cutLinks W) : V = W := by
    by_contra h
    exact hfail ⟨V,hV,W,hW,hv,hw,h,
      ⟨i,hi,(linkMeets_iff_inter G red i).mp hr,
        (linkMeets_iff_inter G V i).mp (cut_link_meets G V i hiV)⟩,
      ⟨j,hj,(linkMeets_iff_inter G blue j).mp hb,
        (linkMeets_iff_inter G W j).mp (cut_link_meets G W j hjW)⟩⟩
  have hbD : eb ∈ G.cutLinks D := (hunique er eb hrp hbp hr hb D E hD hE hd he hrD hbE).symm ▸ hbE
  have ht (e : Fin G.m) (he : e ∈ G.cutLinks C) (hp : 0 < x e)
      (hm : linkMeets G red e ∨ linkMeets G blue e) : e ∈ G.cutLinks D := by
    obtain ⟨V,hV,hv,heV⟩ := exterior_link_neighbor G C hC e he
    rcases hm with hm | hm
    · exact hunique e eb hp hbp hm hb V D hV hD hv hd heV hbD ▸ heV
    · exact (hunique er e hrp hp hr hm D V hD hV hd hv hrD heV).symm ▸ heV
  -- Exterior mass outside the common component is incident to nonleaves of C.
  let N := C \ G.leaves C
  let A := G.cutLinks C \ G.cutLinks D
  have hlabel (e : Fin G.m) (he : e ∈ A) (hp : 0 < x e) :
      (N ∩ G.linkEnds e).Nonempty := by
    have hc (v : Fin G.n) (hvC : v ∈ C) (hvE : v ∈ G.linkEnds e) :
        (N ∩ G.linkEnds e).Nonempty := by
      refine ⟨v,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvC,?_⟩,hvE⟩⟩
      intro hvL
      apply (mem_sdiff.mp he).2
      apply ht e (mem_sdiff.mp he).1 hp
      rcases mem_union.mp (hcover hvL) with h | h
      · exact Or.inl ((linkMeets_iff_inter G red e).mpr ⟨v,mem_inter.mpr ⟨hvE,h⟩⟩)
      · exact Or.inr ((linkMeets_iff_inter G blue e).mpr ⟨v,mem_inter.mpr ⟨hvE,h⟩⟩)
    rcases cut_link_meets G C e (mem_sdiff.mp he).1 with h | h
    · exact hc _ h (by simp [Instance.linkEnds])
    · exact hc _ h (by simp [Instance.linkEnds])
  have hmass : G.mass x A ≤ ∑ v ∈ N, G.mass x (G.cutLinks {v}) := by
    rw [mass_as_sum,sum_singleton_link_mass]
    apply sum_le_sum
    intro e _
    have he := (base_boxes G x hx e).1
    by_cases hA : e ∈ A
    · by_cases hp : 0 < x e
      · have hc : (1 : ℚ) ≤ (N ∩ G.linkEnds e).card := by
          exact_mod_cast (show 1 ≤ (N ∩ G.linkEnds e).card from card_pos.mpr (hlabel e hA hp))
        simpa only [ite_eq_left hA,one_mul] using mul_le_mul_of_nonneg_right hc he
      · simp [le_antisymm (not_lt.mp hp) he]
    · rw [ite_eq_right hA]
      positivity
  have hN : (∑ v ∈ N, G.mass x (G.cutLinks {v})) = ∑ v ∈ N, vertexLeafSurplus G x C v := by
    apply sum_congr rfl
    intro v hv
    simp [vertexLeafSurplus,(mem_sdiff.mp hv).2]
  have hsurplus := sum_le_sum_of_subset_of_nonneg (sdiff_subset : N ⊆ C)
    (fun v _ _ => vertexLeafSurplus_nonneg G x hx C v)
  rw [sum_vertexLeafSurplus G x C] at hsurplus
  rw [hN] at hmass
  have hsplit : G.mass x A + G.mass x (G.cutLinks C ∩ G.cutLinks D) = G.mass x (G.cutLinks C) := by
    have hA : G.cutLinks C \ (G.cutLinks C ∩ G.cutLinks D) = A := by
      ext e
      simp [A]
    simpa only [Instance.mass,hA] using
      (sum_sdiff (f := x) (inter_subset_left : G.cutLinks C ∩ G.cutLinks D ⊆ G.cutLinks C))
  exact ⟨D,hD,hd.symm,by linarith⟩

private theorem failed_port_test_neighbor (G : Instance) (x : Point G) (hx : G.HalfFeasible x)
    (hk : 2 ≤ G.components.card) (C : Shore G) (hC : C ∈ G.components)
    (hL : G.leafPairConnected x (G.leaves C)) (heven : Even (G.leaves C).card)
    (hShow : G.DisplaysLeafBipartitions x C)
    (hsmall : G.leafSurplus x C + 6 * G.treeInternalNonleafMass x C < 1)
    (hfail : ¬ G.PassesPortTest x C) :
    ∃ D ∈ G.components, C ≠ D ∧ G.mass x (G.cutLinks C) - G.leafSurplus x C ≤
        G.mass x (G.cutLinks C ∩ G.cutLinks D) := by
  classical
  have B := half_base G x hx
  have hmatching : ∃ J, G.InternalPerfectMatching x C J ∧ ¬ (∃ e ∈ J,
      if (G.leaves C).card = 2 then
        G.HasDistinctPortNeighbors x C {(G.link e).1} {(G.link e).2}
      else (G.cutFree (G.linkFreePath e)).card = 1 ∧
        G.HasDistinctPortNeighbors x C (G.linkFreePath e) ((J.erase e).biUnion G.linkFreePath)) := by
    by_contra! hn
    apply hfail
    intro J hJ
    exact Or.inr (hn J hJ)
  obtain ⟨J,hJ,hn⟩ := hmatching
  have hJnon : J.Nonempty := by
    obtain ⟨v,hv⟩ := hL.1
    rw [← hJ.2.2] at hv
    obtain ⟨e,he,_⟩ := mem_biUnion.mp hv
    exact ⟨e,he⟩
  have hends (e : Fin G.m) (he : e ∈ J) : G.linkEnds e ⊆ G.leaves C :=
    hJ.2.2 ▸ (subset_biUnion_of_mem G.linkEnds he)
  have hpathends (e : Fin G.m) : G.linkEnds e ⊆ G.linkFreePath e := by
    intro v hv
    simp only [Instance.linkEnds,mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [Instance.linkFreePath,Instance.freePathVertices]
  by_cases htwo : (G.leaves C).card = 2
  · obtain ⟨e,he⟩ := hJnon
    have ha := hends e he (mem_insert_self _ _)
    have hb := hends e he (mem_insert_of_mem (mem_singleton_self _))
    have heq : G.linkEnds e = G.leaves C := eq_of_subset_of_card_le (hends e he) (by
      rw [htwo]
      simp [Instance.linkEnds,card_pair (G.link_loopless e)])
    have hcover : G.leaves C ⊆ {(G.link e).1} ∪ {(G.link e).2} := by
      rw [← heq]
      simp [Instance.linkEnds]
    have hred := two_leaf_has_exterior_port G x B hk C hC htwo hsmall _ ha
    have hblue := two_leaf_has_exterior_port G x B hk C hC htwo hsmall _ hb
    apply failed_ports_concentrate G x B C _ _ hC hcover hred hblue
    intro hp
    exact hn ⟨e,he,by simpa only [ite_eq_left htwo] using hp⟩
  · have hFour : 4 ≤ (G.leaves C).card := by
      have hp := card_pos.mpr hL.1
      obtain ⟨k,hk⟩ := heven
      omega
    obtain ⟨r,hr⟩ := hJnon
    obtain ⟨e,he,_,heD,heConn⟩ :=
      displayed_matching_pair_away_from G x C hC hL hShow hFour J hJ r hr
    obtain ⟨f,hf,hne,hfD,hfConn⟩ :=
      displayed_matching_pair_away_from G x C hC hL hShow hFour J hJ e he
    obtain ⟨_,_,U,hUC,hUL,hU⟩ := displayedPair_properties G C _ heD
    obtain ⟨_,_,V,hVC,hVL,hV⟩ := displayedPair_properties G C _ hfD
    have hred : HasExteriorPort G x C (G.linkFreePath e) :=
      displayed_pair_has_exterior_port G x hx C U hC hUC hShow hsmall _ _
        (G.link_loopless e) hUL hU heConn
    let blue := (J.erase e).biUnion G.linkFreePath
    have hf' : f ∈ J.erase e := mem_erase.mpr ⟨hne,hf⟩
    have hblue : HasExteriorPort G x C blue := by
      obtain ⟨i,hi,hp,hm⟩ := displayed_pair_has_exterior_port G x hx C V hC hVC hShow hsmall _ _
        (G.link_loopless f) hVL hV hfConn
      have hsub : G.linkFreePath f ⊆ blue := subset_biUnion_of_mem G.linkFreePath hf'
      exact ⟨i,hi,hp,hm.imp (fun h => hsub h) (fun h => hsub h)⟩
    have hcover : G.leaves C ⊆ G.linkFreePath e ∪ blue := by
      intro v hv
      rw [← hJ.2.2] at hv
      obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp hv
      by_cases h : i = e
      · exact mem_union_left _ (h ▸ hpathends i hvi)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨h,hi⟩,hpathends i hvi⟩)
    apply failed_ports_concentrate G x B C _ _ hC hcover hred hblue
    intro hp
    have hpendant := displayed_leaf_pair_path_is_pendant G C U hC hUC _ _
      (G.link_loopless e) hUL hU
    exact hn ⟨e,he,by
      rw [ite_eq_right htwo]
      exact ⟨hpendant,hp⟩⟩

private theorem preprocessing_port_charge_bound (G : Instance) (x : Point G)
    (hx : G.HalfFeasible x) (hk : 3 ≤ G.components.card) :
    (∑ C ∈ G.components \ G.untreatedTrees x, preprocessingPortCharge G x C) ≤
      2 * G.leafExteriorExcess x := by
  classical
  have h (C : Shore G) (hC : C ∈ G.components \ G.untreatedTrees x)
      (hc : 0 < preprocessingPortCharge G x C) :
      ∃ D ∈ G.components, C ≠ D ∧ G.mass x (G.cutLinks C) - G.leafSurplus x C ≤
          G.mass x (G.cutLinks C ∩ G.cutLinks D) := by
    unfold preprocessingPortCharge at hc
    split at hc
    · rename_i h
      obtain ⟨hL,heven,hShow,hsmall,hfail⟩ := h
      exact failed_port_test_neighbor G x hx (by omega) C (mem_sdiff.mp hC).1
        hL heven hShow hsmall hfail
    · linarith
  let neighbor (C : Shore G) :=
    if hc : C ∈ G.components \ G.untreatedTrees x ∧ 0 < preprocessingPortCharge G x C then
      Classical.choose (h C hc.1 hc.2)
    else ∅
  apply preprocessing_port_charge_bound_of_neighbors G x (half_base G x hx) hk neighbor
  intro C hC hc
  have hp := Classical.choose_spec (h C hC hc)
  simpa only [neighbor, dite_eq_left (And.intro hC hc)] using hp

private theorem leaf_preprocessing_bounds_for_purchase (G : Instance) (x : Point G)
    (hx : G.HalfFeasible x) (hk : 3 ≤ G.components.card)
    (J : Purchase G) (hPrep : G.LeafPreprocessing x J)
    (hJ : ∀ e ∈ J, ∃ C ∈ G.components \ G.untreatedTrees x, e ∈ G.internal C) :
    let g := ∑ C ∈ G.components \ G.untreatedTrees x, (G.mass x (G.cutLinks C) - 2)
    let u := G.leafInternalNonleafMass x
    let W := G.mass x (G.eliminatedLinks J)
    (J.card : ℚ) ≤ 2*W + 2*g + 2*G.leafExteriorExcess x + 8*u ∧
    2*(G.cost x - W) - G.splitResidualLeafCount J ≤ G.untreatedSurplus x + g + 2*u ∧
    G.residualNonleafIncidence x J ≤ G.untreatedSurplus x + g + 2*u := by
  intro g u W
  have hPort := preprocessing_port_charge_bound G x hx hk
  have hCost := leaf_preprocessing_purchase_bound G x hx (by omega) J hPrep hJ
  have hResidual := leaf_preprocessing_residual_bounds G x (half_base G x hx) (by omega) J hPrep hJ
  refine ⟨?_,hResidual.1,hResidual.2⟩
  dsimp only [g,u,W]
  linarith only [hCost,hPort]

/-- Appendix B bounds for preprocessing purchases, residual surplus and residual nonleaf incidence. -/
theorem leaf_preprocessing_bounds (G : Instance) (x : Point G) (hx : G.HalfFeasible x)
    (hk : 3 ≤ G.components.card) :
    let treated := G.components \ G.untreatedTrees x
    let g := ∑ C ∈ treated, (G.mass x (G.cutLinks C) - 2)
    let u := G.leafInternalNonleafMass x
    ∃ J : Finset (Fin G.m),
      G.LeafPreprocessing x J ∧
      J ⊆ G.supportedLeafPairs x ∧ (∀ e ∈ J, ∃ C ∈ treated, e ∈ G.internal C) ∧
      let W := G.mass x (G.eliminatedLinks J)
      (J.card : ℚ) ≤ 2*W + 2*g + 2*G.leafExteriorExcess x + 8*u ∧
      2*(G.cost x - W) - G.splitResidualLeafCount J ≤ G.untreatedSurplus x + g + 2*u ∧
      G.residualNonleafIncidence x J ≤ G.untreatedSurplus x + g + 2*u :=
  leaf_preprocessing_bounds_from_port_charge G x hx hk (preprocessing_port_charge_bound G x hx hk)

end

end BoundedWeights.ExactLP
