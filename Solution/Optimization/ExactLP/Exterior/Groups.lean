module

public import Solution.Optimization.ExactLP.TreeCuts
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.TreeCuts

/-! # Exterior blocks and attachment-group accounting -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

noncomputable section
open Classical

/-! ### Exterior attachment groups -/

private theorem reverse_reflTransGen {α : Type} {r : α → α → Prop}
    (hs : ∀ ⦃a b⦄, r a b → r b a) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (hs hstep)).trans ih

private def outsideSet (G : Instance) (x : Point G) (C : Shore G) (a : Fin G.n) :
    Shore G :=
  (univ \ C).filter fun v => Relation.ReflTransGen (G.outsideAdjacent x C) a v

private theorem outsideAdjacent_symm (G : Instance) (x : Point G) (C : Shore G) :
    ∀ ⦃a b⦄, G.outsideAdjacent x C a b → G.outsideAdjacent x C b a := by
  intro a b h
  obtain ⟨ha, hb, hf | hp⟩ := h
  · obtain ⟨i, hi⟩ := hf
    exact ⟨hb, ha, Or.inl ⟨i, hi.symm⟩⟩
  · obtain ⟨i, hi, h⟩ := hp
    exact ⟨hb, ha, Or.inr ⟨i, hi, h.symm⟩⟩

private theorem outside_member (G : Instance) (x : Point G) (C : Shore G)
    (a b : Fin G.n) : b ∈ outsideSet G x C a ↔
      b ∉ C ∧ Relation.ReflTransGen (G.outsideAdjacent x C) a b := by
  simp [outsideSet]

private theorem outsideSet_self (G : Instance) (x : Point G) (C : Shore G)
    (a : Fin G.n) (ha : a ∉ C) : a ∈ outsideSet G x C a :=
  (outside_member G x C a a).mpr ⟨ha, Relation.ReflTransGen.refl⟩

private theorem outsideSet_mem_components (G : Instance) (x : Point G) (C : Shore G)
    (a : Fin G.n) (ha : a ∉ C) : outsideSet G x C a ∈ G.outsideComponents x C :=
  mem_image.mpr ⟨a, by simp [ha], rfl⟩

private theorem outside_eq_of_mem (G : Instance) (x : Point G) (C U : Shore G)
    (hU : U ∈ G.outsideComponents x C) (v : Fin G.n) (hv : v ∈ U) :
    U = outsideSet G x C v := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp hU
  have hv := ((outside_member G x C a v).mp hv).2
  ext w
  change w ∈ outsideSet G x C a ↔ w ∈ outsideSet G x C v
  simp only [outside_member]
  exact and_congr_right fun _ =>
    ⟨fun h => (reverse_reflTransGen (outsideAdjacent_symm G x C) hv).trans h,
      fun h => hv.trans h⟩

private theorem outside_not_inside (G : Instance) (x : Point G) (C U : Shore G)
    (hU : U ∈ G.outsideComponents x C) {v : Fin G.n} (hv : v ∈ U) : v ∉ C := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp hU
  exact ((outside_member G x C a v).mp hv).1

private theorem outside_adjacent_mem (G : Instance) (x : Point G) (C U : Shore G)
    (hU : U ∈ G.outsideComponents x C) {a b : Fin G.n} (h : G.outsideAdjacent x C a b) :
    a ∈ U ↔ b ∈ U := by
  have step : ∀ a b, G.outsideAdjacent x C a b → a ∈ U → b ∈ U := by
    intro a b hab ha
    rw [outside_eq_of_mem G x C U hU a ha, outside_member]
    exact ⟨hab.2.1, Relation.ReflTransGen.single hab⟩
  exact ⟨step a b h, step b a (outsideAdjacent_symm G x C h)⟩

private theorem outside_free_cut_empty (G : Instance) (x : Point G) (C U : Shore G)
    (hC : C ∈ G.components) (hU : U ∈ G.outsideComponents x C) : G.cutFree U = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro i hi
  have hc : ¬ G.crosses C (G.free i) := fun h => notMem_empty i
    (freeComponent_cut_empty G C hC ▸ (cutFree_mem_crosses G C i).mpr h)
  have heq : (G.free i).1 ∈ C ↔ (G.free i).2 ∈ C := by
    rw [crosses_iff_mem_disagrees, not_not] at hc
    exact hc
  have hcross := (cutFree_mem_crosses G U i).mp hi
  have step {a b : Fin G.n} (ha : a ∈ U) (hb : b ∉ U)
      (h : G.free i = (a,b) ∨ G.free i = (b,a)) (heq : a ∈ C ↔ b ∈ C) : False := by
    have ha' := outside_not_inside G x C U hU ha
    have hadj : G.outsideAdjacent x C a b := ⟨ha', fun h => ha' (heq.mpr h), Or.inl ⟨i, h⟩⟩
    exact hb ((outside_adjacent_mem G x C U hU hadj).mp ha)
  rcases hcross with h | h
  · exact step h.1 h.2 (Or.inl Prod.mk.eta.symm) heq
  · exact step h.1 h.2 (Or.inr Prod.mk.eta.symm) heq.symm

private theorem outside_pos_cut_crosses_component (G : Instance) (x : Point G) (C U : Shore G)
    (hU : U ∈ G.outsideComponents x C) (e : Fin G.m) (hpos : 0 < x e)
    (he : e ∈ G.cutLinks U) : e ∈ G.cutLinks C := by
  rw [cutLinks_mem_crosses, crosses_iff_mem_disagrees]
  intro heq
  have hc := (cutLinks_mem_crosses G U e).mp he
  have step {a b : Fin G.n} (ha : a ∈ U) (hb : b ∉ U)
      (h : G.link e = (a,b) ∨ G.link e = (b,a)) (heq : a ∈ C ↔ b ∈ C) : False := by
    have ha' := outside_not_inside G x C U hU ha
    have hadj : G.outsideAdjacent x C a b := ⟨ha', fun h => ha' (heq.mpr h), Or.inr ⟨e, hpos, h⟩⟩
    exact hb ((outside_adjacent_mem G x C U hU hadj).mp ha)
  rcases hc with h | h
  · exact step h.1 h.2 (Or.inl Prod.mk.eta.symm) heq
  · exact step h.1 h.2 (Or.inr Prod.mk.eta.symm) heq.symm

private def attachmentAt (G : Instance) (x : Point G) (C U : Shore G) : Purchase G :=
  (G.cutLinks C ∩ G.cutLinks U).filter fun e => 0 < x e

private theorem attachmentAt_eq_pos_cut (G : Instance) (x : Point G) (C U : Shore G)
    (hU : U ∈ G.outsideComponents x C) :
    attachmentAt G x C U = (G.cutLinks U).filter (fun e => 0 < x e) := by
  ext e
  simp only [attachmentAt, mem_filter, mem_inter]
  exact ⟨fun h => ⟨h.1.2, h.2⟩,
    fun h => ⟨⟨outside_pos_cut_crosses_component G x C U hU e h.2 h.1, h.1⟩, h.2⟩⟩

private theorem attachment_group_witness (G : Instance) (x : Point G) (C : Shore G)
    (I : Purchase G) (hI : I ∈ G.attachmentGroups x C) :
    ∃ U ∈ G.outsideComponents x C, attachmentAt G x C U = I := by
  exact mem_image.mp (mem_erase.mp hI).2

private theorem attachment_group_mass (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (C : Shore G) (hC : C ∈ G.components) (I : Purchase G)
    (hI : I ∈ G.attachmentGroups x C) : 2 ≤ G.mass x I := by
  classical
  obtain ⟨U, hU, rfl⟩ := attachment_group_witness G x C I hI
  have hCnon : C.Nonempty := by
    obtain ⟨v, _, rfl⟩ := mem_image.mp hC
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, freeConnected_refl G v⟩⟩
  have hproper : G.Proper U := by
    obtain ⟨a, ha, heq⟩ := mem_image.mp hU
    obtain ⟨v, hv⟩ := hCnon
    refine ⟨⟨a, heq ▸ outsideSet_self G x C a (mem_sdiff.mp ha).2⟩, ?_⟩
    intro hfull
    exact outside_not_inside G x C U hU (hfull ▸ mem_univ _) hv
  have hmass : G.mass x (attachmentAt G x C U) = G.mass x (G.cutLinks U) := by
    rw [attachmentAt_eq_pos_cut G x C U hU]
    apply sum_subset (filter_subset _ _)
    intro e he hn
    exact le_antisymm (not_lt.mp (fun h => hn (mem_filter.mpr ⟨he,h⟩)))
      (base_boxes G x hx e).1
  rw [hmass]
  simpa [outside_free_cut_empty G x C U hC hU] using base_cut G x hx U hproper

private theorem component_disjoint_of_ne (G : Instance) (C D : Shore G)
    (hC : C ∈ G.components) (hD : D ∈ G.components) (hne : C ≠ D) :
    Disjoint C D := by
  rw [disjoint_left]
  intro v hvC hvD
  exact hne (((component_mem_iff G C hC v).mp hvC).trans
    ((component_mem_iff G D hD v).mp hvD).symm)

private theorem outside_contains_component (G : Instance) (x : Point G) (C U D : Shore G)
    (hC : C ∈ G.components) (hU : U ∈ G.outsideComponents x C)
    (hD : D ∈ G.components) {v : Fin G.n} (hv : v ∈ D) (hvU : v ∈ U) : D ⊆ U := by
  intro w hw
  by_contra h
  have hfree := (freeComponent_eq_iff G v w).mp
    (((component_mem_iff G D hD v).mp hv).symm.trans ((component_mem_iff G D hD w).mp hw))
  have hp := hfree U hvU h
  simp [outside_free_cut_empty G x C U hC hU] at hp

private def linkMeets (G : Instance) (U : Shore G) (e : Fin G.m) : Prop :=
  (G.link e).1 ∈ U ∨ (G.link e).2 ∈ U

private theorem cut_link_meets (G : Instance) (U : Shore G) (e : Fin G.m)
    (he : e ∈ G.cutLinks U) : linkMeets G U e := by
  rcases (cutLinks_mem_crosses G U e).mp he with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

private theorem outside_mem_of_link (G : Instance) (x : Point G) (C U : Shore G)
    (hU : U ∈ G.outsideComponents x C) (e : Fin G.m) (hpos : 0 < x e)
    (hm : linkMeets G U e) {v : Fin G.n} (hv : v ∈ G.linkEnds e) (hn : v ∉ C) : v ∈ U := by
  simp only [Instance.linkEnds, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · rcases hm with h | h
    · exact h
    · have ha := outside_not_inside G x C U hU h
      exact (outside_adjacent_mem G x C U hU
        ⟨hn, ha, Or.inr ⟨e, hpos, Or.inl Prod.mk.eta.symm⟩⟩).mpr h
  · rcases hm with h | h
    · have ha := outside_not_inside G x C U hU h
      exact (outside_adjacent_mem G x C U hU
        ⟨ha, hn, Or.inr ⟨e, hpos, Or.inl Prod.mk.eta.symm⟩⟩).mp h
    · exact h

private theorem outside_eq_of_link (G : Instance) (x : Point G) (C U W : Shore G)
    (hU : U ∈ G.outsideComponents x C) (hW : W ∈ G.outsideComponents x C)
    (e : Fin G.m) (hpos : 0 < x e) (hu : linkMeets G U e) (hw : linkMeets G W e) :
    U = W := by
  have hv : ∃ v ∈ U, v ∈ G.linkEnds e := by
    rcases hu with h | h
    · exact ⟨_, h, by simp [Instance.linkEnds]⟩
    · exact ⟨_, h, by simp [Instance.linkEnds]⟩
  obtain ⟨v, hvu, hv⟩ := hv
  have hvw := outside_mem_of_link G x C W hW e hpos hw hv
    (outside_not_inside G x C U hU hvu)
  exact (outside_eq_of_mem G x C U hU v hvu).trans (outside_eq_of_mem G x C W hW v hvw).symm

private theorem attachmentAt_of_meets (G : Instance) (x : Point G) (C U : Shore G)
    (hU : U ∈ G.outsideComponents x C) (e : Fin G.m)
    (he : e ∈ G.cutLinks C) (hpos : 0 < x e) (hm : linkMeets G U e) :
    e ∈ attachmentAt G x C U := by
  apply mem_filter.mpr
  refine ⟨mem_inter.mpr ⟨he, (cutLinks_mem_crosses G U e).mpr ?_⟩, hpos⟩
  rcases (cutLinks_mem_crosses G C e).mp he with h | h
  · have han : (G.link e).1 ∉ U := fun h' => outside_not_inside G x C U hU h' h.1
    exact Or.inr ⟨hm.resolve_left han, han⟩
  · have hbn : (G.link e).2 ∉ U := fun h' => outside_not_inside G x C U hU h' h.1
    exact Or.inl ⟨hm.resolve_right hbn, hbn⟩

private theorem attachment_properties (G : Instance) (x : Point G) (C : Shore G)
    (I : Purchase G) (hI : I ∈ G.attachmentGroups x C) (e : Fin G.m) (he : e ∈ I) :
    e ∈ G.cutLinks C ∧ 0 < x e := by
  obtain ⟨U, _, rfl⟩ := attachment_group_witness G x C I hI
  exact ⟨(mem_inter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩

private theorem unique_attachment_group (G : Instance) (x : Point G) (C : Shore G)
    (e : Fin G.m) (he : e ∈ G.cutLinks C) (hpos : 0 < x e) :
    ∃ I ∈ G.attachmentGroups x C, e ∈ I ∧
      ∀ J ∈ G.attachmentGroups x C, e ∈ J → J = I := by
  obtain ⟨v, hvC, hv⟩ : ∃ v : Fin G.n, v ∉ C ∧ v ∈ G.linkEnds e := by
    rcases (cutLinks_mem_crosses G C e).mp he with h | h
    · exact ⟨_, h.2, by simp [Instance.linkEnds]⟩
    · exact ⟨_, h.2, by simp [Instance.linkEnds]⟩
  let U := outsideSet G x C v
  have hU := outsideSet_mem_components G x C v hvC
  have hvU := outsideSet_self G x C v hvC
  have hm : linkMeets G U e := by
    simp only [Instance.linkEnds, mem_insert, mem_singleton] at hv
    rcases hv with h | h
    · exact Or.inl (h ▸ hvU)
    · exact Or.inr (h ▸ hvU)
  have heI := attachmentAt_of_meets G x C U hU e he hpos hm
  refine ⟨attachmentAt G x C U, ?_, heI, ?_⟩
  · exact mem_erase.mpr ⟨nonempty_iff_ne_empty.mp ⟨e, heI⟩, mem_image.mpr ⟨U,hU,rfl⟩⟩
  · intro J hJ heJ
    obtain ⟨W, hW, rfl⟩ := attachment_group_witness G x C J hJ
    have hmeets := cut_link_meets G W e (mem_inter.mp (mem_filter.mp heJ).1).2
    rw [outside_eq_of_link G x C W U hW hU e hpos hmeets hm]

private theorem attachment_mass_sum (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (C : Shore G) :
    (∑ I ∈ G.attachmentGroups x C, G.mass x I) = G.mass x (G.cutLinks C) := by
  classical
  simp only [mass_as_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : e ∈ G.cutLinks C ∧ 0 < x e
  · obtain ⟨I, hI, heI, hu⟩ := unique_attachment_group G x C e h.1 h.2
    have hs : (G.attachmentGroups x C).filter (fun J => e ∈ J) = {I} := by
      ext J
      rw [mem_filter, mem_singleton]
      exact ⟨fun h => hu J h.1 h.2, fun heq => heq.symm ▸ ⟨hI, heI⟩⟩
    rw [← sum_filter, hs, sum_singleton]
    simp [h.1]
  · have hs : (G.attachmentGroups x C).filter (fun J => e ∈ J) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro J hj
      exact h (attachment_properties G x C J (mem_filter.mp hj).1 e (mem_filter.mp hj).2)
    rw [← sum_filter, hs, sum_empty]
    by_cases he : e ∈ G.cutLinks C
    · have hz : x e = 0 := le_antisymm (not_lt.mp (fun hh => h ⟨he,hh⟩))
        (base_boxes G x hx e).1
      simp [hz]
    · simp [he]

private theorem cutLinks_component_external (G : Instance) (C : Shore G)
    (hC : C ∈ G.components) (e : Fin G.m) (he : e ∈ G.cutLinks C) : e ∈ G.external := by
  rw [Instance.external, mem_filter]
  refine ⟨mem_univ _, ?_⟩
  intro h
  have heq := (freeComponent_eq_iff G _ _).mpr h
  have hc := (cutLinks_mem_crosses G C e).mp he
  rw [Instance.crosses, crossesShore, component_mem_iff G C hC, component_mem_iff G C hC, heq] at hc
  exact hc.elim (fun h => h.2 h.1) (fun h => h.2 h.1)

private theorem external_crosses_end_components (G : Instance) (e : Fin G.m)
    (he : e ∈ G.external) :
    e ∈ G.cutLinks (freeComponent G (G.link e).1) ∧
      e ∈ G.cutLinks (freeComponent G (G.link e).2) := by
  have hn := (mem_filter.mp he).2
  have hne : freeComponent G (G.link e).1 ≠ freeComponent G (G.link e).2 :=
    fun h => hn ((freeComponent_eq_iff G _ _).mp h)
  rw [cutLinks_mem_crosses, cutLinks_mem_crosses]
  constructor
  · refine Or.inl ⟨freeComponent_self G _, ?_⟩
    intro h
    exact hne ((component_mem_iff G _ (freeComponent_mem G _) _).mp h)
  · refine Or.inr ⟨freeComponent_self G _, ?_⟩
    intro h
    exact hne ((component_mem_iff G _ (freeComponent_mem G _) _).mp h).symm

private def positiveExterior (G : Instance) (x : Point G) : Purchase G :=
  G.external.filter fun e => 0 < x e

private def sharesAttachment (G : Instance) (x : Point G) (e f : Fin G.m) : Prop :=
  ∃ C ∈ G.components, ∃ I ∈ G.attachmentGroups x C, e ∈ I ∧ f ∈ I

private theorem sharesAttachment_symm (G : Instance) (x : Point G) :
    ∀ ⦃e f⦄, sharesAttachment G x e f → sharesAttachment G x f e := by
  rintro e f ⟨C, hC, I, hI, he, hf⟩
  exact ⟨C, hC, I, hI, hf, he⟩

private def exteriorBlockOf (G : Instance) (x : Point G) (e : Fin G.m) : Purchase G :=
  (positiveExterior G x).filter fun f => Relation.ReflTransGen (sharesAttachment G x) e f

private theorem mem_exteriorBlockOf (G : Instance) (x : Point G) (e f : Fin G.m) :
    f ∈ exteriorBlockOf G x e ↔ f ∈ positiveExterior G x ∧
      Relation.ReflTransGen (sharesAttachment G x) e f :=
  mem_filter

private theorem exteriorBlockOf_mem (G : Instance) (x : Point G) (e : Fin G.m)
    (he : e ∈ positiveExterior G x) : exteriorBlockOf G x e ∈ G.exteriorBlocks x :=
  mem_image.mpr ⟨e, he, rfl⟩

private theorem exteriorBlock_eq_of_mem (G : Instance) (x : Point G) (B : Purchase G)
    (hB : B ∈ G.exteriorBlocks x) (e : Fin G.m) (he : e ∈ B) :
    B = exteriorBlockOf G x e := by
  obtain ⟨f, _, rfl⟩ := mem_image.mp hB
  change e ∈ exteriorBlockOf G x f at he
  have hfe := ((mem_exteriorBlockOf G x f e).mp he).2
  ext j
  change j ∈ exteriorBlockOf G x f ↔ j ∈ exteriorBlockOf G x e
  simp only [mem_exteriorBlockOf]
  exact and_congr_right fun _ => ⟨fun h => (reverse_reflTransGen (sharesAttachment_symm G x) hfe).trans h,
    fun h => hfe.trans h⟩

private theorem exteriorBlock_nonempty (G : Instance) (x : Point G) (B : Purchase G)
    (hB : B ∈ G.exteriorBlocks x) : B.Nonempty := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hB
  exact ⟨e, (mem_exteriorBlockOf G x e e).mpr ⟨he, Relation.ReflTransGen.refl⟩⟩

private theorem exteriorBlock_subset_positive (G : Instance) (x : Point G) (B : Purchase G)
    (hB : B ∈ G.exteriorBlocks x) : B ⊆ positiveExterior G x := by
  obtain ⟨e, _, rfl⟩ := mem_image.mp hB
  exact fun f hf => ((mem_exteriorBlockOf G x e f).mp hf).1

private theorem attachment_members_positive (G : Instance) (x : Point G) (C : Shore G)
    (hC : C ∈ G.components) (I : Purchase G) (hI : I ∈ G.attachmentGroups x C) :
    I ⊆ positiveExterior G x := by
  intro e he
  obtain ⟨hc, hp⟩ := attachment_properties G x C I hI e he
  exact mem_filter.mpr ⟨cutLinks_component_external G C hC e hc, hp⟩

private theorem sharesAttachment_meets_outside (G : Instance) (x : Point G) (C U : Shore G)
    (hC : C ∈ G.components) (hU : U ∈ G.outsideComponents x C) {e f : Fin G.m}
    (h : sharesAttachment G x e f) (heU : linkMeets G U e) : linkMeets G U f := by
  obtain ⟨D, hD, I, hI, heI, hfI⟩ := h
  obtain ⟨heD, hpos⟩ := attachment_properties G x D I hI e heI
  have hfD := (attachment_properties G x D I hI f hfI).1
  by_cases heq : D = C
  · subst D
    obtain ⟨W, hW, rfl⟩ := attachment_group_witness G x C I hI
    have heW := cut_link_meets G W e (mem_inter.mp (mem_filter.mp heI).1).2
    have hfW := cut_link_meets G W f (mem_inter.mp (mem_filter.mp hfI).1).2
    rwa [outside_eq_of_link G x C W U hW hU e hpos heW heU] at hfW
  · obtain ⟨v, hvD, hv⟩ : ∃ v ∈ D, v ∈ G.linkEnds e := by
      rcases cut_link_meets G D e heD with h | h
      · exact ⟨_,h,by simp [Instance.linkEnds]⟩
      · exact ⟨_,h,by simp [Instance.linkEnds]⟩
    have hd := disjoint_left.mp (component_disjoint_of_ne G D C hD hC heq) hvD
    have hvU := outside_mem_of_link G x C U hU e hpos heU hv hd
    have hDsub := outside_contains_component G x C U D hC hU hD hvD hvU
    exact (cut_link_meets G D f hfD).imp (fun h => hDsub h) (fun h => hDsub h)

private theorem exteriorBlock_meets_outside (G : Instance) (x : Point G) (C U : Shore G)
    (hC : C ∈ G.components) (hU : U ∈ G.outsideComponents x C)
    (B : Purchase G) (hB : B ∈ G.exteriorBlocks x) {e f : Fin G.m}
    (he : e ∈ B) (hf : f ∈ B) (hmeet : linkMeets G U e) : linkMeets G U f := by
  rw [exteriorBlock_eq_of_mem G x B hB e he] at hf
  have hr := ((mem_exteriorBlockOf G x e f).mp hf).2
  clear hf
  induction hr with
  | refl => exact hmeet
  | tail _ hs ih => exact sharesAttachment_meets_outside G x C U hC hU hs ih

private abbrev ComponentIndex (G : Instance) := {C // C ∈ G.components}
private abbrev BlockIndex (G : Instance) (x : Point G) := {B // B ∈ G.exteriorBlocks x}
private abbrev GroupIndex (G : Instance) (x : Point G) :=
  Σ C : ComponentIndex G, {I // I ∈ G.attachmentGroups x C.val}

private def groupRepresentative (G : Instance) (x : Point G) (i : GroupIndex G x) :
    Fin G.m :=
  (nonempty_iff_ne_empty.mpr (mem_erase.mp i.2.property).1).choose

private theorem groupRepresentative_mem (G : Instance) (x : Point G) (i : GroupIndex G x) :
    groupRepresentative G x i ∈ i.2.val :=
  (nonempty_iff_ne_empty.mpr (mem_erase.mp i.2.property).1).choose_spec

private def groupBlock (G : Instance) (x : Point G) (i : GroupIndex G x) : BlockIndex G x :=
  ⟨exteriorBlockOf G x (groupRepresentative G x i),
    exteriorBlockOf_mem G x _ (attachment_members_positive G x i.1.val i.1.property
      i.2.val i.2.property (groupRepresentative_mem G x i))⟩

private theorem mem_groupBlock (G : Instance) (x : Point G) (i : GroupIndex G x)
    (e : Fin G.m) (he : e ∈ i.2.val) : e ∈ (groupBlock G x i).val := by
  change e ∈ exteriorBlockOf G x (groupRepresentative G x i)
  exact (mem_exteriorBlockOf G x _ _).mpr
    ⟨attachment_members_positive G x i.1.val i.1.property i.2.val i.2.property he,
      Relation.ReflTransGen.single ⟨i.1.val, i.1.property, i.2.val, i.2.property,
        groupRepresentative_mem G x i, he⟩⟩

private abbrev IncidenceVertex (G : Instance) (x : Point G) :=
  ComponentIndex G ⊕ BlockIndex G x

private def incidenceEnds (G : Instance) (x : Point G) (i : GroupIndex G x) :
    IncidenceVertex G x × IncidenceVertex G x :=
  (.inl i.1, .inr (groupBlock G x i))

private def incidenceShore (G : Instance) (x : Point G) (U : Shore G) :
    Finset (IncidenceVertex G x) :=
  univ.filter fun v => match v with
    | .inl C => C.val ⊆ U
    | .inr B => ∃ e ∈ B.val, linkMeets G U e

private theorem incidenceShore_left (G : Instance) (x : Point G) (U : Shore G)
    (C : ComponentIndex G) :
    Sum.inl C ∈ incidenceShore G x U ↔ C.val ⊆ U := by
  simp [incidenceShore]

private theorem incidenceShore_right (G : Instance) (x : Point G) (C U : Shore G)
    (hC : C ∈ G.components) (hU : U ∈ G.outsideComponents x C)
    (i : GroupIndex G x) (e : Fin G.m) (he : e ∈ i.2.val) :
    Sum.inr (groupBlock G x i) ∈ incidenceShore G x U ↔ linkMeets G U e := by
  have heB := mem_groupBlock G x i e he
  simp only [incidenceShore, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨f,hf,hm⟩ =>
    exteriorBlock_meets_outside G x C U hC hU _ (groupBlock G x i).property hf heB hm,
    fun h => ⟨e,heB,h⟩⟩

private theorem incidence_fundamental_cut (G : Instance) (x : Point G) (i : GroupIndex G x) :
    ∃ Y : Finset (IncidenceVertex G x), ∀ j : GroupIndex G x,
      separatesEndpoints Y (incidenceEnds G x j) ↔ j = i := by
  classical
  obtain ⟨C,I⟩ := i
  obtain ⟨U,hU,hI⟩ := attachment_group_witness G x C.val I.val I.property
  refine ⟨incidenceShore G x U, ?_⟩
  intro j
  obtain ⟨D,J⟩ := j
  let j : GroupIndex G x := ⟨D,J⟩
  let e := groupRepresentative G x j
  have heJ := groupRepresentative_mem G x j
  obtain ⟨heD,hepos⟩ := attachment_properties G x D.val J.val J.property e heJ
  change separatesEndpoints (incidenceShore G x U) (incidenceEnds G x j) ↔ j = ⟨C,I⟩
  simp only [separatesEndpoints, incidenceEnds, incidenceShore_left,
    incidenceShore_right G x C.val U C.property hU j e heJ]
  by_cases hD : D.val = C.val
  · have hDC : D = C := Subtype.ext hD
    subst D
    have hn : ¬ C.val ⊆ U := by
      intro h
      obtain ⟨v,_,heq⟩ := mem_image.mp C.property
      have hv : v ∈ C.val := heq ▸ freeComponent_self G v
      exact outside_not_inside G x C.val U hU (h hv) hv
    simp only [j, hn, false_and, not_false_eq_true, and_true, false_or]
    constructor
    · intro hm
      have heI : e ∈ I.val := hI ▸ attachmentAt_of_meets G x C.val U hU e heD hepos hm
      obtain ⟨K,hK,heK,hu⟩ := unique_attachment_group G x C.val e heD hepos
      have heq : J.val = I.val := (hu J.val J.property heJ).trans (hu I.val I.property heI).symm
      have hJI : J = I := Subtype.ext heq
      rw [hJI]
    · intro hj
      have heq : J = I := by cases hj; rfl
      have heI : e ∈ attachmentAt G x C.val U := hI.symm ▸ (heq ▸ heJ)
      exact cut_link_meets G U e (mem_inter.mp (mem_filter.mp heI).1).2
  · have hiff : D.val ⊆ U ↔ linkMeets G U e := by
      constructor
      · intro h
        exact (cut_link_meets G _ e heD).imp (fun hm => h hm) (fun hm => h hm)
      · intro hm
        obtain ⟨v,hvD,hv⟩ : ∃ v ∈ D.val, v ∈ G.linkEnds e := by
          rcases cut_link_meets G _ e heD with h | h
          · exact ⟨_,h,by simp [Instance.linkEnds]⟩
          · exact ⟨_,h,by simp [Instance.linkEnds]⟩
        have hnot := disjoint_left.mp (component_disjoint_of_ne G _ _ D.property C.property hD) hvD
        have hvU := outside_mem_of_link G x C.val U hU e hepos hm hv hnot
        exact outside_contains_component G x C.val U D.val C.property hU D.property hvD hvU
    have hne : j ≠ ⟨C,I⟩ := fun heq => hD (congrArg (fun s : GroupIndex G x => s.1.val) heq)
    change ((D.val ⊆ U ∧ ¬ linkMeets G U e) ∨ (linkMeets G U e ∧ ¬ D.val ⊆ U)) ↔ _
    rw [hiff]
    simp [hne]

private theorem connected_forest_card {V L : Type} [Fintype V] [Fintype L]
    (ends : L → V × V) (hV : 2 ≤ Fintype.card V)
    (hforest : ∀ i : L, ∃ U : Finset V, ∀ j : L, separatesEndpoints U (ends j) ↔ j = i)
    (hconn : ∀ U : Finset V, U.Nonempty → U ≠ univ → ∃ j, separatesEndpoints U (ends j)) :
    Fintype.card L + 1 = Fintype.card V := by
  classical
  let v := Fintype.equivFin V
  let l := Fintype.equivFin L
  let J : Instance := {
    n := Fintype.card V
    f := Fintype.card L
    m := 0
    two_vertices := hV
    free := fun j => (v (ends (l.symm j)).1, v (ends (l.symm j)).2)
    link := fun j => Fin.elim0 j
    link_loopless := fun j => Fin.elim0 j
    forest := by
      intro i
      obtain ⟨U,hU⟩ := hforest (l.symm i)
      refine ⟨U.map v.toEmbedding, ?_⟩
      intro j
      have hm (a : V) : v a ∈ U.map v.toEmbedding ↔ a ∈ U := mem_map' _
      have heq : l.symm j = l.symm i ↔ j = i := l.symm.injective.eq_iff
      simpa only [crossesShore, separatesEndpoints, hm, heq] using hU (l.symm j)
  }
  have hc : J.Connected (J.installed ∅) := by
    intro U hU
    let W : Finset V := U.map v.symm.toEmbedding
    have hW (a : V) : a ∈ W ↔ v a ∈ U := by
      have hm : v.symm (v a) ∈ W ↔ v a ∈ U := mem_map' _
      simpa only [Equiv.symm_apply_apply] using hm
    have hnon : W.Nonempty := by
      obtain ⟨a,ha⟩ := hU.1
      exact ⟨v.symm a, (hW _).mpr (by simpa using ha)⟩
    have hproper : W ≠ univ := by
      intro h
      apply hU.2
      exact eq_univ_of_forall fun a => by simpa using (hW (v.symm a)).mp (h ▸ mem_univ _)
    obtain ⟨i,hi⟩ := hconn W hnon hproper
    refine ⟨Sum.inl (l i), mem_filter.mpr ⟨by simp [Instance.installed], ?_⟩⟩
    change crossesShore U (v (ends (l.symm (l i))).1, v (ends (l.symm (l i))).2)
    simpa [separatesEndpoints, crossesShore, hW] using hi
  have hcount := count_forest_components J univ
  rw [card_univ, Fintype.card_fin] at hcount
  have he : (univ : Finset (Fin J.f)).map Function.Embedding.inl = J.installed ∅ := by
    ext (i | j) <;> simp [Instance.installed]
  rw [he, count_connected_components J _ hc] at hcount
  exact hcount

private theorem incidence_connected (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (Y : Finset (IncidenceVertex G x)) (hY : Y.Nonempty) (hY' : Y ≠ univ) :
    ∃ i : GroupIndex G x, separatesEndpoints Y (incidenceEnds G x i) := by
  classical
  by_contra hn
  have hpass (i : GroupIndex G x) :
      Sum.inl i.1 ∈ Y ↔ Sum.inr (groupBlock G x i) ∈ Y := by
    have hh : ¬ separatesEndpoints Y (incidenceEnds G x i) := fun h => hn ⟨i,h⟩
    constructor
    · intro h
      by_contra hn'
      exact hh (Or.inl ⟨h, hn'⟩)
    · intro h
      by_contra hn'
      exact hh (Or.inr ⟨h, hn'⟩)
  have hblock (C : ComponentIndex G) (B : BlockIndex G x) (e : Fin G.m)
      (heC : e ∈ G.cutLinks C.val) (heB : e ∈ B.val) :
      Sum.inl C ∈ Y ↔ Sum.inr B ∈ Y := by
    have hpos := (mem_filter.mp (exteriorBlock_subset_positive G x B.val B.property heB)).2
    obtain ⟨I,hI,heI,_⟩ := unique_attachment_group G x C.val e heC hpos
    let i : GroupIndex G x := ⟨C,⟨I,hI⟩⟩
    have hB : groupBlock G x i = B := by
      apply Subtype.ext
      exact (exteriorBlock_eq_of_mem G x _ (groupBlock G x i).property e
        (mem_groupBlock G x i e heI)).trans (exteriorBlock_eq_of_mem G x _ B.property e heB).symm
    have hp := hpass i
    rwa [hB] at hp
  let c (v : Fin G.n) : ComponentIndex G := ⟨freeComponent G v, freeComponent_mem G v⟩
  let W : Shore G := univ.filter fun v => Sum.inl (c v) ∈ Y
  have hW (v : Fin G.n) : v ∈ W ↔ Sum.inl (c v) ∈ Y := by simp [W]
  have hsides (e : Fin G.m) (he : 0 < x e) :
      (G.link e).1 ∈ W ↔ (G.link e).2 ∈ W := by
    rw [hW, hW]
    by_cases hx' : e ∈ G.external
    · let B : BlockIndex G x :=
        ⟨exteriorBlockOf G x e, exteriorBlockOf_mem G x e (mem_filter.mpr ⟨hx',he⟩)⟩
      have heB : e ∈ B.val := (mem_exteriorBlockOf G x e e).mpr
        ⟨mem_filter.mpr ⟨hx',he⟩, Relation.ReflTransGen.refl⟩
      obtain ⟨h₁,h₂⟩ := external_crosses_end_components G e hx'
      exact (hblock (c (G.link e).1) B e h₁ heB).trans (hblock (c (G.link e).2) B e h₂ heB).symm
    · have hc : G.freeConnected univ (G.link e).1 (G.link e).2 := by
        simpa [Instance.external] using hx'
      have heq : c (G.link e).1 = c (G.link e).2 :=
        Subtype.ext ((freeComponent_eq_iff G _ _).mpr hc)
      rw [heq]
  have hf : G.cutFree W = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro e he
    rw [cutFree_mem_crosses, crosses_iff_mem_disagrees, hW, hW] at he
    apply he
    have hconn : G.freeConnected univ (G.free e).1 (G.free e).2 := by
      intro U hu hv
      exact ⟨e, mem_inter.mpr ⟨(cutFree_mem_crosses G U e).mpr (Or.inl ⟨hu,hv⟩), mem_univ _⟩⟩
    have heq : c (G.free e).1 = c (G.free e).2 :=
      Subtype.ext ((freeComponent_eq_iff G _ _).mpr hconn)
    rw [heq]
  have htriv : W = ∅ ∨ W = univ := by
    by_contra! hh
    have hcut := base_cut G x hx W ⟨hh.1,hh.2⟩
    have hmass : G.mass x (G.cutLinks W) ≤ 0 := by
      apply sum_nonpos
      intro e he
      by_contra! hpos
      exact ((crosses_iff_mem_disagrees G W (G.link e)).mp ((cutLinks_mem_crosses G W e).mp he))
        (hsides e hpos)
    simp only [hf, card_empty, Nat.cast_zero, zero_add] at hcut
    linarith
  have hl (C : ComponentIndex G) : ∃ v, (v ∈ W ↔ Sum.inl C ∈ Y) := by
    obtain ⟨a,_,he⟩ := mem_image.mp C.property
    have hh : c a = C := Subtype.ext he
    refine ⟨a, ?_⟩
    rw [hW, hh]
  have hr (B : BlockIndex G x) : ∃ C : ComponentIndex G, (Sum.inl C ∈ Y ↔ Sum.inr B ∈ Y) := by
    obtain ⟨e,he⟩ := exteriorBlock_nonempty G x B.val B.property
    have hx' := (mem_filter.mp (exteriorBlock_subset_positive G x B.val B.property he)).1
    exact ⟨c (G.link e).1, hblock _ B e (external_crosses_end_components G e hx').1 he⟩
  have hall (p : IncidenceVertex G x) : ∃ v, (v ∈ W ↔ p ∈ Y) := by
    cases p with
    | inl C => exact hl C
    | inr B =>
      obtain ⟨C,hC⟩ := hr B
      obtain ⟨v,hv⟩ := hl C
      exact ⟨v,hv.trans hC⟩
  rcases htriv with he | he
  · obtain ⟨p,hp⟩ := hY
    obtain ⟨v,hv⟩ := hall p
    exact notMem_empty v (he ▸ hv.mpr hp)
  · apply hY'
    apply eq_univ_of_forall
    intro p
    obtain ⟨v,hv⟩ := hall p
    exact hv.mp (he ▸ mem_univ _)

private theorem incidence_card (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (hk : 2 ≤ G.components.card) :
    (∑ C ∈ G.components, (G.attachmentGroups x C).card) + 1 =
      G.components.card + (G.exteriorBlocks x).card := by
  have hv : Fintype.card (IncidenceVertex G x) = G.components.card + (G.exteriorBlocks x).card := by
    simp [Fintype.card_sum]
  have hV : 2 ≤ Fintype.card (IncidenceVertex G x) := by
    rw [hv]
    omega
  have h := connected_forest_card (incidenceEnds G x) hV
    (incidence_fundamental_cut G x) (incidence_connected G x hx)
  rw [hv, Fintype.card_sigma] at h
  simpa [← Finset.sum_attach G.components (fun C => (G.attachmentGroups x C).card)] using h

theorem exteriorGroupAccounting (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (hk : 2 ≤ G.components.card) :
    (∀ C ∈ G.components, ∀ I ∈ G.attachmentGroups x C, 2 ≤ G.mass x I) ∧
    (∑ C ∈ G.components, (G.attachmentGroups x C).card) + 1 =
      G.components.card + (G.exteriorBlocks x).card ∧
    (∑ C ∈ G.components, ∑ I ∈ G.attachmentGroups x C, (G.mass x I - 2)) =
      2 * G.blockExcess x ∧
    0 ≤ G.blockExcess x ∧
    G.leafExteriorExcess x ≤ G.blockExcess x + G.countedGroupCount x := by
  have hm : ∀ C ∈ G.components, ∀ I ∈ G.attachmentGroups x C, 2 ≤ G.mass x I :=
    fun C hC I hI => attachment_group_mass G x hx C hC I hI
  have hcard := incidence_card G x hx hk
  have hcardQ : ((∑ C ∈ G.components, (G.attachmentGroups x C).card : ℕ) : ℚ) + 1 =
      (G.components.card : ℚ) + (G.exteriorBlocks x).card := by exact_mod_cast hcard
  have hsum :
      (∑ C ∈ G.components, ∑ I ∈ G.attachmentGroups x C, (G.mass x I - 2)) =
        2 * G.blockExcess x := by
    simp only [sum_sub_distrib, attachment_mass_sum G x hx, sum_const, nsmul_eq_mul]
    rw [(leaf_exterior_mass G x hx hk).2.1]
    simp only [← sum_mul, ← Nat.cast_sum, Instance.blockExcess, Instance.leafExteriorExcess]
    linarith
  have hnon : 0 ≤ G.blockExcess x := by
    have h := sum_nonneg (fun C hC =>
      sum_nonneg (fun I hI => sub_nonneg.mpr (hm C hC I hI)))
    change 0 ≤ (∑ C ∈ G.components, ∑ I ∈ G.attachmentGroups x C, (G.mass x I - 2)) at h
    rw [hsum] at h
    linarith
  have hcount : (∑ C ∈ G.components, (G.attachmentGroups x C).card) ≤
      G.components.card + G.countedGroupCount x := by
    let selected (C : Shore G) :=
      2 ≤ (G.attachmentGroups x C).card ∨ (G.anchorlessComponents x C).Nonempty
    have hh (C : Shore G) (_ : C ∈ G.components) :
        (G.attachmentGroups x C).card ≤ 1 +
          if selected C then (G.attachmentGroups x C).card else 0 := by
      by_cases h : selected C
      · simp [h]
      · have hl : ¬ 2 ≤ (G.attachmentGroups x C).card := fun hh => h (Or.inl hh)
        simp [h]
        omega
    have hh' := sum_le_sum hh
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_filter] at hh'
    exact hh'
  have hcountQ : ((∑ C ∈ G.components, (G.attachmentGroups x C).card : ℕ) : ℚ) ≤
      (G.components.card : ℚ) + G.countedGroupCount x := by exact_mod_cast hcount
  refine ⟨hm,hcard,hsum,hnon,?_⟩
  unfold Instance.blockExcess
  linarith

end

end BoundedWeights.ExactLP
