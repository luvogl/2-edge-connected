module

public import Solution.Optimization.ExactLP.TreeCuts
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.TreeCuts

/-! # Directed cut uncrossing, laminar balances, and rooted cut points -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

/-! ### Capacities and projection for the rooted branching construction -/

private noncomputable def enteringArcs (G : Instance) (T : Finset (Arc G))
    (U : Shore G) : Finset (Arc G) := by
  classical
  exact T.filter fun a => (G.arcEnds a).1 ∉ U ∧ (G.arcEnds a).2 ∈ U

private theorem mem_enteringArcs (G : Instance) (T : Finset (Arc G)) (U : Shore G)
    (a : Arc G) : a ∈ enteringArcs G T U ↔
      a ∈ T ∧ (G.arcEnds a).1 ∉ U ∧ (G.arcEnds a).2 ∈ U := by
  classical
  exact mem_filter

private theorem enteringArcs_inter_univ (G : Instance) (T : Finset (Arc G))
    (U : Shore G) : enteringArcs G univ U ∩ T = enteringArcs G T U := by
  classical
  ext a
  simp only [mem_inter,mem_enteringArcs,mem_univ,true_and]
  tauto

private def arcCapacity (G : Instance) (x : Point G) (e : Edge G) : ℚ :=
  Sum.elim (fun _ => 1) x e

private def rootedArcPoint (G : Instance) (x : Point G) (r : Fin G.n)
    (a : Arc G) : ℚ :=
  if (G.arcEnds a).2 = r then 0 else arcCapacity G x a.1

private theorem rootedArcPoint_boxes (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (r : Fin G.n) (a : Arc G) : 0 ≤ rootedArcPoint G x r a ∧ rootedArcPoint G x r a ≤ 1 := by
  unfold rootedArcPoint
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · rcases a with ⟨e,b⟩
    cases e with
    | inl i => exact ⟨zero_le_one,le_rfl⟩
    | inr e => exact base_boxes G x hx e

private theorem sum_arc_orientations (G : Instance) (f : Arc G → ℚ) :
    (∑ a, f a) = ∑ e : Edge G, (f (e,false) + f (e,true)) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [show (univ : Finset Bool) = {false,true} by decide]
  simp

private theorem rootedArcPoint_entering_sum (G : Instance) (x : Point G) (r : Fin G.n)
    (U : Shore G) (hr : r ∉ U) :
    (∑ a ∈ enteringArcs G univ U, rootedArcPoint G x r a) =
      (G.cutFree U).card + G.mass x (G.cutLinks U) := by
  classical
  have hrw (a : Arc G) :
      (if a ∈ enteringArcs G univ U then rootedArcPoint G x r a else 0) =
      if (G.arcEnds a).1 ∉ U ∧ (G.arcEnds a).2 ∈ U then arcCapacity G x a.1 else 0 := by
    simp only [mem_enteringArcs, mem_univ, true_and]
    split
    · rename_i h
      have hn : (G.arcEnds a).2 ≠ r := fun heq => hr (heq ▸ h.2)
      simp [rootedArcPoint, hn]
    · rfl
  have hcut (e : Edge G) :
      ((if (G.arcEnds (e,false)).1 ∉ U ∧ (G.arcEnds (e,false)).2 ∈ U
          then arcCapacity G x e else 0) +
       (if (G.arcEnds (e,true)).1 ∉ U ∧ (G.arcEnds (e,true)).2 ∈ U
          then arcCapacity G x e else 0)) =
      if G.crosses U (G.ends e) then arcCapacity G x e else 0 := by
    by_cases h₁ : (G.ends e).1 ∈ U <;> by_cases h₂ : (G.ends e).2 ∈ U <;>
      simp [Instance.arcEnds, Instance.crosses, crossesShore, h₁, h₂]
  rw [matching_sum_univ_indicator]
  simp_rw [hrw]
  rw [sum_arc_orientations]
  simp_rw [hcut]
  rw [Fintype.sum_sum_type, mass_as_sum]
  simp only [Instance.ends, Sum.elim_inl, Sum.elim_inr, arcCapacity,
    ← cutFree_mem_crosses, ← cutLinks_mem_crosses, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter]

private theorem rootedArcPoint_feasible (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (r : Fin G.n) (U : Shore G) (hne : U.Nonempty) (hr : r ∉ U) :
    2 ≤ ∑ a ∈ enteringArcs G univ U, rootedArcPoint G x r a := by
  rw [rootedArcPoint_entering_sum G x r U hr]
  exact base_cut G x hx U ⟨hne,fun h => hr (h ▸ mem_univ r)⟩

private theorem rootedArcPoint_paid_sum (G : Instance) (x : Point G) (r : Fin G.n) :
    (∑ a ∈ G.paidArcs univ, rootedArcPoint G x r a) =
      2 * G.cost x - G.mass x (G.cutLinks {r}) := by
  classical
  have hpaid (e : Fin G.m) :
      (rootedArcPoint G x r (Sum.inr e,false) + rootedArcPoint G x r (Sum.inr e,true)) =
        2 * x e - (if e ∈ G.cutLinks {r} then x e else 0) := by
    simp only [cutLinks_singleton_mem]
    have hne := G.link_loopless e
    by_cases h₁ : (G.link e).1 = r <;> by_cases h₂ : (G.link e).2 = r <;>
      simp_all [rootedArcPoint, Instance.arcEnds, Instance.ends, arcCapacity,
        Instance.linkEnds, eq_comm] <;> ring
  rw [matching_sum_univ_indicator, sum_arc_orientations, Fintype.sum_sum_type]
  simp only [Instance.paidArcs, mem_filter, mem_univ, true_and,
    Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, ite_false, ite_true, add_zero,
    sum_const_zero, zero_add]
  simp_rw [hpaid]
  rw [sum_sub_distrib, ← mul_sum, ← mass_as_sum]
  rfl

private theorem edgeCut_card_ge_entering (G : Instance) (T : Finset (Arc G)) (U : Shore G) :
    (enteringArcs G T U).card ≤ (G.edgeCut (G.installed (G.projectArcs T)) U).card := by
  classical
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨e,b⟩ ha
    obtain ⟨he,ht,hh⟩ := (mem_enteringArcs G T U (e,b)).mp ha
    change e ∈ G.edgeCut (G.installed (G.projectArcs T)) U
    rw [Instance.edgeCut, mem_filter]
    refine ⟨?_,?_⟩
    · cases e with
      | inl i => simp [Instance.installed]
      | inr e =>
        cases b <;> simp [Instance.installed, Instance.projectArcs, he]
    · cases b <;>
        simp_all [Instance.arcEnds, Instance.crosses, crossesShore]
  · rintro ⟨e,b⟩ ha ⟨f,c⟩ hb h
    change e = f at h
    subst f
    obtain ⟨_,ht,hh⟩ := (mem_enteringArcs G T U (e,b)).mp ha
    obtain ⟨_,ht',hh'⟩ := (mem_enteringArcs G T U (e,c)).mp hb
    cases b <;> cases c <;> simp_all [Instance.arcEnds]

private theorem arc_projection_augments (G : Instance) (r : Fin G.n) (T : Finset (Arc G))
    (hT : ∀ U : Shore G, U.Nonempty → r ∉ U → 2 ≤ (enteringArcs G T U).card) :
    G.Augments (G.projectArcs T) := by
  classical
  intro U hU
  rw [← card_disjSum, ← edgeCut_installed]
  by_cases hr : r ∈ U
  · have hne : (univ \ U).Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro he
      exact hU.2 (eq_of_subset_of_card_le (subset_univ _) (by
        have hc := card_sdiff_add_card_eq_card (subset_univ U)
        rw [he,card_empty,zero_add] at hc
        exact hc.ge))
    rw [← edgeCut_compl G _ U]
    exact (hT _ hne (by simp [hr])).trans (edgeCut_card_ge_entering G T _)
  · exact (hT U hU.1 hr).trans (edgeCut_card_ge_entering G T U)

private def paidArcCost (G : Instance) (c : Point G) (a : Arc G) : ℚ :=
  Sum.elim (fun _ => 0) c a.1

private theorem exists_projected_arc_choice (G : Instance) (T : Finset (Arc G)) :
    ∃ chooseArc : Fin G.m → Arc G, Function.Injective chooseArc ∧
      (∀ e, (chooseArc e).1 = Sum.inr e) ∧
      ∀ e ∈ G.projectArcs T, chooseArc e ∈ G.paidArcs T := by
  classical
  let chooseArc : Fin G.m → Arc G := fun e =>
    (Sum.inr e, decide ((Sum.inr e,true) ∈ T))
  refine ⟨chooseArc,fun _ _ h => Sum.inr.inj (congrArg Prod.fst h),fun _ => rfl,?_⟩
  intro e he
  have hm : (Sum.inr e,true) ∈ T ∨ (Sum.inr e,false) ∈ T := by
    simpa [Instance.projectArcs] using he
  rcases hm with ht | hf
  · simp [chooseArc,Instance.paidArcs,ht]
  · by_cases ht : (Sum.inr e,true) ∈ T <;> simp [chooseArc,Instance.paidArcs,ht,hf]

private theorem arc_projection_card_le (G : Instance) (T : Finset (Arc G)) :
    (G.projectArcs T).card ≤ (G.paidArcs T).card := by
  obtain ⟨chooseArc,hinj,_,hm⟩ := exists_projected_arc_choice G T
  exact card_le_card_of_injOn chooseArc hm hinj.injOn

private theorem arc_projection_cost_le (G : Instance) (T : Finset (Arc G)) (c : Point G)
    (hc : ∀ e, 0 ≤ c e) :
    (∑ e ∈ G.projectArcs T, c e) ≤ ∑ a ∈ T, paidArcCost G c a := by
  classical
  obtain ⟨chooseArc,hinj,he,hm⟩ := exists_projected_arc_choice G T
  have hsub : (G.projectArcs T).image chooseArc ⊆ T := by
    intro a ha
    obtain ⟨e,heT,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp (hm e heT)).1
  calc
    (∑ e ∈ G.projectArcs T, c e) =
        ∑ a ∈ (G.projectArcs T).image chooseArc, paidArcCost G c a := by
      rw [sum_image hinj.injOn]
      apply sum_congr rfl
      intro e _
      simp [paidArcCost,he e]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => by
      rcases a with ⟨a,b⟩
      cases a with
      | inl i => exact le_rfl
      | inr e => exact hc e

private theorem arc_projection_supported (G : Instance) (x : Point G) (r : Fin G.n)
    (T : Finset (Arc G)) (hT : ∀ a ∈ T, 0 < rootedArcPoint G x r a) :
    ∀ e ∈ G.projectArcs T, 0 < x e := by
  intro e he
  have hm : (Sum.inr e,true) ∈ T ∨ (Sum.inr e,false) ∈ T := by
    simpa [Instance.projectArcs] using he
  obtain ⟨b,hb⟩ : ∃ b : Bool, (Sum.inr e,b) ∈ T :=
    hm.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  have h := hT _ hb
  unfold rootedArcPoint at h
  split at h
  · exact (lt_irrefl (0 : ℚ) h).elim
  · exact h

/-- Two arc-disjoint rooted arborescences project to a feasible augmentation. -/
theorem rooted_arborescences_project (G : Instance) (r : Fin G.n)
    (T₁ T₂ : Finset (Arc G)) (h₁ : G.OutArborescence r T₁) (h₂ : G.OutArborescence r T₂)
    (hd : Disjoint T₁ T₂) : G.Augments (G.projectArcs (T₁ ∪ T₂)) := by
  classical
  apply arc_projection_augments G r
  intro U hU hr
  obtain ⟨a,ha,hat,hah⟩ := h₁.2 U hU hr
  obtain ⟨b,hb,hbt,hbh⟩ := h₂.2 U hU hr
  have hn : a ≠ b := fun heq => disjoint_left.mp hd ha (heq ▸ hb)
  have hs : {a,b} ⊆ enteringArcs G (T₁ ∪ T₂) U := by
    intro c hc
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact (mem_enteringArcs _ _ _ _).mpr ⟨mem_union_left _ ha,hat,hah⟩
    · exact (mem_enteringArcs _ _ _ _).mpr ⟨mem_union_right _ hb,hbt,hbh⟩
  simpa [hn] using card_le_card hs

private theorem rootedArcPoint_paid_saving (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (r : Fin G.n) (hr : (G.cutFree {r}).card ≤ 1) :
    2 * G.cost x - G.mass x (G.cutLinks {r}) ≤ 2 * G.cost x - 1 := by
  have hc := base_cut G x hx {r} (singleton_proper G r)
  have h : ((G.cutFree {r}).card : ℚ) ≤ 1 := by exact_mod_cast hr
  linarith

/-! ### Uncrossing tight directed cuts -/

private def directedCutValue {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (w : E → ℚ) (U : Finset V) : ℚ :=
  ∑ e, if tail e ∉ U ∧ head e ∈ U then w e else 0

private abbrev betweenShoreDifferences {V : Type*} [DecidableEq V]
    (U S : Finset V) (a b : V) : Prop :=
  (a ∈ U \ S ∧ b ∈ S \ U) ∨ (a ∈ S \ U ∧ b ∈ U \ S)

private theorem directedCutValue_uncross_difference {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (w : E → ℚ) (U S : Finset V) :
    directedCutValue tail head w U + directedCutValue tail head w S -
      (directedCutValue tail head w (U ∩ S) + directedCutValue tail head w (U ∪ S)) =
    ∑ e, if betweenShoreDifferences U S (tail e) (head e) then w e else 0 := by
  classical
  simp only [directedCutValue, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases ha : tail e ∈ U <;> by_cases hb : head e ∈ U <;>
    by_cases ha' : tail e ∈ S <;> by_cases hb' : head e ∈ S <;>
    simp [betweenShoreDifferences,ha,hb,ha',hb']

private def LaminarPair {V : Type*} [DecidableEq V] (U S : Finset V) : Prop :=
  U ⊆ S ∨ S ⊆ U ∨ Disjoint U S

private theorem LaminarPair.comm {V : Type*} [DecidableEq V] {U S : Finset V} :
    LaminarPair U S → LaminarPair S U := by
  rintro (h | h | h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

private theorem laminarPair_inter_union {V : Type*} [DecidableEq V]
    {U S W : Finset V} (hne : (U ∩ S).Nonempty)
    (hu : LaminarPair W U) (hs : LaminarPair W S) :
    LaminarPair W (U ∩ S) ∧ LaminarPair W (U ∪ S) := by
  have hn : ¬ Disjoint U S := fun h => hne.ne_empty (disjoint_iff_inter_eq_empty.mp h)
  rcases hu with hu | hu | hu <;> rcases hs with hs | hs | hs
  · exact ⟨Or.inl (subset_inter hu hs), Or.inl (hu.trans subset_union_left)⟩
  · exact ⟨Or.inr (Or.inl (inter_subset_right.trans hs)), Or.inl (hu.trans subset_union_left)⟩
  · exact ⟨Or.inr (Or.inr (hs.mono_right inter_subset_right)), Or.inl (hu.trans subset_union_left)⟩
  · exact ⟨Or.inr (Or.inl (inter_subset_left.trans hu)), Or.inl (hs.trans subset_union_right)⟩
  · exact ⟨Or.inr (Or.inl (inter_subset_left.trans hu)), Or.inr (Or.inl (union_subset hu hs))⟩
  · exact (hn (hs.mono_left hu)).elim
  · exact ⟨Or.inr (Or.inr (hu.mono_right inter_subset_left)), Or.inl (hs.trans subset_union_right)⟩
  · exact (hn (hu.symm.mono_right hs)).elim
  · exact ⟨Or.inr (Or.inr (hu.mono_right inter_subset_left)), Or.inr (Or.inr (disjoint_union_right.mpr ⟨hu,hs⟩))⟩

private theorem directedCutValue_tight_uncross {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (r : V) (k : ℚ) (x : E → ℚ) (hx : ∀ e, 0 ≤ x e)
    (hf : ∀ U : Finset V, U.Nonempty → r ∉ U → k ≤ directedCutValue tail head x U)
    (U S : Finset V) (hrU : r ∉ U) (hrS : r ∉ S) (hne : (U ∩ S).Nonempty)
    (hU : directedCutValue tail head x U = k)
    (hS : directedCutValue tail head x S = k) :
    directedCutValue tail head x (U ∩ S) = k ∧
      directedCutValue tail head x (U ∪ S) = k ∧
      ∀ d : E → ℚ, (∀ e, x e = 0 → d e = 0) →
        directedCutValue tail head d U + directedCutValue tail head d S =
          directedCutValue tail head d (U ∩ S) + directedCutValue tail head d (U ∪ S) := by
  classical
  have hI := hf (U ∩ S) hne (by simp [hrU])
  have hJ := hf (U ∪ S) (hne.mono (inter_subset_left.trans subset_union_left)) (by simp [hrU,hrS])
  have hsub := directedCutValue_uncross_difference tail head x U S
  have hn (e : E) (_ : e ∈ (univ : Finset E)) :
      0 ≤ (if betweenShoreDifferences U S (tail e) (head e) then x e else 0) :=
    by split <;> first | exact hx e | exact le_rfl
  have hsum := sum_nonneg hn
  have hIe : directedCutValue tail head x (U ∩ S) = k := by linarith
  have hJe : directedCutValue tail head x (U ∪ S) = k := by linarith
  have hz : (∑ e, if betweenShoreDifferences U S (tail e) (head e) then x e else 0) = 0 := by
    rw [← hsub,hU,hS,hIe,hJe,sub_self]
  have he := (sum_eq_zero_iff_of_nonneg hn).mp hz
  refine ⟨hIe,hJe,?_⟩
  intro d hd
  apply sub_eq_zero.mp
  rw [directedCutValue_uncross_difference]
  apply sum_eq_zero
  intro e _
  by_cases hb : betweenShoreDifferences U S (tail e) (head e)
  · rw [ite_eq_left hb]
    exact hd e (by simpa [hb] using he e (mem_univ e))
  · exact ite_eq_right hb

/-- A laminar family of tight rooted cuts determines every tight cut equation
on directions supported by the positive arc variables. -/
private theorem tight_directed_cuts_laminar {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (tail head : E → V) (r : V) (k : ℚ) (x : E → ℚ) (hx : ∀ e, 0 ≤ x e)
    (hf : ∀ U : Finset V, U.Nonempty → r ∉ U → k ≤ directedCutValue tail head x U) :
    ∃ F : Finset (Finset V),
      (∀ U ∈ F, U.Nonempty ∧ r ∉ U ∧ directedCutValue tail head x U = k) ∧
      (∀ U ∈ F, ∀ S ∈ F, LaminarPair U S) ∧
      ∀ d : E → ℚ, (∀ e, x e = 0 → d e = 0) →
        (∀ U ∈ F, directedCutValue tail head d U = 0) →
        ∀ U : Finset V, U.Nonempty → r ∉ U → directedCutValue tail head x U = k →
          directedCutValue tail head d U = 0 := by
  classical
  let tight (U : Finset V) : Prop :=
    U.Nonempty ∧ r ∉ U ∧ directedCutValue tail head x U = k
  let valid (F : Finset (Finset V)) : Prop :=
    (∀ U ∈ F, tight U) ∧ ∀ U ∈ F, ∀ S ∈ F, LaminarPair U S
  let choices : Finset (Finset (Finset V)) := univ.filter valid
  have hchoices : choices.Nonempty := ⟨∅,by simp [choices,valid]⟩
  obtain ⟨F,hF,hmax⟩ := exists_max_image choices card hchoices
  have hvalid : valid F := (mem_filter.mp hF).2
  refine ⟨F,hvalid.1,hvalid.2,?_⟩
  intro d hd hvanish U hU hrU htU
  by_contra h0
  let violators : Finset (Finset V) :=
    univ.filter (fun S => tight S ∧ directedCutValue tail head d S ≠ 0)
  let crosses (S : Finset V) := F.filter (fun W => ¬ LaminarPair W S)
  have hbad : violators.Nonempty := ⟨U,mem_filter.mpr ⟨mem_univ _,⟨hU,hrU,htU⟩,h0⟩⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image violators (card ∘ crosses) hbad
  obtain ⟨⟨hneS,hrS,htS⟩,hdS⟩ := (mem_filter.mp hS).2
  have hSn : S ∉ F := fun h => hdS (hvanish S h)
  have hn : (crosses S).Nonempty := by
    by_contra hempty
    have hpair (W : Finset V) (hW : W ∈ F) : LaminarPair W S := by
      by_contra hnot
      exact hempty ⟨W,mem_filter.mpr ⟨hW,hnot⟩⟩
    have hins : valid (insert S F) := by
      constructor
      · intro W hW
        rcases mem_insert.mp hW with rfl | hW
        · exact ⟨hneS,hrS,htS⟩
        · exact hvalid.1 W hW
      · intro A hA B hB
        rcases mem_insert.mp hA with ha | hAF
        · subst A
          rcases mem_insert.mp hB with hb | hBF
          · subst B
            exact Or.inl subset_rfl
          · exact (hpair B hBF).comm
        · rcases mem_insert.mp hB with hb | hBF
          · subst B
            exact hpair A hAF
          · exact hvalid.2 A hAF B hBF
    have h := hmax _ (mem_filter.mpr ⟨mem_univ _,hins⟩)
    rw [card_insert_of_notMem hSn] at h
    omega
  obtain ⟨B,hB⟩ := hn
  obtain ⟨hBF,hBC⟩ := mem_filter.mp hB
  obtain ⟨_,hrB,htB⟩ := hvalid.1 B hBF
  have hinter : (B ∩ S).Nonempty := by
    by_contra hn
    exact hBC (Or.inr (Or.inr (disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp hn))))
  obtain ⟨htI,htJ,hmod⟩ :=
    directedCutValue_tight_uncross tail head r k x hx hf B S hrB hrS hinter htB htS
  have hI : crosses (B ∩ S) ⊆ crosses S := by
    intro W hW
    obtain ⟨hWF,hnW⟩ := mem_filter.mp hW
    refine mem_filter.mpr ⟨hWF,fun hl => hnW ?_⟩
    exact (laminarPair_inter_union hinter (hvalid.2 W hWF B hBF) hl).1
  have hJ : crosses (B ∪ S) ⊆ crosses S := by
    intro W hW
    obtain ⟨hWF,hnW⟩ := mem_filter.mp hW
    refine mem_filter.mpr ⟨hWF,fun hl => hnW ?_⟩
    exact (laminarPair_inter_union hinter (hvalid.2 W hWF B hBF) hl).2
  have hz (T : Finset V) (ht : tight T) (hsub : crosses T ⊆ crosses S)
      (hn : LaminarPair B T) : directedCutValue tail head d T = 0 := by
    by_contra hdT
    have hlt := card_lt_card ((ssubset_iff_of_subset hsub).mpr
      ⟨B,hB,fun hm => (mem_filter.mp hm).2 hn⟩)
    exact (not_lt_of_ge (hmin T (mem_filter.mpr ⟨mem_univ _,ht,hdT⟩))) hlt
  have hdI := hz (B ∩ S) ⟨hinter,by simp [hrB],htI⟩ hI (Or.inr (Or.inl inter_subset_left))
  have hdJ := hz (B ∪ S) ⟨hinter.mono (inter_subset_left.trans subset_union_left),
    by simp [hrB,hrS],htJ⟩ hJ (Or.inl subset_union_left)
  exact hdS (by simpa [hvanish B hBF,hdI,hdJ] using hmod d hd)

/-! ### Writing laminar cut equations as flow balances -/

private theorem least_laminar_container {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (hV : univ ∈ F)
    (hF : ∀ U ∈ F, ∀ W ∈ F, LaminarPair U W) (A : Finset V) (hA : A.Nonempty) :
    ∃ B ∈ F, ∀ U ∈ F, A ⊆ U ↔ B ⊆ U := by
  classical
  let containers := F.filter (A ⊆ ·)
  have hne : containers.Nonempty := ⟨univ,mem_filter.mpr ⟨hV,subset_univ A⟩⟩
  obtain ⟨B,hB,hmin⟩ := exists_min_image containers card hne
  obtain ⟨hBF,hAB⟩ := mem_filter.mp hB
  refine ⟨B,hBF,fun U hU => ⟨?_, fun hb => hAB.trans hb⟩⟩
  intro hAU
  rcases hF B hBF U hU with hb | hb | hb
  · exact hb
  · exact (eq_of_subset_of_card_le hb (hmin U (mem_filter.mpr ⟨hU,hAU⟩))).ge
  · obtain ⟨v,hv⟩ := hA
    exact (disjoint_left.mp hb (hAB hv) (hAU hv)).elim

private def directedBalance {V E : Type*} [DecidableEq V] [Fintype E]
    (p q : E → Finset V) (d : E → ℚ) (U : Finset V) : ℚ :=
  ∑ e, ((if p e = U then d e else 0) - (if q e = U then d e else 0))

private theorem laminar_cut_balances {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (tail head : E → V) (F : Finset (Finset V)) (hV : univ ∈ F)
    (hF : ∀ U ∈ F, ∀ W ∈ F, LaminarPair U W) :
    ∃ p q : E → Finset V, (∀ e, p e ∈ F ∧ q e ∈ F) ∧
      ∀ (d : E → ℚ) (U : Finset V), U ∈ F →
        directedCutValue tail head d U =
          ∑ W ∈ F.filter (· ⊆ U), directedBalance p q d W := by
  classical
  choose p hpF hp using fun e : E =>
    least_laminar_container F hV hF ({head e} : Finset V) (singleton_nonempty _)
  choose q hqF hq using fun e : E =>
    least_laminar_container F hV hF ({tail e,head e} : Finset V) (insert_nonempty _ _)
  refine ⟨p,q,fun e => ⟨hpF e,hqF e⟩,?_⟩
  intro d U hU
  unfold directedBalance directedCutValue
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have h₁ : p e ⊆ U ↔ head e ∈ U := by
    simpa using (hp e U hU).symm
  have h₂ : q e ⊆ U ↔ tail e ∈ U ∧ head e ∈ U := by
    simpa only [insert_subset_iff,singleton_subset_iff] using (hq e U hU).symm
  rw [sum_sub_distrib]
  simp only [sum_ite_eq, mem_filter, hpF, hqF,
    true_and, h₁, h₂]
  by_cases ht : tail e ∈ U <;> by_cases hh : head e ∈ U <;> simp [ht,hh]

private theorem laminar_balances_mem_subgroup {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (M : AddSubgroup ℚ) (b : Finset V → ℚ)
    (h : ∀ U ∈ F, (∑ W ∈ F.filter (· ⊆ U), b W) ∈ M) :
    ∀ U ∈ F, b U ∈ M := by
  classical
  intro U
  induction U using Finset.strongInductionOn
  rename_i U ih
  intro hU
  let smaller := (F.filter (· ⊆ U)).erase U
  have hs : (∑ W ∈ smaller, b W) ∈ M := by
    apply M.sum_mem
    intro W hW
    have hw := mem_erase.mp hW
    have hwF := mem_filter.mp hw.2
    exact ih W (Finset.ssubset_iff_subset_ne.mpr ⟨hwF.2,hw.1⟩) hwF.1
  have he := sum_erase_add (s := F.filter (· ⊆ U)) (f := b)
    (mem_filter.mpr ⟨hU,subset_rfl⟩)
  have hM := h U hU
  rw [← he] at hM
  simpa [smaller] using M.sub_mem hM hs

private theorem arc_balances_have_kernel {V E : Type*} [DecidableEq V] [Fintype E]
    (p q : E → V) (S : Finset E) (hS : S.Nonempty)
    (hdeg : (¬ ∃ e ∈ S, p e = q e) → ∀ U, (S.filter fun e => p e = U ∨ q e = U).card ≠ 1) :
    ∃ d : E → ℚ, (∀ e ∉ S, d e = 0) ∧ (∃ e ∈ S, d e ≠ 0) ∧
      ∀ U, (∑ e, ((if p e = U then d e else 0) - (if q e = U then d e else 0))) = 0 := by
  classical
  by_cases hloop : ∃ e ∈ S, p e = q e
  · obtain ⟨e,he,heq⟩ := hloop
    let d (f : E) : ℚ := if f = e then 1 else 0
    refine ⟨d,?_,⟨e,he,by simp [d]⟩,?_⟩
    · intro f hf
      simp [d,show f ≠ e from fun h => hf (h.symm ▸ he)]
    · intro U
      apply sum_eq_zero
      intro f _
      by_cases h : f = e
      · subst f
        simp [heq]
      · simp [d,h]
  let endpoints := S.biUnion fun e => {p e,q e}
  have hm (e : E) (he : e ∈ S) : p e ∈ endpoints ∧ q e ∈ endpoints :=
    ⟨mem_biUnion.mpr ⟨e,he,by simp⟩,mem_biUnion.mpr ⟨e,he,by simp⟩⟩
  obtain ⟨e₀,he₀⟩ := hS
  let U₀ := p e₀
  have hU₀ : U₀ ∈ endpoints := (hm e₀ he₀).1
  let incident (U : V) := S.filter fun e => p e = U ∨ q e = U
  have htwo (U : V) (hU : U ∈ endpoints) : 2 ≤ (incident U).card := by
    obtain ⟨e,he,hmU⟩ := mem_biUnion.mp hU
    have hp : 0 < (incident U).card := by
      apply card_pos.mpr
      refine ⟨e,mem_filter.mpr ⟨he,?_⟩⟩
      simpa [eq_comm] using hmU
    have h := hdeg hloop U
    change (incident U).card ≠ 1 at h
    omega
  have hcount : (∑ U ∈ endpoints, (incident U).card) = 2 * S.card := by
    simp only [incident,card_filter]
    rw [sum_comm]
    have hends (e : E) (he : e ∈ S) :
        (endpoints.filter fun U => p e = U ∨ q e = U) = {p e,q e} := by
      ext U
      have he' := hm e he
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨_,h | h⟩
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (rfl | rfl)
        · exact ⟨he'.1,Or.inl rfl⟩
        · exact ⟨he'.2,Or.inr rfl⟩
    calc
      _ = ∑ e ∈ S, 2 := by
        apply sum_congr rfl
        intro e he
        rw [← card_filter,hends e he]
        simp [show p e ≠ q e from fun h => hloop ⟨e,he,h⟩]
      _ = _ := by simp [Nat.mul_comm]
  have hcard : endpoints.card ≤ S.card := by
    have hl := sum_le_sum htwo
    rw [hcount, sum_const, nsmul_eq_mul] at hl
    change endpoints.card * 2 ≤ 2 * S.card at hl
    omega
  let rows := endpoints.erase U₀
  let column (e : S) (U : rows) : ℚ :=
    (if p e = U then 1 else 0) - (if q e = U then 1 else 0)
  have hdep : ¬ LinearIndependent ℚ column := by
    intro h
    have hc := LinearIndependent.fintype_card_le_finrank h
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,Fintype.card_coe,
      card_erase_of_mem hU₀] at hc
    have hp := card_pos.mpr ⟨U₀,hU₀⟩
    omega
  obtain ⟨c,hc,e,he⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let d (e : E) := if h : e ∈ S then c ⟨e,h⟩ else 0
  refine ⟨d,fun e he => by simp [d,he],⟨e,e.property,by simpa [d,e.property] using he⟩,?_⟩
  let b (U : V) : ℚ :=
    ∑ e ∈ S, ((if p e = U then d e else 0) - (if q e = U then d e else 0))
  have hrow (U : V) (hU : U ∈ rows) : b U = 0 := by
    have hu := congrFun hc ⟨U,hU⟩
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,column,mul_sub,
      mul_ite,mul_one,mul_zero] at hu
    unfold b
    rw [← sum_attach S]
    simpa [d] using hu
  have htotal : (∑ U ∈ endpoints, b U) = 0 := by
    unfold b
    rw [sum_comm]
    apply sum_eq_zero
    intro e he
    rw [sum_sub_distrib,sum_ite_eq,sum_ite_eq,ite_eq_left (hm e he).1,ite_eq_left (hm e he).2,sub_self]
  have hzero (U : V) : b U = 0 := by
    by_cases hU : U ∈ endpoints
    · by_cases hEq : U = U₀
      · subst U
        have hr : (∑ U ∈ rows, b U) = 0 := sum_eq_zero hrow
        have ha := sum_erase_add endpoints b hU₀
        rw [htotal] at ha
        change (∑ U ∈ rows, b U) + b U₀ = 0 at ha
        simpa [hr] using ha
      · exact hrow U (mem_erase.mpr ⟨hEq,hU⟩)
    · unfold b
      apply sum_eq_zero
      intro e he
      have hp : p e ≠ U := fun h => hU (h ▸ (hm e he).1)
      have hq : q e ≠ U := fun h => hU (h ▸ (hm e he).2)
      simp [hp,hq]
  intro U
  rw [← sum_subset (subset_univ S) (fun e _ he => by simp [d,he])]
  exact hzero U

/-- A fractional feasible point admits a nonzero perturbation preserving its
active boxes and tight rooted cuts. -/
private theorem fractional_rooted_cut_direction {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (tail head : E → V) (r : V) (k : ℤ) (x : E → ℚ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hf : ∀ U : Finset V, U.Nonempty → r ∉ U → (k : ℚ) ≤ directedCutValue tail head x U)
    (hfrac : ∃ e, 0 < x e ∧ x e < 1) :
    ∃ d : E → ℚ,
      (∀ e, x e = 0 ∨ x e = 1 → d e = 0) ∧ (∃ e, d e ≠ 0) ∧
      ∀ U : Finset V, U.Nonempty → r ∉ U → directedCutValue tail head x U = k →
        directedCutValue tail head d U = 0 := by
  classical
  obtain ⟨F,hF,hlam,hspan⟩ := tight_directed_cuts_laminar tail head r k x (fun e => (hx e).1) hf
  let J := insert univ F
  have hJ : ∀ U ∈ J, ∀ W ∈ J, LaminarPair U W := by
    intro U hU W hW
    rcases mem_insert.mp hU with heq | hu
    · rw [heq]
      exact Or.inr (Or.inl (subset_univ W))
    · rcases mem_insert.mp hW with heq | hw
      · rw [heq]
        exact Or.inl (subset_univ U)
      · exact hlam U hu W hw
  obtain ⟨p,q,hmem,hrows⟩ :=
    laminar_cut_balances tail head J (mem_insert_self _ _) hJ
  let M := (Int.castAddHom ℚ).range
  have hint (z : ℤ) : (z : ℚ) ∈ M := ⟨z,rfl⟩
  have hB : ∀ U ∈ J, directedBalance p q x U ∈ M := by
    apply laminar_balances_mem_subgroup
    intro U hU
    rw [← hrows x U hU]
    rcases mem_insert.mp hU with heq | hu
    · rw [heq,show directedCutValue tail head x univ = 0 by simp [directedCutValue]]
      exact M.zero_mem
    · rw [(hF U hu).2.2]
      exact hint k
  let S := univ.filter fun e => 0 < x e ∧ x e < 1
  obtain ⟨e,he⟩ := hfrac
  have hS : S.Nonempty := ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  let term (U : Finset V) (e : E) :=
    (if p e = U then x e else 0) - (if q e = U then x e else 0)
  have hx_out (e : E) (he : e ∉ S) : x e = 0 ∨ x e = 1 := by
    have hn : ¬ (0 < x e ∧ x e < 1) := fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩)
    have h := hx e
    by_contra! hnot
    exact hn ⟨lt_of_le_of_ne h.1 (Ne.symm hnot.1),lt_of_le_of_ne h.2 hnot.2⟩
  have hfrac_balance (U : Finset V) (hU : U ∈ J) : (∑ e ∈ S, term U e) ∈ M := by
    have hout : (∑ e ∈ univ \ S, term U e) ∈ M := by
      apply M.sum_mem
      intro e he
      have hc : x e ∈ M := by
        rcases hx_out e (mem_sdiff.mp he).2 with h | h
        · rw [h]
          exact M.zero_mem
        · rw [h]
          simpa using hint 1
      exact M.sub_mem (by split <;> first | exact hc | exact M.zero_mem)
        (by split <;> first | exact hc | exact M.zero_mem)
    have h := hB U hU
    change (∑ e, term U e) ∈ M at h
    rw [← sum_sdiff (f := term U) (subset_univ S)] at h
    simpa only [add_sub_cancel_left] using M.sub_mem h hout
  have hdeg (hloop : ¬ ∃ e ∈ S, p e = q e) (U : Finset V) :
      (S.filter fun e => p e = U ∨ q e = U).card ≠ 1 := by
    intro hc
    obtain ⟨f,hf⟩ := card_eq_one.mp hc
    have hm : f ∈ S ∧ (p f = U ∨ q f = U) := mem_filter.mp (hf ▸ mem_singleton_self f)
    have hfU : U ∈ J := by
      rcases hm.2 with h | h
      · rw [← h]
        exact (hmem f).1
      · rw [← h]
        exact (hmem f).2
    have heq : (∑ e ∈ S, term U e) = term U f := by
      rw [← sum_singleton (f := term U) (a := f)]
      symm
      apply sum_subset (singleton_subset_iff.mpr hm.1)
      intro g hg hgf
      have hng : ¬ (p g = U ∨ q g = U) := fun h =>
        hgf (hf ▸ mem_filter.mpr ⟨hg,h⟩)
      push Not at hng
      simp [term,hng.1,hng.2]
    have hterm := heq ▸ hfrac_balance U hfU
    have hn : p f ≠ q f := fun h => hloop ⟨f,hm.1,h⟩
    have hx_mem : x f ∈ M := by
      rcases hm.2 with h | h
      · have hq : q f ≠ U := fun heq => hn (h.trans heq.symm)
        simpa [term,h,hq] using hterm
      · have hp : p f ≠ U := fun heq => hn (heq.trans h.symm)
        simpa [term,h,hp] using M.neg_mem hterm
    obtain ⟨z,hz⟩ := hx_mem
    change (z : ℚ) = x f at hz
    have hff := (mem_filter.mp hm.1).2
    rw [← hz] at hff
    have h₀ : (0 : ℤ) < z := by exact_mod_cast hff.1
    have h₁ : z < (1 : ℤ) := by exact_mod_cast hff.2
    omega
  obtain ⟨d,hd,hdne,hb⟩ := arc_balances_have_kernel p q S hS hdeg
  have hbox (e : E) (he : x e = 0 ∨ x e = 1) : d e = 0 := by
    apply hd
    rcases he with h | h <;> simp [S,h]
  refine ⟨d,hbox,?_,hspan d (fun e he => hbox e (Or.inl he)) ?_⟩
  · obtain ⟨f,_,hf⟩ := hdne
    exact ⟨f,hf⟩
  · intro U hU
    rw [hrows d U (mem_insert_of_mem hU)]
    exact sum_eq_zero fun W _ => hb W

private theorem finite_slack_step {I : Type*} [Fintype I]
    (a b : I → ℚ) (ha : ∀ i, 0 ≤ a i) (hactive : ∀ i, a i = 0 → b i = 0)
    (hneg : ∃ i, b i < 0) :
    ∃ t : ℚ, 0 < t ∧ (∀ i, 0 ≤ a i + t * b i) ∧
      (∀ i, a i = 0 → a i + t * b i = 0) ∧ ∃ i, 0 < a i ∧ a i + t * b i = 0 := by
  classical
  let decreasing := univ.filter fun i => b i < 0
  obtain ⟨i,hi⟩ := hneg
  have hne : decreasing.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image decreasing (fun i => a i / (-b i)) hne
  have hb (i : I) (hi : b i < 0) : 0 < a i := by
    apply lt_of_le_of_ne (ha i)
    intro h
    exact hi.ne (hactive i h.symm)
  have hjneg := (mem_filter.mp hj).2
  let t := a j / (-b j)
  have ht : 0 < t := div_pos (hb j hjneg) (neg_pos.mpr hjneg)
  refine ⟨t,ht,?_,?_,j,hb j hjneg,?_⟩
  · intro i
    by_cases hi : b i < 0
    · have h := hmin i (mem_filter.mpr ⟨mem_univ _,hi⟩)
      have hi' := (le_div_iff₀ (neg_pos.mpr hi)).mp h
      change t * -b i ≤ a i at hi'
      linarith only [hi']
    · exact add_nonneg (ha i) (mul_nonneg ht.le (le_of_not_gt hi))
  · intro i hi
    rw [hi,hactive i hi,mul_zero,zero_add]
  · have h := (div_mul_cancel₀ (a j) (ne_of_gt (neg_pos.mpr hjneg)))
    change t * -b j = a j at h
    linarith

private theorem directedCutValue_add_scaled {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (x d : E → ℚ) (t : ℚ) (U : Finset V) :
    directedCutValue tail head (fun e => x e + t * d e) U =
      directedCutValue tail head x U + t * directedCutValue tail head d U := by
  simp only [directedCutValue, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  split <;> simp_all

private theorem integral_rooted_cut_point {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (tail head : E → V) (r : V) (k : ℤ) (x c : E → ℚ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hf : ∀ U : Finset V, U.Nonempty → r ∉ U → (k : ℚ) ≤ directedCutValue tail head x U) :
    ∃ y : E → ℚ, (∀ e, y e = 0 ∨ y e = 1) ∧ (∀ e, x e = 0 → y e = 0) ∧
      (∀ U : Finset V, U.Nonempty → r ∉ U → (k : ℚ) ≤ directedCutValue tail head y U) ∧
      (∑ e, c e * y e) ≤ ∑ e, c e * x e := by
  classical
  let I := (E ⊕ E) ⊕ {U : Finset V // U.Nonempty ∧ r ∉ U}
  let slack (y : E → ℚ) : I → ℚ
    | .inl (.inl e) => y e
    | .inl (.inr e) => 1 - y e
    | .inr U => directedCutValue tail head y U - k
  let change (d : E → ℚ) : I → ℚ
    | .inl (.inl e) => d e
    | .inl (.inr e) => -d e
    | .inr U => directedCutValue tail head d U
  let active (y : E → ℚ) : Finset I := univ.filter fun i => slack y i = 0
  let cost (y : E → ℚ) := ∑ e, c e * y e
  let admissible (y : E → ℚ) : Prop :=
    (∀ i, 0 ≤ slack y i) ∧ (∀ e, x e = 0 → y e = 0) ∧ cost y ≤ cost x
  have hA : admissible x := by
    refine ⟨?_,fun _ h => h,le_rfl⟩
    rintro ((e | e) | ⟨U,hu,hr⟩)
    · exact (hx e).1
    · exact sub_nonneg.mpr (hx e).2
    · exact sub_nonneg.mpr (hf U hu hr)
  let counts := (range (Fintype.card I + 1)).filter fun n =>
    ∃ y, admissible y ∧ (active y).card = n
  have hcount (y : E → ℚ) (hy : admissible y) : (active y).card ∈ counts := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,⟨y,hy,rfl⟩⟩
    exact Nat.lt_succ_of_le (card_le_univ _)
  let n := counts.max' ⟨_,hcount x hA⟩
  obtain ⟨y,hy,hn⟩ := (mem_filter.mp (max'_mem counts (H := ⟨_,hcount x hA⟩))).2
  have hb (e : E) : 0 ≤ y e ∧ y e ≤ 1 :=
    ⟨hy.1 (.inl (.inl e)),sub_nonneg.mp (hy.1 (.inl (.inr e)))⟩
  have hcut (U : Finset V) (hu : U.Nonempty) (hr : r ∉ U) :
      (k : ℚ) ≤ directedCutValue tail head y U :=
    sub_nonneg.mp (hy.1 (.inr ⟨U,hu,hr⟩))
  refine ⟨y,?_,hy.2.1,hcut,hy.2.2⟩
  by_contra! hnot
  obtain ⟨e,he₀,he₁⟩ := hnot
  have hfrac : ∃ e, 0 < y e ∧ y e < 1 :=
    ⟨e,lt_of_le_of_ne (hb e).1 he₀.symm,lt_of_le_of_ne (hb e).2 he₁⟩
  obtain ⟨d,hd₀,hd₁,hd₂⟩ := fractional_rooted_cut_direction tail head r k y hb hcut hfrac
  have hdir (i : I) : slack y i = 0 → change d i = 0 := by
    rcases i with (e | e) | ⟨U,hu,hr⟩
    · exact fun h => hd₀ e (Or.inl h)
    · intro h
      have h' : 1 - y e = 0 := h
      change -d e = 0
      rw [hd₀ e (Or.inr (sub_eq_zero.mp h').symm),neg_zero]
    · exact fun h => hd₂ U hu hr (sub_eq_zero.mp h)
  let s : ℚ := if cost d ≤ 0 then 1 else -1
  have hs : s ≠ 0 := by unfold s; split <;> norm_num
  have hcost : s * cost d ≤ 0 := by
    unfold s
    split
    · simpa
    · rename_i h
      simp [le_of_lt (lt_of_not_ge h)]
  obtain ⟨e',he'⟩ := hd₁
  have hdne : s * d e' ≠ 0 := mul_ne_zero hs he'
  have hneg : ∃ i : I, s * change d i < 0 := by
    rcases lt_or_gt_of_ne hdne with hl | hl
    · exact ⟨.inl (.inl e'),hl⟩
    · exact ⟨.inl (.inr e'),by change s * (-d e') < 0; rw [mul_neg]; exact neg_neg_of_pos hl⟩
  obtain ⟨t,ht,hstep,hkeep,j,hj,hnew⟩ :=
    finite_slack_step (slack y) (fun i => s * change d i) hy.1
      (fun i hi => by rw [hdir i hi,mul_zero]) hneg
  let z (e : E) := y e + (t * s) * d e
  have hz (i : I) : slack z i = slack y i + t * (s * change d i) := by
    rcases i with (e | e) | ⟨U,hu,hr⟩
    · change y e + (t * s) * d e = y e + t * (s * d e)
      rw [mul_assoc]
    · change 1 - (y e + (t * s) * d e) = 1 - y e + t * (s * (-d e))
      ring
    · change directedCutValue tail head z U - k =
        directedCutValue tail head y U - k + t * (s * directedCutValue tail head d U)
      dsimp only [z]
      rw [directedCutValue_add_scaled]
      ring
  have hzc : admissible z := by
    refine ⟨fun i => by rw [hz]; exact hstep i,?_,?_⟩
    · intro f hf
      exact (hz (.inl (.inl f))).trans (hkeep (.inl (.inl f)) (hy.2.1 f hf))
    · have hle : cost z ≤ cost y := by
        have heq : cost z = cost y + t * (s * cost d) := by
          simp only [cost,z,mul_add,sum_add_distrib,mul_sum]
          congr 1
          apply sum_congr rfl
          intro f _
          ring
        rw [heq]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hcost)
      exact hle.trans hy.2.2
  have hsub : active y ⊆ active z := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(hz i).trans (hkeep i (mem_filter.mp hi).2)⟩
  have hss : active y ⊂ active z := (ssubset_iff_of_subset hsub).mpr
    ⟨j,mem_filter.mpr ⟨mem_univ _,(hz j).trans hnew⟩,
      fun h => hj.ne' (mem_filter.mp h).2⟩
  have hmax := le_max' counts (active z).card (hcount z hzc)
  rw [← hn] at hmax
  exact (not_lt_of_ge hmax) (card_lt_card hss)

private theorem directedCutValue_arcEnds (G : Instance) (x : Arc G → ℚ) (U : Shore G) :
    directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) x U =
      ∑ a ∈ enteringArcs G univ U, x a := by
  classical
  rw [matching_sum_univ_indicator]
  simp only [directedCutValue,mem_enteringArcs,mem_univ,true_and]

end BoundedWeights.ExactLP
