module

public import Solution.Ascending.BandTables
import Solution.Terminal.ReplayResets
import Mathlib.Tactic

/-! Color each merger by the parity of the eligible large ancestors along
its branch. A first receiver removes exactly one such ancestor. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

@[expose] def receiverAlong (k : ℕ) (u : V G) : Prop :=
  a.large k (a.partAt (k+1) u) ∧ a.eligibleChild k (a.partAt k u)

@[expose] def receiverTail (j : ℕ) (u : V G) : Finset (Fin a.p.count) :=
  univ.filter fun k => j < k.val ∧ a.receiverAlong k.val u

@[expose] def receiverColor (j : ℕ) (u : V G) : Bool :=
  decide ((a.receiverTail j u).card % 2 = 1)

@[expose] def savingColor (b : Bool) (j : ℕ) : Finset (Shore G) :=
  (a.parts (j+1)).filter fun C => a.large j C ∧ ∃ u ∈ C, a.receiverColor j u = b

@[expose] def savingWeight (b : Bool) : ℚ :=
  ∑ j ∈ range a.p.count, ∑ C ∈ a.savingColor b j, a.p.top j * ((a.kids j C).card - 1 : ℕ)

@[expose] def savingSide : Bool := decide (a.savingWeight false < a.savingWeight true)

theorem partAt_self_mem (i : ℕ) (u : V G) : u ∈ a.partAt i u :=
  (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)

private theorem parts_agree_later (ha : a.valid) {i j : ℕ} (h : i ≤ j) {C : Shore G}
    (hC : C ∈ a.parts i) {u v : V G} (hu : u ∈ C) (hv : v ∈ C) :
    a.partAt j u = a.partAt j v := by
  have he := a.partAt_eq hC hv
  have hmem : u ∈ a.partAt j v := a.partAt_mono ha h v (he.symm ▸ hu)
  exact a.partAt_eq (a.partAt_mem _ _) hmem

private theorem receiverColor_agrees (ha : a.valid) {i : ℕ} {C : Shore G} (hC : C ∈ a.parts (i+1))
    {u v : V G} (hu : u ∈ C) (hv : v ∈ C) : a.receiverColor i u = a.receiverColor i v := by
  have he : a.receiverTail i u = a.receiverTail i v := by
    ext k
    simp only [receiverTail,mem_filter,mem_univ,true_and]
    apply and_congr_right
    intro hk
    rw [receiverAlong,receiverAlong,a.parts_agree_later ha (by omega : i+1 ≤ k.val) hC hu hv,
      a.parts_agree_later ha (by omega : i+1 ≤ k.val+1) hC hu hv]
  simp only [receiverColor,he]

theorem mem_savingColor_iff (ha : a.valid) {b : Bool} {i : ℕ} {C : Shore G} {u : V G} (hu : u ∈ C) :
    C ∈ a.savingColor b i ↔ a.large i C ∧ a.receiverColor i u = b := by
  simp only [savingColor,mem_filter]
  constructor
  · rintro ⟨_,hL,v,hv,hColor⟩
    exact ⟨hL,(a.receiverColor_agrees ha hL.1 hu hv).trans hColor⟩
  · exact fun ⟨hL,hColor⟩ => ⟨hL.1,hL,u,hu,hColor⟩

private theorem receives_iff_along (ha : a.valid) {i k : ℕ} {C : Shore G} {u : V G}
    (hC : C ∈ a.parts (i+1)) (hu : u ∈ C) (hk : i < k) :
    (∃ D, a.receives C k D) ↔ a.receiverAlong k u := by
  constructor
  · rintro ⟨D,hL,v,hv,hsub,he⟩
    have hvMem := hsub hu
    rw [receiverAlong,a.partAt_eq (mem_filter.mp hv).1 hvMem,
      a.partAt_eq hL.1 ((mem_filter.mp hv).2 hvMem)]
    exact ⟨hL,he⟩
  · intro h
    have hsub := a.partAt_mono ha (Nat.succ_le_of_lt hk) u
    rw [a.partAt_eq hC hu] at hsub
    exact ⟨_,h.1,_,mem_filter.mpr ⟨a.partAt_mem _ _,a.partAt_mono ha (Nat.le_succ _) u⟩,hsub,h.2⟩

private theorem opposite_colors (ha : a.valid) {i j : ℕ} {C D : Shore G}
    (hC : a.large i C) (hj : j < a.p.count) (hRec : a.firstReceiver i C j D) {u : V G} (hu : u ∈ C) :
    a.receiverColor i u = ! a.receiverColor j u := by
  let k₀ : Fin a.p.count := ⟨j,hj⟩
  have hJ : a.receiverAlong j u := (a.receives_iff_along ha hC.1 hu hRec.1).mp ⟨D,hRec.2.1⟩
  have he : a.receiverTail i u = insert k₀ (a.receiverTail j u) := by
    ext k
    simp only [receiverTail,mem_filter,mem_univ,true_and,mem_insert]
    constructor
    · rintro ⟨hik,hk⟩
      by_cases hjk : j < k.val
      · exact Or.inr ⟨hjk,hk⟩
      · left
        apply Fin.ext
        change k.val = j
        by_contra hn
        have hkj : k.val < j := by omega
        obtain ⟨E,hE⟩ := (a.receives_iff_along ha hC.1 hu hik).mpr hk
        exact hRec.2.2 k.val hik hkj E hE
    · rintro (rfl | ⟨hjk,hk⟩)
      · exact ⟨hRec.1,hJ⟩
      · exact ⟨hRec.1.trans hjk,hk⟩
  have hn : k₀ ∉ a.receiverTail j u := by simp [k₀,receiverTail]
  simp only [receiverColor,he,card_insert_of_notMem hn,← decide_not]
  exact decide_eq_decide.mpr (by omega)

theorem savingColor_alternates (ha : a.valid) (b : Bool) {i j : ℕ} {C D : Shore G}
    (hC : a.large i C) (hj : j < a.p.count) (hRec : a.firstReceiver i C j D) :
    C ∈ a.savingColor b i ↔ D ∉ a.savingColor b j := by
  obtain ⟨u,hu⟩ := G.components_nonempty _ hC.1
  obtain ⟨hD,v,hv,hSub,_⟩ := hRec.2.1
  have huD := (mem_filter.mp hv).2 (hSub hu)
  rw [a.mem_savingColor_iff ha hu,a.mem_savingColor_iff ha huD,and_iff_right hC,and_iff_right hD,
    a.opposite_colors ha hC hj hRec hu]
  cases a.receiverColor j u <;> cases b <;> simp

private theorem saving_weight_partition (ha : a.valid) :
    ((a.savingWeight false : ℚ) : ℝ) + ((a.savingWeight true : ℚ) : ℝ) = G.largeWeight a.d a.p := by
  simp only [savingWeight,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,largeWeight,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [savingColor,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro C hC
  obtain ⟨u,hu⟩ := G.components_nonempty _ hC
  have hColor (b : Bool) : (a.large i C ∧ ∃ u ∈ C,a.receiverColor i u = b) ↔
      a.large i C ∧ a.receiverColor i u = b := by
    constructor
    · rintro ⟨hL,v,hv,hb⟩
      exact ⟨hL,(a.receiverColor_agrees ha hC hu hv).trans hb⟩
    · exact fun ⟨hL,hb⟩ => ⟨hL,u,hu,hb⟩
  by_cases hL : largeL < (a.kids i C).card
  · have hl : a.large i C := ⟨hC,hL⟩
    rw [ite_eq_left (show largeL < (G.childrenAt a.d a.p i C).card from hL)]
    cases h : a.receiverColor i u
    · rw [ite_eq_left ((hColor false).mpr ⟨hl,h⟩),
        ite_eq_right (fun hn => Bool.false_ne_true (h.symm.trans ((hColor true).mp hn).2)),add_zero]
      rfl
    · rw [ite_eq_right (fun hn => Bool.false_ne_true (((hColor false).mp hn).2.symm.trans h)),
        ite_eq_left ((hColor true).mpr ⟨hl,h⟩),zero_add]
      rfl
  · have hn (b : Bool) : ¬ (a.large i C ∧ ∃ u ∈ C,a.receiverColor i u = b) := fun h => hL h.1.2
    rw [ite_eq_right (hn false),ite_eq_right (hn true),
      ite_eq_right (show ¬ largeL < (G.childrenAt a.d a.p i C).card from hL),add_zero]

theorem saving_plan_valid (ha : a.valid) {t : Trace G}
    (hr : ∀ s < periodB, a.resetBound t.residue ≤ a.resetBound s)
    (hS : t.saving = a.savingColor a.savingSide) : a.plan t := by
  refine ⟨hr,?_,?_,?_⟩
  · intro i _ C hC
    rw [hS] at hC
    exact (mem_filter.mp hC).2.1
  · intro i _ C hC j hj D hRec
    rw [hS]
    exact a.savingColor_alternates ha a.savingSide hC hj hRec
  · rw [hS]
    have hSum := a.saving_weight_partition ha
    have he (c : Bool) : ((a.savingWeight c : ℚ) : ℝ) =
        ∑ i ∈ range a.p.count, ∑ C ∈ a.savingColor c i, (a.p.top i : ℝ) * ((a.kids i C).card - 1 : ℕ) := by
      simp [savingWeight,Rat.cast_sum,Rat.cast_mul]
    rw [← he]
    unfold savingSide
    by_cases h : a.savingWeight false < a.savingWeight true
    · rw [decide_eq_true h]
      have h' := Rat.cast_lt (K := ℝ).mpr h
      linarith only [h',hSum]
    · rw [decide_eq_false h]
      have h' := Rat.cast_le (K := ℝ).mpr (le_of_not_gt h)
      linarith only [h',hSum]

end WeightedECSS.Graph.Climb
