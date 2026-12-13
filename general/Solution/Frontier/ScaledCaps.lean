module

public import Solution.Frontier.SelectivePurchase
import Mathlib.Tactic

/-! Small surviving raw cut mass suffices after scaling. A heavy crossing
with too little remaining mass is supplied with an installed bypass. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

variable {G : Graph}

@[expose] def scaledCaps (g : Guide G) (I : Edges G) : Guide G := fun e =>
  if e ∈ I then 1 else min 1 (100 * g e)

lemma scaledCaps_box {g : Guide G} (hg : ∀ e, 0 ≤ g e) (I : Edges G) (e : E G) :
    0 ≤ scaledCaps g I e ∧ scaledCaps g I e ≤ 1 := by
  by_cases he : e ∈ I
  · simp [scaledCaps,he]
  · simp only [scaledCaps,ite_eq_right he,min_le_left,and_true,le_min_iff]
    exact ⟨by norm_num,mul_nonneg (by norm_num) (hg e)⟩

lemma unit_of_installed (g : Guide G) {I : Edges G} {e : E G} (he : e ∈ I) : scaledCaps g I e = 1 :=
  ite_eq_left he

lemma scaled_mass_one {g : Guide G} (hg : ∀ e, 0 ≤ g e) (I U : Edges G)
    (h : (U ∩ I).Nonempty ∨ (1 : ℚ)/100 ≤ ∑ e ∈ U, g e) :
    (1 : ℚ) ≤ ∑ e ∈ U, scaledCaps g I e := by
  by_cases hBig : ∃ e ∈ U, scaledCaps g I e = 1
  · obtain ⟨e,he,hUnit⟩ := hBig
    rw [← hUnit]
    exact single_le_sum (fun i _ => (scaledCaps_box hg I i).1) he
  · have hEq : ∀ e ∈ U, scaledCaps g I e = 100*g e := by
      intro e he
      have hn : e ∉ I := fun hm => hBig ⟨e,he,unit_of_installed g hm⟩
      have hn' : 100*g e < 1 := by
        by_contra! hle
        exact hBig ⟨e,he,by simp [scaledCaps,hn,min_eq_left hle]⟩
      simp [scaledCaps,hn,min_eq_right hn'.le]
    rcases h with ⟨e,he⟩ | he
    · exact (hBig ⟨e,(mem_inter.mp he).1,unit_of_installed g (mem_inter.mp he).2⟩).elim
    · rw [sum_congr rfl hEq,← mul_sum]
      linarith only [he]

lemma scaled_mass_two {g : Guide G} (hg : ∀ e, 0 ≤ g e) (I U : Edges G)
    (hU : (995 : ℚ)/1000 ≤ ∑ e ∈ U, g e)
    (hHeavy : ∀ f ∈ U, (98 : ℚ)/100 ≤ g f → ((U.erase f) ∩ I).Nonempty ∨
      (1 : ℚ)/100 ≤ ∑ e ∈ U.erase f, g e) :
    (2 : ℚ) ≤ ∑ e ∈ U, scaledCaps g I e := by
  by_cases h : ∃ f ∈ U, scaledCaps g I f = 1
  · obtain ⟨f,hf,hUnit⟩ := h
    have hRem : ((U.erase f) ∩ I).Nonempty ∨ (1 : ℚ)/100 ≤ ∑ e ∈ U.erase f, g e := by
      by_cases hh : (98 : ℚ)/100 ≤ g f
      · exact hHeavy f hf hh
      · apply Or.inr
        have he := sum_erase_add (f := g) U hf
        linarith only [he,hU,lt_of_not_ge hh]
    have he := sum_erase_add (f := scaledCaps g I) U hf
    linarith only [he,hUnit,scaled_mass_one hg I (U.erase f) hRem]
  · have hEq : ∀ e ∈ U, scaledCaps g I e = 100*g e := by
      intro e he
      have hn : e ∉ I := fun hm => h ⟨e,he,unit_of_installed g hm⟩
      have hn' : 100*g e < 1 := by
        by_contra! hle
        exact h ⟨e,he,by simp [scaledCaps,hn,min_eq_left hle]⟩
      simp [scaledCaps,hn,min_eq_right hn'.le]
    rw [sum_congr rfl hEq,← mul_sum]
    linarith only [hU]

lemma scaled_spend {g : Guide G} (hg : ∀ e, 0 ≤ g e) {I : Edges G} (hI : I ⊆ G.free) :
    G.z (realPoint (scaledCaps g I)) ≤ 100 * G.z (realPoint g) := by
  unfold z spend
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  by_cases he : e ∈ I
  · have hz := (G.mem_free_iff e).mp (hI he)
    simp [hz]
  · rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Rat.cast_nonneg.mpr (G.nonneg e))
    change ((scaledCaps g I e : ℚ) : ℝ) ≤ 100*((g e : ℚ) : ℝ)
    rw [← Rat.cast_ofNat (n := 100),← Rat.cast_mul,Rat.cast_le]
    rw [scaledCaps,ite_eq_right he]
    exact min_le_right _ _

/-- The guides are proof inputs. The priced graph and the protected-vertex
mask suffice to run the two purchase algorithms. -/
theorem scaled_purchase (G : Graph) (P : Shore G) (g : Guide G) (I : Edges G) (hn : 2 ≤ G.n)
    (hg : ∀ e, 0 ≤ g e) (hI : I ⊆ G.free)
    (hMass : ∀ S, G.proper S → (995 : ℚ)/1000 ≤ ∑ e ∈ G.cut univ S, g e)
    (hHeavy : ∀ S, G.proper S → ∀ f ∈ G.cut univ S, (98 : ℚ)/100 ≤ g f →
      (((G.cut univ S).erase f) ∩ I).Nonempty ∨ (1 : ℚ)/100 ≤ ∑ e ∈ (G.cut univ S).erase f, g e)
    (hDelete : ∀ v ∈ P, ∀ S : Shore G, S.Nonempty → v ∉ S → (∃ w, w ≠ v ∧ w ∉ S) →
      (deleteCut G univ v S ∩ I).Nonempty ∨ (1 : ℚ)/100 ≤ ∑ e ∈ deleteCut G univ v S, g e) :
    ∃ B, MachineSelective.runs (frameWord (graphWord G) (setWord P)) (setWord B) ∧ G.integral B ∧
      (G.price B : ℝ) ≤ 400*G.z (realPoint g) ∧
      ∀ v ∈ P, ∀ S : Shore G, S.Nonempty → v ∉ S → (∃ w, w ≠ v ∧ w ∉ S) → (deleteCut G B v S).Nonempty := by
  let x := scaledCaps g I
  have hBox : G.boxed (realPoint x) := by
    refine ⟨fun e => ⟨Rat.cast_nonneg.mpr (scaledCaps_box hg I e).1,?_⟩,fun S hS => ?_⟩
    · change (x e : ℝ) ≤ 1
      exact_mod_cast (scaledCaps_box hg I e).2
    · unfold mass realPoint
      exact_mod_cast scaled_mass_two hg I (G.cut univ S) (hMass S hS) (hHeavy S hS)
  obtain ⟨B,hRun,hB,hPrice,hCuts⟩ := selective_purchase G P x x hn hBox (scaledCaps_box hg I)
    (fun v hv S hS hV hO => scaled_mass_one hg I _ (hDelete v hv S hS hV hO))
  refine ⟨B,hRun,hB,?_,hCuts⟩
  linarith only [hPrice,scaled_spend hg hI]

end WeightedECSS.Frontier
