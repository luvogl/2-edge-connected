module

public import Solution.Ascending.LargeFresh
public import Solution.Ascending.EligibleShift
import Solution.Terminal.EntryRows
import Solution.Ascending.SmallCertificates
import Solution.Parameters
import Mathlib.Tactic

/-! At a large merger, a fresh crossing starts a new certificate. In the
absence of fresh deferrals, an eligible split erases the carried error. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

/-- The recorded large-merger purchases preserve the cut invariant and
certify every fresh crossing with its own local penalty. -/
theorem Graph.Climb.large_step_certificates (G : Graph) (a : Climb G) (t : Trace G) (i : ℕ)
    (ha : a.valid) (hi : i < a.p.count) (h : a.history t i) (hr : a.resetRule t i)
    (hp : a.prefixOK i (t.entry i))
    (hinv : a.invariant i (t.entry i) (Climb.age t i) (t.flags i) (a.entryPenalty t i))
    (hs : a.bandStep t i) (C : Shore G) (hc : a.large i C) :
    let B := t.bought (i+1)
    let R := a.reserve (i+1) B
    a.invariantAt (i+1) B C (Climb.age t i + 1) (C ∈ t.flags (i+1)) (a.postPenalty t i) ∧
    ∀ S, G.exposed a.x B R S → (a.fresh t i C S).Nonempty →
      ∃ P, a.freshPenalty t i C S P ∧
        a.cert (i+1) B S (4*(rho : ℝ) + if C ∈ t.saving i then (tinyT : ℝ) else 0) P := by
  let A := t.entry i
  let B := t.bought (i+1)
  let j := Climb.age t i
  let p := penaltyBound (j+1) (C ∈ t.flags (i+1)) - (rho : ℝ)
  have hn : (0 : ℝ) ≤ rho := by exact_mod_cast rho_pos.le
  have ht : (0 : ℝ) ≤ tinyT := by exact_mod_cast tinyT_pos.le
  have hb : (1 : ℝ) ≤ 1 + 4*(largeL : ℝ) := le_add_of_nonneg_right (by positivity)
  have hcount : 2 ≤ (a.kids i C).card := (by decide : 2 ≤ 3).trans (a.large_kids_card hc)
  have hsave (hflag : C ∈ t.saving i) : C ∈ t.flags (i+1) := by
    rw [hs.2.2.2.1]
    exact mem_filter.mpr ⟨hc.1,Or.inl hflag⟩
  have hp0 : 4*(rho : ℝ) ≤ p := by
    have hb' := penalty_mono_flag (j+1) (f := False) (g := C ∈ t.flags (i+1)) (fun h => h.elim)
    have hp' : 5*(rho : ℝ) ≤ penaltyBound (j+1) False := by
      simp only [penaltyBound,ite_false,add_zero]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb)
    change 4*(rho : ℝ) ≤ penaltyBound (j+1) (C ∈ t.flags (i+1)) - (rho : ℝ)
    linarith only [hb',hp']
  have hfreshb : 4*(rho : ℝ) + (if C ∈ t.saving i then (tinyT : ℝ) else 0) ≤ p := by
    by_cases hsave' : C ∈ t.saving i
    · rw [ite_eq_left hsave']
      have hp' : 5*(rho : ℝ) + (tinyT : ℝ) ≤ penaltyBound (j+1) (C ∈ t.flags (i+1)) := by
        simp only [penaltyBound,ite_eq_left (hsave hsave')]
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb)
      change _ ≤ penaltyBound (j+1) (C ∈ t.flags (i+1)) - (rho : ℝ)
      linarith only [hp']
    · simpa only [ite_eq_right hsave',add_zero] using hp0
  refine ⟨?_,fun S hExp hF => a.large_fresh ha hp hs hc hExp hF⟩
  intro S hExp hCross
  obtain ⟨f,hfe,hcut⟩ := hExp
  have hf : f ∈ G.internal B C := by
    obtain ⟨e,he⟩ := hCross
    have he' := G.cut_mono (filter_subset _ _) S he
    exact (mem_singleton.mp (hcut ▸ he')) ▸ ((G.mem_cut_iff _ _ _).mp he).1
  have hdone {P : Penalty G} (hP : a.postPenalty t i S P)
      (hc : ∀ v ∈ P.cuts, G.proper v) (hle : G.evalPenalty P a.x ≤ p) :
      ∃ Q, a.postPenalty t i S Q ∧ a.cert (i+1) B S p Q := by
    refine ⟨P,hP,Climb.cert_of_generated G ha hc hle ?_⟩
    apply a.step_generated ha hp hs hcut _ hP
    intro hold Q hQ
    exact a.entry_generated ha h hr hp hold hQ
  let F := a.fresh t i C S
  by_cases hF : F.Nonempty
  · obtain ⟨P,hP,hcert⟩ := a.large_fresh ha hp hs hc ⟨f,hfe,hcut⟩ hF
    refine ⟨P,⟨C,hc.1,hCross,?_⟩,hcert.1,hcert.2.1.trans hfreshb,hcert.2.2⟩
    rw [ite_eq_left (show a.large i C ∧ (a.fresh t i C S).Nonempty from ⟨hc,hF⟩)]
    exact hP
  · have hF0 : a.fresh t i C S = ∅ := not_nonempty_iff_eq_empty.mp hF
    have hnF : ¬ (a.large i C ∧ (a.fresh t i C S).Nonempty) := fun h => hF h.2
    by_cases hold : G.cut A S = ∅
    · have hP : a.postPenalty t i S ⟨[],[]⟩ := by
        refine ⟨C,hc.1,hCross,?_⟩
        rw [ite_eq_right hnF,ite_eq_left (show G.cut (t.entry i) S = ∅ from hold)]
        exact ⟨hF0,rfl⟩
      apply hdone hP (by simp)
      simp only [evalPenalty,List.map_nil,List.sum_nil,add_zero]
      linarith only [hp0,hn]
    · have hcutA : G.cut A S = {f} := by
        obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hold
        have he' := G.cut_mono hs.1 S he
        have hef := mem_singleton.mp (hcut ▸ he')
        exact G.cut_of_subset_of_singleton hs.1 hcut (hef ▸ ((G.mem_cut_iff _ _ _).mp he).1)
      have he := (G.mem_cut_iff _ _ _).mp (hcutA ▸ mem_singleton_self f)
      let v := G.component A (G.ends f).1
      have hvA : v ∈ G.components A := (G.mem_components_iff _ _).mpr ⟨_,rfl⟩
      have hv' : v ∈ a.parts i := hp.2.2 ▸ hvA
      have hvC : v ⊆ C := G.component_subset_of_mem hs.1 (hs.2.2.1.2.2.symm ▸ hc.1) (mem_filter.mp hf).2.1
      have hv : v ∈ a.kids i C := mem_filter.mpr ⟨hv',hvC⟩
      have hfA : f ∈ G.internal A v := mem_filter.mpr ⟨he.1,
        (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _),
        (G.mem_component_iff _ _ _).mpr (G.joined_of_mem he.1)⟩
      have hvc : (G.cut (G.internal A v) S).Nonempty := ⟨f,(G.mem_cut_iff _ _ _).mpr ⟨hfA,he.2⟩⟩
      have hold' : G.cut (t.entry i) S ≠ ∅ := hold
      by_cases hg : a.eligibleChild i v
      · obtain ⟨h₁,h₂⟩ := a.eligible_shift_shores ha hi h.1 hp hinv hs hc hv hg hcut hfe hfA hF0
        have hproper := a.kid_proper i C hcount v hv
        let P : Penalty G := ⟨[],[v]⟩
        have hP : a.postPenalty t i S P := by
          refine ⟨C,hc.1,hCross,?_⟩
          rw [ite_eq_right hnF,ite_eq_right hold']
          refine ⟨v,hv,hvc,?_⟩
          rw [ite_eq_left (show a.large i C ∧ a.eligibleChild i v from ⟨hc,hg⟩)]
          exact ⟨hproper,h₁,h₂,by simp [P,away]⟩
        apply hdone hP
        · intro w hw
          have he : w = v := List.mem_singleton.mp hw
          exact he.symm ▸ hproper
        · simp only [P,evalPenalty,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,zero_add,add_zero]
          rw [G.mass_cut_eq_halfSlack a.x hproper.2]
          have hslack : G.halfSlack a.x v ≤ (rho : ℝ) := hg.1
          linarith only [hslack,hp0,hn]
      · have hex := a.bandStep_old_exposed ha hp hs ⟨f,hfe,hcut⟩ (nonempty_iff_ne_empty.mpr hold)
        obtain ⟨P,hP,hcert⟩ := hinv v hv' S hex hvc
        have hQ : a.postPenalty t i S P := by
          refine ⟨C,hc.1,hCross,?_⟩
          rw [ite_eq_right hnF,ite_eq_right hold']
          refine ⟨v,hv,hvc,?_⟩
          rw [ite_eq_right (show ¬ (a.large i C ∧ a.eligibleChild i v) from fun h => hg h.2)]
          exact ⟨P,hP,by rw [hF0]; simp⟩
        apply hdone hQ hcert.1
        have ht (hflag : v ∈ t.flags i) : C ∈ t.flags (i+1) := by
          rw [hs.2.2.2.1]
          exact mem_filter.mpr ⟨hc.1,Or.inr ⟨v,hv,hflag,Or.inr hg⟩⟩
        have hmon := penalty_mono_flag j ht
        have hpow : penaltyBound j (C ∈ t.flags (i+1)) ≤ penaltyBound (j+1) (C ∈ t.flags (i+1)) := by
          unfold penaltyBound
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (Nat.le_succ _)) (by split <;> positivity)
        exact hcert.2.1.trans (sub_le_sub_right (hmon.trans hpow) _)

/-- The recorded large-merger purchases preserve the cut invariant and
certify every fresh crossing with its own local penalty. -/
theorem large_certificates (G : Graph) (a : Climb G) (t : Trace G) (i : ℕ)
    (h : a.ready t i) (hs : a.bandStep t i) (C : Shore G) (hc : a.large i C) :
    let B := t.bought (i+1)
    let R := a.reserve (i+1) B
    a.invariantAt (i+1) B C (Climb.age t i + 1) (C ∈ t.flags (i+1)) (a.postPenalty t i) ∧
    ∀ S, G.exposed a.x B R S → (a.fresh t i C S).Nonempty →
      ∃ P, a.freshPenalty t i C S P ∧
        a.cert (i+1) B S (4*(rho : ℝ) + if C ∈ t.saving i then (tinyT : ℝ) else 0) P :=
  Climb.large_step_certificates G a t i h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 hs C hc

end WeightedECSS
