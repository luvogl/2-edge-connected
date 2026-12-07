module

public import Model
import Solution.Probability.FiniteMean

/-! The price potential used in the relative greedy analysis. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

private theorem phi_zero (v : ℝ) (hv : 0 ≤ v) : phi 0 v = 0 := by
  unfold phi
  split_ifs with h
  · linarith
  · simp

/-- Each slope in `(0, 1]` gives an affine upper bound for the price potential. -/
private theorem phi_le_affine (a v t : ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (ht : 0 < t) (ht₁ : t ≤ 1) : phi a v ≤ t * v - a * Real.log t := by
  rcases ha.eq_or_lt with h | ha
  · subst a
    rw [phi_zero v hv]
    simpa using mul_nonneg ht.le hv
  · by_cases h : v ≤ a
    · rw [phi, ite_eq_left h]
      have hlog := Real.log_le_sub_one_of_pos ht
      have hh := mul_le_mul_of_nonneg_left hlog ha.le
      have hprod := mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr h)
      nlinarith only [hh, hprod]
    · have hv' : 0 < v := ha.trans (lt_of_not_ge h)
      have hu : 0 < t * (v / a) := mul_pos ht (div_pos hv' ha)
      have hlog := Real.log_le_sub_one_of_pos hu
      rw [Real.log_mul ht.ne' (div_pos hv' ha).ne'] at hlog
      have hh := mul_le_mul_of_nonneg_left hlog ha.le
      have hprod : a * (t * (v / a)) = t * v := by field_simp
      rw [mul_add, mul_sub, hprod, mul_one] at hh
      rw [phi, ite_eq_right h]
      linarith

private theorem phi_eq_affine_div (a v : ℝ) (ha : 0 < a) (hav : a < v) :
    phi a v = (a / v) * v - a * Real.log (a / v) := by
  have hv : 0 < v := ha.trans hav
  rw [phi, ite_eq_right (not_le.mpr hav), Real.log_div hv.ne' ha.ne',
    Real.log_div ha.ne' hv.ne', div_mul_cancel₀ _ hv.ne']
  ring

private theorem phi_support (a v : ℝ) (ha : 0 < a) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ phi a v = t * v - a * Real.log t := by
  by_cases h : v ≤ a
  · exact ⟨1, zero_lt_one, le_rfl, by simp [phi, h]⟩
  · have hav := lt_of_not_ge h
    have hv : 0 < v := ha.trans hav
    exact ⟨a / v, div_pos ha hv, (div_le_one hv).mpr hav.le, phi_eq_affine_div a v ha hav⟩

/-- The price of a greedy step is bounded by the decrease in the potential. -/
theorem phi_step (a v v' h : ℝ) (ha : 0 ≤ a) (hv' : 0 ≤ v') (hvv' : v' ≤ v)
    (h₁ : h ≤ 1) (h₂ : h * v ≤ a) : h * (v - v') ≤ phi a v - phi a v' := by
  have hv := hv'.trans hvv'
  have hd := sub_nonneg.mpr hvv'
  by_cases hva : v ≤ a
  · rw [show phi a v = v by simp [phi, hva], show phi a v' = v' by simp [phi, hvv'.trans hva]]
    simpa using mul_le_mul_of_nonneg_right h₁ hd
  · have hav := lt_of_not_ge hva
    have hv₀ := ha.trans_lt hav
    have hr := (le_div_iff₀ hv₀).mpr h₂
    rcases ha.eq_or_lt with hzero | hap
    · subst a
      simp only [zero_div] at hr
      rw [phi_zero v hv, phi_zero v' hv', sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hr hd
    · have ht := div_pos hap hv₀
      have hupper := phi_le_affine a v' (a/v) ha hv' ht ((div_le_one hv₀).mpr hav.le)
      have hstep := mul_le_mul_of_nonneg_right hr hd
      rw [phi_eq_affine_div a v hap hav]
      linarith only [hupper, hstep]

private theorem phi_concave (a b v w t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t * phi a v + (1-t) * phi b w ≤ phi (t*a+(1-t)*b) (t*v+(1-t)*w) := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hab := add_nonneg (mul_nonneg ht₀ ha) (mul_nonneg hs hb)
  have hvw := add_nonneg (mul_nonneg ht₀ hv) (mul_nonneg hs hw)
  rcases hab.eq_or_lt with h | h
  · have haz : t * a = 0 := by
      have := mul_nonneg ht₀ ha
      have := mul_nonneg hs hb
      linarith
    have hbz : (1-t) * b = 0 := by linarith
    have hav : t * phi a v = 0 := by
      rcases mul_eq_zero.mp haz with h | h
      · simp [h]
      · simp [h, phi_zero v hv]
    have hbw : (1-t) * phi b w = 0 := by
      rcases mul_eq_zero.mp hbz with h | h
      · simp [h]
      · simp [h, phi_zero w hw]
    rw [← h, phi_zero _ hvw, hav, hbw, zero_add]
  · obtain ⟨s, hs₀, hs₁, he⟩ := phi_support _ _ h
    rw [he]
    calc
      t * phi a v + (1-t) * phi b w ≤
          t * (s * v - a * Real.log s) + (1-t) * (s * w - b * Real.log s) :=
        add_le_add (mul_le_mul_of_nonneg_left (phi_le_affine _ _ _ ha hv hs₀ hs₁) ht₀)
          (mul_le_mul_of_nonneg_left (phi_le_affine _ _ _ hb hw hs₀ hs₁) hs)
      _ = _ := by ring

private theorem phi_mono (a b v w : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hv : 0 ≤ v) (hvw : v ≤ w) : phi a v ≤ phi b w := by
  have hw := hv.trans hvw
  rcases (ha.trans hab).eq_or_lt with h | hb
  · have ha₀ : a = 0 := by linarith
    rw [ha₀, ← h, phi_zero v hv, phi_zero w hw]
  · obtain ⟨t, ht₀, ht₁, h⟩ := phi_support b w hb
    have hlog := Real.log_le_sub_one_of_pos ht₀
    have hcost := mul_le_mul_of_nonneg_right hab (show 0 ≤ -Real.log t by linarith)
    have hvalue := mul_le_mul_of_nonneg_left hvw ht₀.le
    rw [h]
    apply (phi_le_affine _ _ _ ha hv ht₀ ht₁).trans
    linarith

/-- Jensen's inequality for the finite law used in the packing branch. -/
theorem mean_phi_le {α : Type} (w : Mix α) (hw : distribution w) (f g : α → ℝ)
    (hf : ∀ p ∈ w, 0 ≤ f p.1) (hg : ∀ p ∈ w, 0 ≤ g p.1) :
    mean w (fun p => phi (f p) (g p)) ≤ phi (mean w f) (mean w g) := by
  have hf' : 0 ≤ mean w f := by
    rw [← mean_const w hw 0]
    exact mean_mono w hw.1 hf
  have hg' : 0 ≤ mean w g := by
    rw [← mean_const w hw 0]
    exact mean_mono w hw.1 hg
  have haff (t : ℝ) (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
      mean w (fun p => phi (f p) (g p)) ≤ t * mean w g - mean w f * Real.log t := by
    calc
      _ ≤ mean w (fun p => t * g p - Real.log t * f p) := by
        apply mean_mono w hw.1
        intro p hp
        simpa only [mul_comm (Real.log t)] using phi_le_affine (f p.1) (g p.1) t (hf p hp) (hg p hp) ht₀ ht₁
      _ = _ := by rw [mean_sub, mean_mul_left, mean_mul_left, mul_comm (Real.log t)]
  rcases hf'.eq_or_lt with h | h
  · rw [← h, phi_zero _ hg']
    by_contra hpos
    have hpos := lt_of_not_ge hpos
    let L := mean w (fun p => phi (f p) (g p))
    let c := L / (1 + mean w g)
    have hd : 0 < 1 + mean w g := by linarith
    have hc : 0 < c := div_pos hpos hd
    let t := min 1 c
    have ht := lt_min zero_lt_one hc
    have hs : t * mean w g < L := by
      calc
        _ ≤ c * mean w g := mul_le_mul_of_nonneg_right (min_le_right _ _) hg'
        _ < c * (1 + mean w g) := mul_lt_mul_of_pos_left (by linarith) hc
        _ = L := div_mul_cancel₀ _ hd.ne'
    have hupper := haff t ht (min_le_left _ _)
    rw [← h, zero_mul, sub_zero] at hupper
    exact hs.not_ge hupper
  · obtain ⟨t, ht₀, ht₁, ht⟩ := phi_support _ _ h
    rw [ht]
    exact haff t ht₀ ht₁

private theorem phi_saving_eq (a w : ℝ) (ha : 0 < a) (hw : 0 ≤ w) :
    a+w-phi a (a+w) = w-a*Real.log (1+w/a) := by
  rcases hw.eq_or_lt with h | h
  · subst w
    simp [phi]
  · have he : (a + w) / a = 1 + w / a := by rw [add_div, div_self ha.ne']
    rw [phi, ite_eq_right (by linarith), he]
    ring

private theorem phi_saving_mono (a b w u : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hw : 0 ≤ w) (hwu : w ≤ u) : b+w-phi b (b+w) ≤ a+u-phi a (a+u) := by
  obtain ⟨t, ht₀, ht₁, h⟩ := phi_support b (b+w) (ha.trans_le hab)
  have haff := phi_le_affine a (a+u) t ha.le (add_nonneg ha.le (hw.trans hwu)) ht₀ ht₁
  have hlog := Real.log_le_sub_one_of_pos ht₀
  have hb := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab)
    (show 1 - t + Real.log t ≤ 0 by linarith)
  have hu := mul_nonneg (sub_nonneg.mpr hwu) (sub_nonneg.mpr ht₁)
  rw [h]
  nlinarith only [haff, hb, hu]

private theorem phi_rescale (a v ε : ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hε : ε ∈ Set.Icc (0 : ℝ) (1/2)) :
    phi (a/(1-ε)) v ≤ phi a v + 2*ε*v/Real.exp 1 := by
  obtain ⟨hε₀, hε₁⟩ := hε
  have hd : 0 < 1 - ε := by linarith
  have he := Real.exp_pos 1
  have herror : 0 ≤ 2*ε*v/Real.exp 1 := by positivity
  rcases ha.eq_or_lt with h | ha
  · subst a
    simpa [phi_zero v hv] using herror
  · by_cases h : v ≤ a
    · have h' : v ≤ a / (1-ε) := by
        apply (le_div_iff₀ hd).mpr
        nlinarith only [h, mul_nonneg hv hε₀]
      simpa [phi, h, h'] using herror
    · have hv' : 0 < v := ha.trans (lt_of_not_ge h)
      have ht₀ := div_pos ha hv'
      have ht₁ := (div_le_one hv').mpr (le_of_not_ge h)
      have haff := phi_le_affine (a / (1-ε)) v (a/v) (div_nonneg ha.le hd.le) hv ht₀ ht₁
      have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hv' ha) he)
      rw [Real.log_div (div_pos hv' ha).ne' he.ne', Real.log_exp] at hlog
      have hlog_bound : a * Real.log (v/a) ≤ v / Real.exp 1 := by
        have hprod : a * (v / a / Real.exp 1) = v / Real.exp 1 := by field_simp
        have := mul_le_mul_of_nonneg_left hlog ha.le
        rw [mul_sub, mul_sub, mul_one, hprod] at this
        linarith
      have hfrac : ε / (1-ε) ≤ 2*ε := by
        apply (div_le_iff₀ hd).mpr
        nlinarith only [mul_nonneg hε₀ (show 0 ≤ 1 - 2*ε by linarith)]
      have hterm := (mul_le_mul_of_nonneg_left hlog_bound (div_nonneg hε₀ hd.le)).trans
        (mul_le_mul_of_nonneg_right hfrac (div_nonneg hv he.le))
      rw [Real.log_div ha.ne' hv'.ne', div_mul_cancel₀ _ hv'.ne'] at haff
      rw [Real.log_div hv'.ne' ha.ne'] at hterm
      rw [show phi a v = a * (1 + (Real.log v - Real.log a)) by
        rw [phi, ite_eq_right h, Real.log_div hv'.ne' ha.ne']]
      have halg : a / (1-ε) = a + (ε / (1-ε)) * a := by
        field_simp
        ring
      calc
        _ ≤ a - a / (1-ε) * (Real.log a - Real.log v) := haff
        _ = a * (1 + (Real.log v - Real.log a)) +
              ε / (1-ε) * (a * (Real.log v - Real.log a)) := by rw [halg]; ring
        _ ≤ _ := by linear_combination hterm

/-- lem:Phi. Jensen's inequality is stated in two coordinates. -/
theorem phi_properties :
    (∀ a b v w t : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ v → 0 ≤ w → t ∈ Set.Icc 0 1 →
      t*phi a v + (1-t)*phi b w ≤ phi (t*a+(1-t)*b) (t*v+(1-t)*w)) ∧
    (∀ a b v w : ℝ, 0 ≤ a → a ≤ b → 0 ≤ v → v ≤ w → phi a v ≤ phi b w) ∧
    (∀ a w : ℝ, 0 < a → 0 ≤ w → a+w-phi a (a+w) = w-a*Real.log (1+w/a)) ∧
    (∀ a b w u : ℝ, 0 < a → a ≤ b → 0 ≤ w → w ≤ u →
      b+w-phi b (b+w) ≤ a+u-phi a (a+u)) ∧
    (∀ a v ε : ℝ, 0 ≤ a → 0 ≤ v → ε ∈ Set.Icc 0 (1/2) →
      phi (a/(1-ε)) v ≤ phi a v + 2*ε*v/Real.exp 1) :=
  ⟨phi_concave, phi_mono, phi_saving_eq, phi_saving_mono, phi_rescale⟩

end BoundedWeights
