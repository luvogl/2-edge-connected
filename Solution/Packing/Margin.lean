module

public import Model
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Solution.Graph.DegreeAccounting
import Solution.Packing.Branch
import Solution.Packing.Savings

/-! A large slack or concentration gives the stated packing margin. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

open Graph

private lemma saving_monotone : MonotoneOn saving (Set.Ici 0) := by
  intro a ha b hb hab
  have ha₀ : 0 < 1 + a := by linarith only [Set.mem_Ici.mp ha]
  have hb₀ : 0 < 1 + b := by linarith only [Set.mem_Ici.mp hb]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb₀ ha₀)
  rw [Real.log_div hb₀.ne' ha₀.ne'] at hlog
  have hdiv : (1+b)/(1+a)-1 ≤ b-a := by
    have hmul := mul_nonneg (Set.mem_Ici.mp ha) (sub_nonneg.mpr hab)
    have h : (1+b)/(1+a) ≤ 1+(b-a) :=
      (div_le_iff₀ ha₀).mpr (by nlinarith only [hmul])
    linarith only [h]
  unfold saving
  linarith only [hlog,hdiv]

private lemma saving_lower {b : ℝ} (hb : 0 ≤ b) : b^2/(2*(1+b)) ≤ saving b := by
  let f (t : ℝ) := saving t - t^2/(2*(1+b))
  let f' (t : ℝ) := 1 - (1+t)⁻¹ - (2*t)/(2*(1+b))
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (f' t) t := by
    have hne : 1+t ≠ 0 := by linarith only [ht]
    have h₁ := (hasDerivAt_id t).const_add 1
    have h₂ := (Real.hasDerivAt_log hne).comp t h₁
    have h₃ := ((hasDerivAt_id t).pow 2).div_const (2*(1+b))
    simpa [f, f', saving, Function.comp_def, Pi.sub_def] using ((hasDerivAt_id t).sub h₂).sub h₃
  have hmono : MonotoneOn f (Set.Icc 0 b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 b)
    · exact fun t ht => (hd t ht.1).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht).1).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc 0 b := interior_subset ht
      have h₁ : 0 < 1+t := by linarith only [ht'.1]
      have h₂ : 0 < 1+b := by linarith only [hb]
      have h := div_le_div_of_nonneg_left ht'.1 h₁ (by linarith only [ht'.2] : 1+t ≤ 1+b)
      have hform : 1 - (1+t)⁻¹ = t/(1+t) := by field_simp; ring
      have hden : (2*t)/(2*(1+b)) = t/(1+b) := by field_simp
      simpa only [f',hform,hden,sub_nonneg] using h
  have h := hmono ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ hb
  simpa [f,saving] using (sub_nonneg.mp (show 0 ≤ f b by simpa [f,saving] using h))

private lemma margin_le_saving (K : ℚ) (hK : 1 ≤ K) (s : ℝ) (hs : (gamma K : ℝ) ≤ s) :
    4*(sigma K : ℝ) + 2*(eta K : ℝ) ≤ saving s := by
  let k : ℝ := K
  let g : ℝ := gamma K
  have hk : 1 ≤ k := by
    dsimp [k]
    exact_mod_cast hK
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have hg : g = 1/(10^8*k^3) := by norm_num [g, k, gamma]
  have hg₀ : 0 ≤ g := by rw [hg]; positivity
  have hg₁ : g ≤ 1/100 := by
    rw [hg]
    have h := one_le_pow₀ hk (n := 3)
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [h]
  have hgSq : g^2 = (1/10^16)/k^6 := by rw [hg]; ring
  have hm : 4*(sigma K : ℝ) + 2*(eta K : ℝ) = (4/10^17+2/10^19)/k^6 := by
    norm_num [sigma, eta, k]
    ring
  rw [hm]
  calc
    _ ≤ (1/10^16 / k^6)/(2*(1+g)) := by
      have hden : 0 < 2*(1+g) := by positivity
      rw [le_div_iff₀ hden]
      field_simp
      nlinarith only [hg₁]
    _ = g^2/(2*(1+g)) := by rw [hgSq]
    _ ≤ saving g := saving_lower hg₀
    _ ≤ saving s := saving_monotone hg₀ (hg₀.trans hs) hs

theorem completed_margin (G : Graph) (K : ℚ) (x : Point G) (hx : G.context K x)
    (r : V G) (w : Mix (Pair G)) (hw : G.packing x r w) (Q : Pair G → Edges G)
    (large : (gamma K : ℝ) ≤ G.slack x/G.z x ∨ (gamma K : ℝ) ≤ G.delta x)
    (hq : ∀ d ∈ w, G.minimumTree d.1 (Q d.1) (fun e => if (gamma K : ℝ) ≤ G.slack x/G.z x
      then G.c e-1 else G.c e*(1-x e))) (H : Pair G → Edges G)
    (hH : G.completedRuns K x r w Q H) : G.bestBound w Q H ((2-4*sigma K)*G.z x) := by
  obtain ⟨s, hs, hdisc⟩ : ∃ s : ℝ, (gamma K : ℝ) ≤ s ∧
      ((s = G.slack x/G.z x ∧ ∀ d ∈ w, G.minimumTree d.1 (Q d.1) (fun e => G.c e-1)) ∨
      (s = G.delta x ∧ ∀ d ∈ w, G.minimumTree d.1 (Q d.1) (fun e => G.c e*(1-x e)))) := by
    by_cases h : (gamma K : ℝ) ≤ G.slack x/G.z x
    · exact ⟨_,h,Or.inl ⟨rfl,by simpa only [ite_eq_left h] using hq⟩⟩
    · exact ⟨_,large.resolve_left h,Or.inr ⟨rfl,by simpa only [ite_eq_right h] using hq⟩⟩
  obtain ⟨hbuy,d,hd,hprice⟩ := packing_savings G K x hx r w hw Q s H hH hdisc
  have hm := margin_le_saving K hx.1 s hs
  obtain ⟨_, _, _, _, _, _, hk, hz, _, _, _⟩ := degree_accounting G K x hx
  have hz₀ : 0 ≤ G.z x := (Nat.cast_nonneg G.k).trans (hk.trans hz)
  exact ⟨hbuy,d,hd,hprice.trans (mul_le_mul_of_nonneg_right (by linarith only [hm]) hz₀)⟩

/-- cor:packing-margin -/
theorem packing_margin (G : Graph) (K : ℚ) (x : Point G) (hx : G.context K x)
    (r : V G) (w : Mix (Pair G)) (hw : G.packing x r w) (Q : Pair G → Edges G)
    (large : (gamma K : ℝ) ≤ G.slack x/G.z x ∨ (gamma K : ℝ) ≤ G.delta x)
    (hq : ∀ d ∈ w, G.minimumTree d.1 (Q d.1) (fun e => if (gamma K : ℝ) ≤ G.slack x/G.z x
      then G.c e-1 else G.c e*(1-x e))) :
    (∃ d ∈ w, ∃ U W n, G.initial d.1 (Q d.1) r U ∧
      Greedy G K x (G.free ∪ Q d.1) U n (.inl W) ∧ ¬ G.thinRow K x (G.free ∪ Q d.1) W) ∨
    ∃ H, G.completedRuns K x r w Q H ∧ G.bestBound w Q H ((2-4*sigma K)*G.z x) := by
  have hc : ∀ d ∈ w, G.connects d.1 (Q d.1) := fun d hd => (hq d hd).1
  rcases (packing_branch G K x hx r w hw Q hc).1 with hbad | ⟨H,hH⟩
  · exact Or.inl hbad
  exact Or.inr ⟨H,hH,completed_margin G K x hx r w hw Q large hq H hH⟩

end BoundedWeights
