module

public import Solution.Flow.TightCuts
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Laminar cut equations and the fractional perturbation they imply.

Adapted from forest-augmentation, revision ff10561, generalizing the scalar type.
-/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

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
    (p q : E → Finset V) (d : E → 𝕜) (U : Finset V) : 𝕜 :=
  ∑ e, ((if p e = U then d e else 0) - (if q e = U then d e else 0))

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
private theorem laminar_cut_balances {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (tail head : E → V) (F : Finset (Finset V)) (hV : univ ∈ F)
    (hF : ∀ U ∈ F, ∀ W ∈ F, LaminarPair U W) :
    ∃ p q : E → Finset V, (∀ e, p e ∈ F ∧ q e ∈ F) ∧
      ∀ (d : E → 𝕜) (U : Finset V), U ∈ F →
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

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
private theorem laminar_balances_mem_subgroup {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (M : AddSubgroup 𝕜) (b : Finset V → 𝕜)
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
    ∃ d : E → 𝕜, (∀ e ∉ S, d e = 0) ∧ (∃ e ∈ S, d e ≠ 0) ∧
      ∀ U, (∑ e, ((if p e = U then d e else 0) - (if q e = U then d e else 0))) = 0 := by
  classical
  by_cases hloop : ∃ e ∈ S, p e = q e
  · obtain ⟨e,he,heq⟩ := hloop
    let d (f : E) : 𝕜 := if f = e then 1 else 0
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
  let column (e : S) (U : rows) : 𝕜 :=
    (if p e = U then 1 else 0) - (if q e = U then 1 else 0)
  have hdep : ¬ LinearIndependent 𝕜 column := by
    intro h
    have hc := LinearIndependent.fintype_card_le_finrank h
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,Fintype.card_coe,
      card_erase_of_mem hU₀] at hc
    have hp := card_pos.mpr ⟨U₀,hU₀⟩
    omega
  obtain ⟨c,hc,e,he⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let d (e : E) := if h : e ∈ S then c ⟨e,h⟩ else 0
  refine ⟨d,fun e he => by simp [d,he],⟨e,e.property,by simpa [d,e.property] using he⟩,?_⟩
  let b (U : V) : 𝕜 :=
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
theorem fractional_rooted_cut_direction {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (tail head : E → V) (r : V) (k : ℤ) (x : E → 𝕜)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hf : ∀ U : Finset V, U.Nonempty → r ∉ U → (k : 𝕜) ≤ directedCutValue tail head x U)
    (hfrac : ∃ e, 0 < x e ∧ x e < 1) :
    ∃ d : E → 𝕜,
      (∀ e, x e = 0 ∨ x e = 1 → d e = 0) ∧ (∃ e, d e ≠ 0) ∧
      ∀ U : Finset V, U.Nonempty → r ∉ U → directedCutValue tail head x U = k →
        directedCutValue tail head d U = 0 := by
  classical
  obtain ⟨F,hF,hlam,hspan⟩ := tight_directed_cuts_laminar tail head r (k : 𝕜) x (fun e => (hx e).1) hf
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
    laminar_cut_balances (𝕜 := 𝕜) tail head J (mem_insert_self _ _) hJ
  let M := (Int.castAddHom 𝕜).range
  have hint (z : ℤ) : (z : 𝕜) ∈ M := ⟨z,rfl⟩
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
    change (z : 𝕜) = x f at hz
    have hff := (mem_filter.mp hm.1).2
    rw [← hz] at hff
    have h₀ : (0 : ℤ) < z := by exact_mod_cast hff.1
    have h₁ : z < (1 : ℤ) := by exact_mod_cast hff.2
    omega
  obtain ⟨d,hd,hdne,hb⟩ := arc_balances_have_kernel (𝕜 := 𝕜) p q S hS hdeg
  have hbox (e : E) (he : x e = 0 ∨ x e = 1) : d e = 0 := by
    apply hd
    rcases he with h | h <;> simp [S,h]
  refine ⟨d,hbox,?_,hspan d (fun e he => hbox e (Or.inl he)) ?_⟩
  · obtain ⟨f,_,hf⟩ := hdne
    exact ⟨f,hf⟩
  · intro U hU
    rw [hrows d U (mem_insert_of_mem hU)]
    exact sum_eq_zero fun W _ => hb W

end BoundedWeights
