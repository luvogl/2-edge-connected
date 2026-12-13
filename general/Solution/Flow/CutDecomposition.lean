module

public import Model
public import Solution.Flow.RootedCutRounding
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Peel an integral cut point from the current face and retain its mixture weight. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

theorem exists_rooted_cut_mixture {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (tail head : E → V) (r : V) (k : ℤ) (x : E → 𝕜)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hf : ∀ U : Finset V, U.Nonempty → r ∉ U → (k : 𝕜) ≤ directedCutValue tail head x U) :
    ∃ w : List ((E → 𝕜) × 𝕜), w.length ≤ Fintype.card E + 1 ∧ ((∀ a ∈ w, 0 ≤ a.2) ∧ (w.map Prod.snd).sum = 1) ∧
      (∀ a ∈ w, (∀ e, a.1 e = 0 ∨ a.1 e = 1) ∧
        ∀ U : Finset V, U.Nonempty → r ∉ U → (k : 𝕜) ≤ directedCutValue tail head a.1 U) ∧
      ∀ e, (w.map fun a => a.2 * a.1 e).sum = x e := by
  classical
  let I := (E ⊕ E) ⊕ {U : Finset V // U.Nonempty ∧ r ∉ U}
  let slack (z : E → 𝕜) : I → 𝕜
    | .inl (.inl e) => z e
    | .inl (.inr e) => 1 - z e
    | .inr U => directedCutValue tail head z U - k
  let active (z : E → 𝕜) := (univ : Finset I).filter fun i => slack z i = 0
  let normal (i : I) (e : E) : 𝕜 := match i with
    | .inl (.inl a) => if e = a then 1 else 0
    | .inl (.inr a) => if e = a then -1 else 0
    | .inr U => if tail e ∉ U.val ∧ head e ∈ U.val then 1 else 0
  let tightSpan (z : E → 𝕜) := Submodule.span 𝕜 (normal '' (↑(active z) : Set I))
  have hRank (z : E → 𝕜) : Module.finrank 𝕜 (tightSpan z) ≤ Fintype.card E :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_pi 𝕜)
  suffices ∃ w : List ((E → 𝕜) × 𝕜), w.length ≤ Fintype.card E - Module.finrank 𝕜 (tightSpan x) + 1 ∧ ((∀ a ∈ w, 0 ≤ a.2) ∧ (w.map Prod.snd).sum = 1) ∧
      (∀ a ∈ w, (∀ e, a.1 e = 0 ∨ a.1 e = 1) ∧
        ∀ U : Finset V, U.Nonempty → r ∉ U → (k : 𝕜) ≤ directedCutValue tail head a.1 U) ∧
      ∀ e, (w.map fun a => a.2 * a.1 e).sum = x e from by
    obtain ⟨w,hlen,hw⟩ := this
    exact ⟨w,hlen.trans (by omega),hw⟩
  generalize heq : Fintype.card E - Module.finrank 𝕜 (tightSpan x) = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    obtain ⟨y,hy,hybox,hycut,hyface,_⟩ := integral_rooted_cut_point_in_face tail head r k x (fun _ => 0) hx hf
    by_cases hxy : x = y
    · subst y
      exact ⟨[(x,1)],by simp,by simp,by simpa using And.intro hy hycut,by simp⟩
    let b (i : I) := slack x i - slack y i
    have hs (i : I) : 0 ≤ slack x i := by
      rcases i with (e | e) | ⟨U,hU,hr⟩
      · exact (hx e).1
      · exact sub_nonneg.mpr (hx e).2
      · exact sub_nonneg.mpr (hf U hU hr)
    have hzero (i : I) (hi : slack x i = 0) : b i = 0 := by
      rcases i with (e | e) | ⟨U,hU,hr⟩
      · change x e = 0 at hi
        simp [b,slack,hybox e (Or.inl hi)]
      · have he : x e = 1 := (sub_eq_zero.mp hi).symm
        simp [b,slack,hybox e (Or.inr he)]
      · have he : directedCutValue tail head x U = (k : 𝕜) := sub_eq_zero.mp hi
        simp [b,slack,he,hyface U hU hr he]
    have hneg : ∃ i : I, b i < 0 := by
      obtain ⟨e,he⟩ := Function.ne_iff.mp hxy
      rcases lt_or_gt_of_ne he with h | h
      · exact ⟨.inl (.inl e),sub_neg.mpr h⟩
      · exact ⟨.inl (.inr e),sub_neg.mpr (sub_lt_sub_left h _)⟩
    obtain ⟨t,ht,hstep,hkeep,j,hj,hnew⟩ := finite_slack_step (slack x) b hs hzero hneg
    let z (e : E) := x e + t * (x e - y e)
    have hshift (i : I) : slack z i = slack x i + t*b i := by
      rcases i with (e | e) | ⟨U,hU,hr⟩
      · rfl
      · simp only [slack,b,z]
        ring
      · simp only [slack,b,z,directedCutValue_add_scaled]
        have hc : directedCutValue tail head (fun e => x e - y e) U =
            directedCutValue tail head x U - directedCutValue tail head y U := by
          simp only [directedCutValue,← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by split <;> simp
        rw [hc]
        ring
    have hz (i : I) : 0 ≤ slack z i := (hshift i).symm ▸ hstep i
    have hbox (e : E) : 0 ≤ z e ∧ z e ≤ 1 := ⟨hz (.inl (.inl e)),sub_nonneg.mp (hz (.inl (.inr e)))⟩
    have hcut (U : Finset V) (hU : U.Nonempty) (hr : r ∉ U) :
        (k : 𝕜) ≤ directedCutValue tail head z U := sub_nonneg.mp (hz (.inr ⟨U,hU,hr⟩))
    have hsub : active x ⊆ active z := fun i hi =>
      mem_filter.mpr ⟨mem_univ _,(hshift i).trans (hkeep i (mem_filter.mp hi).2)⟩
    let d : E → 𝕜 := fun e => x e - y e
    let D : (E → 𝕜) →ₗ[𝕜] 𝕜 := dotProductBilin 𝕜 𝕜 d
    have hD (i : I) : D (normal i) = b i := by
      rcases i with (e | e) | ⟨U,hU,hr⟩
      · change (∑ f, d f * if f = e then 1 else 0) = x e-y e
        simp [mul_ite,d]
      · change (∑ f, d f * if f = e then -1 else 0) = (1-x e)-(1-y e)
        simp [mul_ite,d]
      · change (∑ e, d e * if tail e ∉ U ∧ head e ∈ U then 1 else 0) =
          (directedCutValue tail head x U - k) - (directedCutValue tail head y U - k)
        calc
          _ = ∑ e, ((if tail e ∉ U ∧ head e ∈ U then x e else 0) -
              (if tail e ∉ U ∧ head e ∈ U then y e else 0)) :=
            sum_congr rfl fun e _ => by by_cases h : tail e ∉ U ∧ head e ∈ U <;> simp [h,d]
          _ = _ := by rw [sum_sub_distrib]; unfold directedCutValue; ring
    have hker : tightSpan x ≤ LinearMap.ker D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact LinearMap.mem_ker.mpr ((hD i).trans (hzero i (mem_filter.mp hi).2))
    have hDnew : D (normal j) ≠ 0 := by
      intro hh
      have hb0 := (hD j).symm.trans hh
      rw [hb0,mul_zero,add_zero] at hnew
      exact hj.ne' hnew
    have hnewSpan : normal j ∈ tightSpan z := Submodule.subset_span
      ⟨j,mem_filter.mpr ⟨mem_univ _,(hshift j).trans hnew⟩,rfl⟩
    have hlt : tightSpan x < tightSpan z := lt_of_le_not_ge
      (Submodule.span_mono (Set.image_mono hsub)) (fun h => hDnew (LinearMap.mem_ker.mp (hker (h hnewSpan))))
    have hcard := Submodule.finrank_lt_finrank_of_lt hlt
    have hmax := hRank z
    obtain ⟨v,hvlen,hv,hvcut,hmean⟩ := ih (Fintype.card E - Module.finrank 𝕜 (tightSpan z))
      (by omega) z hbox hcut rfl
    let α : 𝕜 := t/(1+t)
    let β : 𝕜 := 1/(1+t)
    have hα : 0 ≤ α := by dsimp [α]; positivity
    have hβ : 0 ≤ β := by dsimp [β]; positivity
    have hsum : α + β = 1 := by
      dsimp [α,β]
      rw [← add_div,add_comm t 1,div_self (by positivity)]
    let w : List ((E → 𝕜) × 𝕜) := (y,α) :: v.map (fun a => (a.1,β*a.2))
    refine ⟨w,?_,⟨?_,?_⟩,?_,?_⟩
    · simp only [w,List.length_cons,List.length_map]
      omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hα
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
        exact mul_nonneg hβ (hv.1 p hp)
    · simp only [w, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
      rw [List.sum_map_mul_left,hv.2,mul_one]
      exact hsum
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨hy,hycut⟩
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
        exact hvcut p hp
    · intro e
      simp only [w, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, mul_assoc,
        List.sum_map_mul_left,hmean]
      dsimp [α,β,z]
      field_simp
      ring

end WeightedECSS
