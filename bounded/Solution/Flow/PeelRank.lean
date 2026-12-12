module

public import Solution.Flow.PeelAmount
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith

/-! Every partial peel increases the rank of the tight capacity rows. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Flow

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

@[expose] def RootedCuts.normal (N : RootedCuts V E) (i : N.Row) (a : E) : ℚ :=
  match i with
  | .inl (.inl e) => if a = e then 1 else 0
  | .inl (.inr e) => if a = e then -1 else 0
  | .inr U => if N.tail a ∉ U.val ∧ N.head a ∈ U.val then 1 else 0

def RootedCuts.tightSpan (N : RootedCuts V E) (w : ℚ) (p : E → ℚ) : Submodule ℚ (E → ℚ) :=
  Submodule.span ℚ (N.normal '' {i | N.slack w p i = 0})

omit [Fintype V] in
private lemma dot_normal (N : RootedCuts V E) (d : E → ℚ) (i : N.Row) :
    (∑ e, d e*N.normal i e) = N.slack 0 d i := by
  rcases i with (e | e) | U
  · simp [RootedCuts.normal,RootedCuts.slack,mul_ite]
  · simp [RootedCuts.normal,RootedCuts.slack,mul_ite]
  · simp only [RootedCuts.slack,mul_zero,sub_zero,BoundedWeights.directedCutValue]
    exact sum_congr rfl fun e _ => by simp [RootedCuts.normal,mul_ite]

omit [Fintype V] in
lemma RootedCuts.tightRank_le (N : RootedCuts V E) (w : ℚ) (p : E → ℚ) :
    Module.finrank ℚ (N.tightSpan w p) ≤ Fintype.card E :=
  (Submodule.finrank_le _).trans_eq (Module.finrank_pi ℚ)

lemma RootedCuts.peel_increases_rank (N : RootedCuts V E) (w : ℚ) (p y : E → ℚ)
    (hw : 0 < w) (hp : N.scaledFeasible w p) (hy : N.inFace w p y)
    (hPartial : N.peelAmount w p y < w) :
    let a := N.peelAmount w p y
    Module.finrank ℚ (N.tightSpan w p) < Module.finrank ℚ (N.tightSpan (w-a) (fun e => p e-a*y e)) := by
  classical
  let a := N.peelAmount w p y
  let q (e : E) := p e-a*y e
  let d (e : E) := p e-w*y e
  have hStable (i : N.Row) (hi : N.slack w p i = 0) : N.slack (w-a) q i = 0 := by
    simp only [q,N.slack_sub_scaled,hi,hy.2 i hi,mul_zero,sub_zero]
  obtain ⟨i,_,hPos,hNew⟩ := (N.peelAmount_spec hw hp hy).2.2.2.2 hPartial
  have hNeg : N.slack 0 d i < 0 := by
    have hOld : N.slack w p i = a*N.slack 1 y i := by
      simpa only [N.slack_sub_scaled,sub_eq_zero] using hNew
    have hDiff : N.slack 0 d i = (a-w)*N.slack 1 y i := by
      have h := N.slack_sub_scaled w w p y i
      rw [sub_self,hOld] at h
      rw [sub_mul]
      exact h
    rw [hDiff]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hPartial) hPos
  let L : (E → ℚ) →ₗ[ℚ] ℚ := dotProductBilin ℚ ℚ d
  have hKer : N.tightSpan w p ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro z ⟨j,hj,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [show L (N.normal j) = ∑ e,d e*N.normal j e from rfl,dot_normal]
    have h := N.slack_sub_scaled w w p y j
    change N.slack w p j = 0 at hj
    rw [sub_self,hj,hy.2 j hj,mul_zero,sub_zero] at h
    exact h
  have hNot : N.normal i ∉ N.tightSpan w p := by
    intro hi
    have h := LinearMap.mem_ker.mp (hKer hi)
    rw [show L (N.normal i) = ∑ e,d e*N.normal i e from rfl,dot_normal] at h
    exact hNeg.ne h
  have hNext : N.normal i ∈ N.tightSpan (w-a) q := Submodule.subset_span ⟨i,hNew,rfl⟩
  have hLe : N.tightSpan w p ≤ N.tightSpan (w-a) q :=
    Submodule.span_mono (Set.image_mono fun j hj => hStable j hj)
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hLe fun h => hNot (h hNext))

end BoundedWeights.Flow
