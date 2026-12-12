module

public import Solution.Paths.MatchingMixtureTick
public import Solution.Flow.MixtureBounds
public import Solution.Optimization.VectorGrid
import Solution.Flow.ScaledCuts
import Mathlib.Tactic.Linarith

/-! All entries of a matching mixture stay on the input rational grid. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Flow

lemma MatchingSystem.peel_grid {m : ℕ} {L R : Type} [Fintype L] [Fintype R]
    (B : MatchingSystem (Fin m) L R) {D : ℕ} {w : ℚ} {p y : Fin m → ℚ}
    (hW : integralAtScale D w) (hP : ∀ a, integralAtScale D (p a)) (hY : ∀ a, y a = 0 ∨ y a = 1) :
    let a := B.peelAmount w p y
    integralAtScale D a ∧ integralAtScale D (w-a) ∧ ∀ e, integralAtScale D (p e-a*y e) := by
  let a := B.peelAmount w p y
  obtain ⟨i,hi⟩ := B.peelAmount_mem w p y
  have hSlack (j : MatchingSystem.Row (A := Fin m) (L := L) (R := R)) : integralAtScale D (B.slack w p j) := by
    rcases j with _ | e | u | v
    · exact hW
    · exact hP e
    · apply integral_at_scale_sub hW
      exact integralAtScale_sum p _ (fun e _ => hP e)
    · apply integral_at_scale_sub hW
      exact integralAtScale_sum p _ (fun e _ => hP e)
  have hA : integralAtScale D a := by
    change integralAtScale D (B.peelAmount w p y)
    rw [← hi]
    unfold MatchingSystem.peelCandidate
    split
    · exact hSlack i
    · exact hW
  refine ⟨hA,integral_at_scale_sub hW hA,fun e => ?_⟩
  rcases hY e with h | h
  · simpa only [h,mul_zero,sub_zero] using hP e
  · simpa only [h,mul_one] using integral_at_scale_sub (hP e) hA

@[expose] def matchingMixturePad {m : ℕ} (original : Fin m → ℚ) : Word :=
  List.replicate ((2*m+10)*(4*(vectorWord original).length+20)) true

lemma matchingTick_width {m : ℕ} (original p q y : Fin m → ℚ) (w v a : ℚ)
    (done : List (MatchingPeelItem m)) (table : Word)
    (hW : (ratWord v).length ≤ 4*(vectorWord original).length+7)
    (hP : ∀ e, (ratWord (q e)).length ≤ 4*(vectorWord original).length+7)
    (hA : (ratWord a).length ≤ 4*(vectorWord original).length+7) :
    (matchingMixtureState q v (done ++ [(y,a)])).length ≤
      (matchingMixtureState p w done).length + (frameWord table (matchingMixturePad original)).length := by
  have hVec : (vectorWord q).length ≤ m*(4*(vectorWord original).length+7) := by
    calc
      _ = ∑ e : Fin m, (ratWord (q e)).length := by
        simp only [vectorWord,List.length_flatMap,List.map_ofFn,Function.comp_def,List.sum_ofFn]
      _ ≤ ∑ _ : Fin m, (4*(vectorWord original).length+7) := sum_le_sum fun e _ => hP e
      _ = _ := by simp
  simp only [matchingMixtureState,List.map_append,List.map_cons,List.map_nil,wordBatch,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,frameWord_length,batch_entry_word_length,
    matchingItemWord,setWord,List.length_ofFn,matchingMixturePad,List.length_replicate]
  nlinarith

end BoundedWeights
