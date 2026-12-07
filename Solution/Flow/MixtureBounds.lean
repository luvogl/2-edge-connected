module

public import Solution.Flow.MixtureTick
import all Solution.Flow.FlowEncodingBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! Bound the encoded states and output items during the mixture decomposition. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Flow

lemma rational_word_bound_on_scale (D B : ℕ) (hD : 0 < D) (hLimit : D ≤ 2^B)
    (q : ℚ) (hq : 0 ≤ q) (hOne : q ≤ 1) (hGrid : integralAtScale D q) :
    (ratWord q).length ≤ 4*B+7 := by
  obtain ⟨z,hz⟩ := hGrid
  have hd : (0:ℚ) < D := by exact_mod_cast hD
  have hr : q = (z:ℚ)/D := (eq_div_iff hd.ne').mpr (by rw [hz,mul_comm])
  obtain ⟨hDen,hNum⟩ := reduced_fraction_size q z D hD hr
  have hz0 : (0:ℤ) ≤ z := by
    have hz' : (0:ℚ) ≤ z := hz.symm ▸ mul_nonneg hd.le hq
    exact_mod_cast hz'
  have hzD : z ≤ (D:ℤ) := by
    have h : (z:ℚ) ≤ D := by rw [hz]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne hd.le
    exact_mod_cast h
  have hn : z.natAbs ≤ D := by
    have he := Int.natAbs_of_nonneg hz0
    omega
  have h1 := Nat.size_le_size (hDen.trans hLimit)
  have h2 := Nat.size_le_size ((hNum.trans hn).trans hLimit)
  rw [Nat.size_pow] at h1 h2
  rw [rat_word_length]
  omega

@[expose] def RootedPurchaseNetwork.mixtureBound (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) : ℕ :=
  (N.capacityWord p).length + (N.m+3)*(N.m+1)

@[expose] def RootedPurchaseNetwork.mixturePad (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) : Word :=
  List.replicate ((2*N.m+10)*(4*N.mixtureBound p+20)) true

lemma RootedPurchaseNetwork.capacityScale_le_bits (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) :
    capacityScale p ≤ 2^((N.capacityWord p).length) := by
  simp only [capacityScale,RootedPurchaseNetwork.capacityWord,List.length_flatMap,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro e _
  apply (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [rat_word_length]
  omega

private lemma capacityWord_width (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (k : ℕ)
    (h : ∀ e, (ratWord (p e)).length ≤ k) : (N.capacityWord p).length ≤ N.m*k := by
  simp only [RootedPurchaseNetwork.capacityWord,List.length_flatMap,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin N.m, k := sum_le_sum fun e _ => h e
    _ = _ := by simp

lemma RootedPurchaseNetwork.mixtureTick_width (N : RootedPurchaseNetwork) (original : Fin N.m → ℚ)
    (p p' : Fin N.m → ℚ) (w w' a : ℚ) (y : Fin N.m → ℚ) (done : List N.PeelItem)
    (hW : (ratWord w').length ≤ 4*N.mixtureBound original+7)
    (hP : ∀ e, (ratWord (p' e)).length ≤ 4*N.mixtureBound original+7)
    (hA : (ratWord a).length ≤ 4*N.mixtureBound original+7) :
    (N.mixtureState p' w' (done ++ [(y,a)])).length ≤
      (N.mixtureState p w done).length + (frameWord N.word (N.mixturePad original)).length := by
  have hp := capacityWord_width N p' (4*N.mixtureBound original+7) hP
  simp only [RootedPurchaseNetwork.mixtureState,List.map_append,List.map_cons,List.map_nil,wordBatch,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,frameWord_length,batch_entry_word_length,
    RootedPurchaseNetwork.peelItemWord,setWord,List.length_ofFn,RootedPurchaseNetwork.mixturePad,List.length_replicate]
  nlinarith

end BoundedWeights
