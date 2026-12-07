module

public import Solution.Flow.FaceLPEncoding
import all Solution.Flow.FlowEncodingBounds
import Solution.Optimization.ExactLPBridge
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.Slack.LPFeasibilityParameters
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryArithmetic
import Mathlib.Algebra.BigOperators.Fin

/-! Choose a positive encoded mass smaller than every relevant slack. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Flow

@[expose] def RootedPurchaseNetwork.faceBits (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w : ℚ) : ℕ :=
  (ratWord w).length + (N.capacityWord p).length

@[expose] def RootedPurchaseNetwork.faceEpsilon (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w : ℚ) : ℚ :=
  1 / (2:ℚ) ^ (N.faceBits p w + (N.m+5))

lemma RootedPurchaseNetwork.faceEpsilon_spec (N : RootedPurchaseNetwork) (hDemand : N.demand = 2)
    (p : Fin N.m → ℚ) (w : ℚ) (hw : 0 < w) :
    let t := N.faceEpsilon p w
    ∃ D : ℕ, 0 < D ∧ integralAtScale D w ∧ (∀ e, integralAtScale D (p e)) ∧
      0 < t ∧ t < w ∧ t * (N.m+1+N.demand.natAbs : ℕ) ≤ 1/(D:ℚ) := by
  let D := w.den * capacityScale p
  let L := N.faceBits p w
  have hProd : 0 < capacityScale p := prod_pos fun e _ => (p e).pos
  have hD : 0 < D := Nat.mul_pos w.pos hProd
  have hDq : (0:ℚ) < D := by exact_mod_cast hD
  have hwI : integralAtScale D w := integral_at_scale_of_den_dvd D w ⟨capacityScale p,rfl⟩
  have hpI (e : Fin N.m) : integralAtScale D (p e) := integral_at_scale_of_den_dvd D (p e)
    ((dvd_prod_of_mem (fun f => (p f).den) (mem_univ e)).trans (dvd_mul_left _ _))
  have hDigit (x : ℚ) : x.den ≤ 2 ^ (ratWord x).length := by
    apply (Nat.lt_size_self _).le.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [rat_word_length]
    omega
  have hP : capacityScale p ≤ 2 ^ (N.capacityWord p).length := by
    simp only [capacityScale,RootedPurchaseNetwork.capacityWord,List.length_flatMap,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod fun e _ => hDigit (p e)
  have hBound : D ≤ 2^L := by
    rw [show L = (ratWord w).length+(N.capacityWord p).length from rfl,pow_add]
    exact Nat.mul_le_mul (hDigit w) hP
  have hB : (D:ℚ) ≤ (2:ℚ)^L := by exact_mod_cast hBound
  have hExp : (2:ℚ)^L < (2:ℚ)^(L+(N.m+5)) := by
    exact pow_lt_pow_right₀ (by decide) (by omega)
  let t := N.faceEpsilon p w
  have hT : 0 < t := by dsimp [t,RootedPurchaseNetwork.faceEpsilon]; positivity
  have ht : t < w :=
    (one_div_lt_one_div_of_lt hDq (hB.trans_lt hExp)).trans_le (reciprocal_le_of_integralAtScale hD hw hwI)
  have hNat : N.m+1+N.demand.natAbs ≤ 2^(N.m+5) := by
    rw [hDemand,show (2:ℤ).natAbs = 2 from rfl]
    have h : N.m+5 < 2^(N.m+5) := Nat.lt_two_pow_self
    omega
  have hNum : ((N.m+1+N.demand.natAbs : ℕ):ℚ) ≤ (2:ℚ)^(N.m+5) := by exact_mod_cast hNat
  have hPow : (0:ℚ) < (2:ℚ)^(L+(N.m+5)) := by positivity
  refine ⟨D,hD,hwI,hpI,hT,ht,?_⟩
  change (1/(2:ℚ)^(L+(N.m+5))) * _ ≤ 1/(D:ℚ)
  rw [div_mul_eq_mul_div,one_mul]
  apply (div_le_div_iff₀ hPow hDq).mpr
  rw [one_mul,pow_add,mul_comm ((N.m+1+N.demand.natAbs : ℕ):ℚ)]
  exact mul_le_mul hB hNum (by positivity) (by positivity)

noncomputable def Machine.inversePowerOfTwo : Machine := ExactLP.inversePowerOfTwoWordMachine.toBoundedMachine

theorem Machine.runs_inversePowerOfTwo (n : ℕ) :
    Machine.inversePowerOfTwo.runs (List.replicate n true) (ratWord (1/(2:ℚ)^n)) := by
  have h := ExactLP.inversePowerOfTwoWordMachine.runs_toBoundedMachine (ExactLP.inverse_power_of_two_word_machine_computes n)
  simpa only [Machine.inversePowerOfTwo,ExactLP.ratWord_eq,ExactLP.unaryNatWord] using h

@[expose] def RootedPurchaseNetwork.faceState (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w : ℚ) : Word :=
  frameWord N.word (frameWord (ratWord w) (N.capacityWord p))

noncomputable def Machine.prepareFaceInput : Machine :=
  let network := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let mass := args.compose Machine.keepFrameContext
  let capacities := args.compose Machine.takeFramePayload
  let m := network.compose Machine.rootedArcCount
  let bits := ((mass.concatOutput capacities).concatOutput m).compose (Machine.unaryLengthAffine 1 5)
  let eps := bits.compose Machine.inversePowerOfTwo
  network.pairOutput (mass.pairOutput (eps.pairOutput capacities))

set_option maxHeartbeats 600000 in
theorem Machine.runs_prepareFaceInput (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w : ℚ) :
    Machine.prepareFaceInput.runs (N.faceState p w) (N.faceInput p w (N.faceEpsilon p w)) := by
  let W := ratWord w
  let capacities := N.capacityWord p
  let args := frameWord W capacities
  let input := N.faceState p w
  have hN := Machine.runs_keepFrameContext N.word args
  have ha := Machine.runs_takeFramePayload N.word args
  have hW := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext W capacities)
  have hP := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload W capacities)
  have hm := Machine.runs_compose _ _ _ _ _ hN (Machine.runs_rootedArcCount N)
  have hBits := Machine.runs_concatOutput _ _ input _ _ (Machine.runs_concatOutput _ _ input _ _ hW hP) hm
  have hLength := Machine.runs_unaryLengthAffine 1 5 ((W ++ capacities) ++ List.replicate N.m true)
  have hSize : ((W ++ capacities) ++ List.replicate N.m true).length*1+5 = N.faceBits p w + (N.m+5) := by
    simp only [List.length_append,List.length_replicate,Nat.mul_one,RootedPurchaseNetwork.faceBits,W,capacities,Nat.add_assoc]
  rw [hSize] at hLength
  have he := Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hBits hLength)
    (Machine.runs_inversePowerOfTwo (N.faceBits p w + (N.m+5)))
  exact Machine.runs_pairOutput _ _ input _ _ hN (Machine.runs_pairOutput _ _ input _ _ hW (Machine.runs_pairOutput _ _ input _ _ he hP))

end BoundedWeights
