module

public import Solution.Paths.MomentSeeds
public import Mathlib.FieldTheory.Finite.GaloisField
import Solution.Machines.PowerOfTwoEncoding

/-! Match the prescribed number of samples using a fixed field and a growing site dimension. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def stateWidth (K : ℚ) : ℕ := Nat.clog 2 ⌈100*K⌉₊ + 1

lemma stateWidth_pos (K : ℚ) : 0 < stateWidth K := Nat.succ_pos _

lemma stateWidth_layers (K : ℚ) : 2^stateWidth K = 2*layers K := by
  simp only [stateWidth,layers,nextPower,pow_succ']

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev StateField (K : ℚ) := GaloisField 2 (stateWidth K)

noncomputable instance stateFieldFintype (K : ℚ) : Fintype (StateField K) := Fintype.ofFinite _

lemma stateField_card (K : ℚ) : Fintype.card (StateField K) = 2^stateWidth K := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (stateWidth K) (stateWidth_pos K).ne'

def stateFieldCode (K : ℚ) : StateField K ≃ Fin (2^stateWidth K) :=
  Fintype.equivOfCardEq (by rw [stateField_card,Fintype.card_fin])

def stateFieldLabel (K : ℚ) : StateField K ≃ Fin (layers K) × Bool :=
  Fintype.equivOfCardEq (by simp [stateField_card,stateWidth_layers,Fintype.card_prod,mul_comm])

@[expose] def stateExponent (K : ℚ) (k : ℕ) : ℕ := Nat.clog 2 (max k (2*layers K))

@[expose] def siteDimension (K : ℚ) (k : ℕ) : ℕ :=
  (stateExponent K k + stateWidth K - 1)/stateWidth K

@[expose] def smallStateBound (K : ℚ) : ℕ := 2^(3*stateWidth K)

lemma seedFits (K : ℚ) {k : ℕ} (hk : smallStateBound K < k) :
    stateWidth K * (1 + siteDimension K k*2) ≤ 3*stateExponent K k := by
  let r := stateWidth K
  let s := stateExponent K k
  let d := siteDimension K k
  have hr : 0 < r := stateWidth_pos K
  have hMax : max k (2*layers K) ≤ 2^s := Nat.le_pow_clog (by decide : 1 < 2) _
  have hLog : 3*r ≤ s := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hk.le.trans ((le_max_left _ _).trans hMax))
  have hUpper : d*r ≤ s+r-1 := Nat.div_mul_le_self _ _
  change r * (1+d*2) ≤ 3*s
  rw [mul_add,mul_one,← mul_assoc,mul_comm r d]
  omega

lemma componentSites_fit (K : ℚ) (G : Graph) :
    G.k ≤ (2^stateWidth K)^(siteDimension K G.k) := by
  have hLog : max G.k (2*layers K) ≤ 2^stateExponent K G.k := Nat.le_pow_clog (by decide : 1 < 2) _
  have hn := (ceilStride_spec (stateExponent K G.k) (stateWidth K) (stateWidth_pos K)).2.1
  exact (le_max_left _ _).trans (hLog.trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hn))

abbrev stateCount (K : ℚ) (k : ℕ) := (nextPower (max k (2*layers K)))^3

def largeState (G : Graph) (K : ℚ) (i : Fin (stateCount K G.k)) : G.levelState (layers K) :=
  let h := pow_pos (by decide : 0 < (2 : ℕ)) (stateWidth K)
  let code := stateFieldCode K
  let d := siteDimension K G.k
  fun C => stateFieldLabel K (momentEvaluation (momentSites G code h d) (momentCoefficients code h d i.val) C)

lemma largeState_apply (G : Graph) (K : ℚ) (i : Fin (stateCount K G.k)) (C : FreeComponent G) :
    largeState G K i C =
      let h : 0 < (2:ℕ)^stateWidth K := pow_pos (by decide) _
      let code := stateFieldCode K
      let d := siteDimension K G.k
      stateFieldLabel K (momentEvaluation (fun _ : Unit => fun j : Fin d => fieldDigit code h (G.componentRanks C).val j.val)
        (momentCoefficients code h d i.val) ()) := by
  simp only [largeState,momentEvaluation_apply]
  rfl

/-- Padding the coefficient indices gives exactly the required number of assignments. -/
theorem admissible_large_states (G : Graph) (K : ℚ) (hk : smallStateBound K < G.k) :
    let S := List.ofFn (largeState G K)
    G.admissible (S.map fun s => (s,1/(S.length : ℝ))) := by
  let r := stateWidth K
  let s := stateExponent K G.k
  let d := siteDimension K G.k
  let a := r*(1+d*2)
  let pad := 2^(3*s-a)
  have hN : stateCount K G.k = pad*(2^r)^(1+d*2) := by
    have ha : a ≤ 3*s := seedFits K hk
    change (2^s)^3 = 2^(3*s-a) * (2^r)^(1+d*2)
    rw [← pow_mul,← pow_mul,← pow_add]
    change 2^(s*3) = 2^((3*s-a)+a)
    rw [Nat.sub_add_cancel ha,mul_comm s]
  exact admissible_moment_seeds G (stateFieldCode K) (stateFieldLabel K)
    (pow_pos (by decide : 0 < 2) _) (pow_pos (by decide : 0 < 2) _) hN (componentSites_fit K G)

end BoundedWeights
