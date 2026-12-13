module

public import Solution.Optimization.RationalArithmetic
import Solution.Machines.FlagCounts
import Solution.Machines.MaskRanks
import Solution.Machines.NaturalComparison
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! Test whether a unary index belongs to a residue class by checking the
canonical denominator of its rational difference divided by the modulus. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

noncomputable def Machine.unaryRat : Machine :=
  let sign := Machine.mapWord (fun _ => []) [false]
  let den := Machine.mapWord (fun _ => []) (natWord 1)
  sign.concatOutput (Machine.countFlags.concatOutput den)

theorem Machine.runs_unaryRat (n : ℕ) :
    Machine.unaryRat.runs (List.replicate n true) (ratWord n) := by
  let w := List.replicate n true
  have hw : w.flatMap (fun _ => ([] : Word)) = [] := by simp [w,List.flatMap_replicate]
  have hs := Machine.runs_mapWord (fun _ => []) [false] w
  have hd := Machine.runs_mapWord (fun _ => []) (natWord 1) w
  rw [hw,List.nil_append] at hs hd
  have hn := Machine.runs_countFlags w
  have he : w.countP id = n := by simp only [w,List.countP_replicate,id_eq,ite_true]
  rw [he] at hn
  have h := Machine.runs_concatOutput _ _ w _ _ hs (Machine.runs_concatOutput _ _ w _ _ hn hd)
  have he' : [false] ++ (natWord n ++ natWord 1) = ratWord (n : ℚ) := by
    simp [ratWord]
  rwa [he'] at h

theorem Machine.runs_unaryRat_onMask {n : ℕ} (S : Finset (Fin n)) :
    Machine.unaryRat.runs (setWord S) (ratWord (S.card : ℚ)) := by
  let w := setWord S
  have hz : w.flatMap (fun _ => ([] : Word)) = [] := by simp
  have hs := Machine.runs_mapWord (fun _ => []) [false] w
  have hd := Machine.runs_mapWord (fun _ => []) (natWord 1) w
  rw [hz,List.nil_append] at hs hd
  have hn := Machine.runs_countFlags w
  change Machine.countFlags.runs w (natWord ((setWord S).countP id)) at hn
  rw [setWord_countP] at hn
  have h := Machine.runs_concatOutput _ _ w _ _ hs (Machine.runs_concatOutput _ _ w _ _ hn hd)
  have heq : [false] ++ (natWord S.card ++ natWord 1) = ratWord (S.card : ℚ) := by simp [ratWord]
  rwa [heq] at h

private theorem divisibility_iff_den {B i r : ℕ} (hB : 0 < B) (hr : r < B) :
    (((i : ℚ) - r) / B).den = 1 ↔ i % B = r := by
  have hB' : (0 : ℚ) < B := by exact_mod_cast hB
  let q := ((i : ℚ) - r) / B
  have he : ((B : ℤ) ∣ (i : ℤ) - r) ↔ i % B = r := by
    rw [← Nat.modEq_iff_dvd]
    change r % B = i % B ↔ i % B = r
    rw [Nat.mod_eq_of_lt hr,eq_comm]
  rw [← he]
  constructor
  · intro hn
    have hq : (q.num : ℚ) = q := Rat.intCast_num_of_den_eq_one hn
    refine ⟨q.num,?_⟩
    have he : ((i : ℚ) - r) = (B : ℚ)*q.num := by
      rw [mul_comm, hq]
      exact ((div_mul_cancel₀ _ hB'.ne')).symm
    exact_mod_cast he
  · rintro ⟨k,hk⟩
    have hq : q = (k : ℚ) := (div_eq_iff hB'.ne').mpr (by
      rw [mul_comm]
      exact_mod_cast hk)
    change q.den = 1
    rw [hq,Rat.den_intCast]

noncomputable def Machine.residueTest (B : ℕ) : Machine :=
  let denominator := Machine.dropBit.compose Machine.dropNatWord
  let readI := Machine.takeFramePayload.compose Machine.unaryRat
  let readR := Machine.keepFrameContext.compose Machine.unaryRat
  let difference := (readI.pairOutput readR).compose Machine.subtractRat
  let quotient := (difference.pairOutput (Machine.mapWord (fun _ => []) (ratWord B))).compose Machine.divideRat
  let pair := denominator.pairOutput (Machine.mapWord (fun _ => []) (natWord 1))
  quotient.compose (pair.compose Machine.equalNat)

theorem Machine.runs_residueTest (B i r : ℕ) (hB : 0 < B) (hr : r < B) :
    (Machine.residueTest B).runs (frameWord (List.replicate r true) (List.replicate i true))
      [decide (i % B = r)] := by
  let R := List.replicate r true
  let I := List.replicate i true
  let w := frameWord R I
  let q := ((i : ℚ) - r) / B
  have hB' : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  have hi := Machine.runs_compose _ _ w _ _ (Machine.runs_takeFramePayload R I) (Machine.runs_unaryRat i)
  have hr' := Machine.runs_compose _ _ w _ _ (Machine.runs_keepFrameContext R I) (Machine.runs_unaryRat r)
  have hdiff := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ _ _ _ hi hr')
    (Machine.runs_subtractRat i r)
  have hconst (w : Word) (c : Word) : (Machine.mapWord (fun _ => []) c).runs w c := by
    have he : w.flatMap (fun _ => ([] : Word)) = [] := by simp
    simpa only [he,List.nil_append] using Machine.runs_mapWord (fun _ => []) c w
  have hdiv := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ _ _ _ hdiff (hconst w (ratWord B)))
    (Machine.runs_divideRat ((i : ℚ) - r) B hB')
  have hden : (Machine.dropBit.compose Machine.dropNatWord).runs (ratWord q) (natWord q.den) := by
    unfold ratWord
    simp only [List.singleton_append]
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_dropBit _ _) (Machine.runs_dropNatWord _ _)
  have hcmp := Machine.runs_equalNat q.den 1
  have hp : decide (q.den = 1) = decide (i % B = r) := Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq,q]
    exact divisibility_iff_den hB hr)
  rw [hp] at hcmp
  exact Machine.runs_compose _ _ w _ _ hdiv (Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ hden (hconst (ratWord q) (natWord 1))) hcmp)

end WeightedECSS
