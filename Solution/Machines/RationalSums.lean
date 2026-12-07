module

public import Solution.Machines.NonnegativeRationals
import Solution.Machines.BinaryAddition
import Solution.Machines.BinarySubtraction
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.RationalComparison
import Solution.Machines.WordTransforms

/-! Add nonnegative rationals and subtract when the result is nonnegative. -/

public section
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def padPair : Machine :=
  let left := Machine.keepFrameContext
  let right := Machine.takeFramePayload
  let zeros := Machine.mapWord (fun _ => [false]) []
  (left.concatOutput (right.compose zeros)).pairOutput (right.concatOutput (left.compose zeros))

private lemma runs_padPair (a b : Word) :
    padPair.runs (frameWord a b) (frameWord (a ++ List.replicate b.length false) (b ++ List.replicate a.length false)) := by
  have ha := Machine.runs_keepFrameContext a b
  have hb := Machine.runs_takeFramePayload a b
  have hz (w : Word) : (Machine.mapWord (fun _ => [false]) []).runs w (List.replicate w.length false) := by
    simpa only [← List.map_eq_flatMap,List.map_const',List.append_nil] using Machine.runs_mapWord (fun _ => [false]) [] w
  exact Machine.runs_pairOutput _ _ _ _ _
    (Machine.runs_concatOutput _ _ _ _ _ ha (Machine.runs_compose _ _ _ _ _ hb (hz b)))
    (Machine.runs_concatOutput _ _ _ _ _ hb (Machine.runs_compose _ _ _ _ _ ha (hz a)))

private noncomputable def mergeBinary (sub : Bool) : Machine :=
  padPair.compose (if sub then Machine.subtractBinary else Machine.addBinary)

private lemma runs_mergeBinary (sub : Bool) (a b : Word) (h : sub = true → binaryValue b ≤ binaryValue a) :
    ∃ w : Word, binaryValue w = (if sub then binaryValue a - binaryValue b else binaryValue a + binaryValue b) ∧
      (mergeBinary sub).runs (frameWord a b) w := by
  let x := a ++ List.replicate b.length false
  let y := b ++ List.replicate a.length false
  have hEq : x.length = y.length := by simp [x,y,Nat.add_comm]
  have hx : binaryValue x = binaryValue a := binary_word_value_padding a b.length
  have hy : binaryValue y = binaryValue b := binary_word_value_padding b a.length
  cases sub
  · obtain ⟨w,_,hVal,hw⟩ := Machine.runs_addBinary x y hEq
    rw [hx,hy] at hVal
    exact ⟨w,hVal,Machine.runs_compose _ _ _ _ _ (runs_padPair a b) hw⟩
  · obtain ⟨w,_,hVal,hw⟩ := Machine.runs_subtractBinary x y hEq
    rw [hx,hy] at hVal
    exact ⟨w,hVal (h rfl),Machine.runs_compose _ _ _ _ _ (runs_padPair a b) hw⟩

private noncomputable def mergeRat (sub : Bool) : Machine :=
  let a := Machine.keepFrameContext
  let b := Machine.takeFramePayload
  let an := a.compose rationalNumeratorMachine
  let bn := b.compose rationalNumeratorMachine
  let ad := a.compose rationalDenominatorMachine
  let bd := b.compose rationalDenominatorMachine
  let x := (an.pairOutput bd).compose Machine.multiplyBinary
  let y := (bn.pairOutput ad).compose Machine.multiplyBinary
  let numerator := (x.pairOutput y).compose (mergeBinary sub)
  let denominator := (ad.pairOutput bd).compose Machine.multiplyBinary
  (numerator.pairOutput denominator).compose Machine.nonnegativeFraction

private lemma runs_mergeRat (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (sub : Bool) (hs : sub = true → b ≤ a) :
    (mergeRat sub).runs (frameWord (ratWord a) (ratWord b)) (ratWord (if sub then a-b else a+b)) := by
  let input := frameWord (ratWord a) (ratWord b)
  have hA := Machine.runs_keepFrameContext (ratWord a) (ratWord b)
  have hB := Machine.runs_takeFramePayload (ratWord a) (ratWord b)
  have hAn := rational_numerator_machine_computes a []
  have hAd := rational_denominator_machine_computes a []
  have hBn := rational_numerator_machine_computes b []
  have hBd := rational_denominator_machine_computes b []
  simp only [List.append_nil] at hAn hAd hBn hBd
  have haN := Machine.runs_compose _ _ _ _ _ hA hAn
  have haD := Machine.runs_compose _ _ _ _ _ hA hAd
  have hbN := Machine.runs_compose _ _ _ _ _ hB hBn
  have hbD := Machine.runs_compose _ _ _ _ _ hB hBd
  obtain ⟨x,_,hx,hR₁⟩ := Machine.runs_multiplyBinary (rationalNumeratorBits a) (rationalDenominatorBits b)
  obtain ⟨y,_,hy,hR₂⟩ := Machine.runs_multiplyBinary (rationalNumeratorBits b) (rationalDenominatorBits a)
  obtain ⟨den,_,hd,hR₃⟩ := Machine.runs_multiplyBinary (rationalDenominatorBits a) (rationalDenominatorBits b)
  simp only [rationalNumeratorBits,rationalDenominatorBits,binaryValue_encode] at hx hy hd
  have hLe (h : sub = true) : binaryValue y ≤ binaryValue x := by
    rw [hy,hx]
    exact_mod_cast (show (b.num.natAbs : ℤ) * (a.den : ℤ) ≤ (a.num.natAbs : ℤ) * (b.den : ℤ) from by
      simpa only [Int.natAbs_of_nonneg (Rat.num_nonneg.mpr ha),Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hb)]
        using ((Rat.le_iff b a).mp (hs h)))
  obtain ⟨num,hn,hR⟩ := runs_mergeBinary sub x y hLe
  have hNum := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ haN hbD) hR₁)
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hbN haD) hR₂)) hR
  have hDen := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ haD hbD) hR₃
  have hReduced := Machine.runs_nonnegativeFraction num den (hd.symm ▸ Nat.mul_pos a.pos b.pos)
  have hEq : mkRat ((binaryValue num) : ℤ) (binaryValue den) = (if sub then a-b else a+b) := by
    have hX : (binaryValue x : ℤ) = a.num * b.den := by
      rw [hx,Int.natCast_mul,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr ha)]
    have hY : (binaryValue y : ℤ) = b.num * a.den := by
      rw [hy,Int.natCast_mul,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hb)]
    cases sub
    · simp only [Bool.false_eq_true,ite_false] at hn ⊢
      rw [hn,hd,Int.natCast_add,hX,hY,Rat.add_def']
    · simp only [ite_true] at hn ⊢
      rw [hn,hd,Int.natCast_sub (hLe rfl),hX,hY,Rat.sub_def']
  rw [hEq] at hReduced
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hNum hDen) hReduced

noncomputable def Machine.addNonnegativeRat : Machine := mergeRat false

theorem Machine.runs_addNonnegativeRat (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Machine.addNonnegativeRat.runs (frameWord (ratWord a) (ratWord b)) (ratWord (a+b)) :=
  runs_mergeRat a b ha hb false (by simp)

noncomputable def Machine.subtractNonnegativeRat : Machine := mergeRat true

theorem Machine.runs_subtractNonnegativeRat (a b : ℚ) (hb : 0 ≤ b) (h : b ≤ a) :
    Machine.subtractNonnegativeRat.runs (frameWord (ratWord a) (ratWord b)) (ratWord (a-b)) :=
  runs_mergeRat a b (hb.trans h) hb true (fun _ => h)

end BoundedWeights
