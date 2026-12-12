module

public import Solution.Machines.Framing
public import Solution.Machines.BinaryValues
import Solution.Machines.BinaryGcd
import Solution.Machines.BinaryMultiplication
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.RationalComparison

/-! Reduce a quotient of nonnegative binary naturals and operate on encoded prices. -/

public section
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def printNonnegativeRat : Machine :=
  let sign := Machine.mapWord (fun _ => []) [false]
  let num := Machine.keepFrameContext.compose Machine.frameEntry
  let den := Machine.takeFramePayload.compose Machine.frameEntry
  sign.concatOutput (num.concatOutput den)

private lemma runs_printNonnegativeRat (q : ℚ) (hq : 0 ≤ q) :
    printNonnegativeRat.runs (frameWord (rationalNumeratorBits q) (rationalDenominatorBits q)) (ratWord q) := by
  let a := rationalNumeratorBits q
  let b := rationalDenominatorBits q
  let input := frameWord a b
  have hFrame (n : ℕ) : Machine.frameEntry.runs (Computability.encodeNat n) (natWord n) := by
    simpa only [frameWord,natWord,List.append_assoc,List.singleton_append,List.append_nil] using
      Machine.runs_frameEntry (Computability.encodeNat n)
  have ha := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext a b) (hFrame q.num.natAbs)
  have hb := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload a b) (hFrame q.den)
  have hs := Machine.runs_mapWord (fun _ => []) [false] input
  have hf : input.flatMap (fun _ => ([] : Word)) = [] := List.flatMap_eq_nil_iff.mpr (by simp)
  rw [hf,List.nil_append] at hs
  have h := Machine.runs_concatOutput _ _ input _ _ hs (Machine.runs_concatOutput _ _ input _ _ ha hb)
  simpa only [printNonnegativeRat,input,a,b,ratWord,decide_eq_false (not_lt_of_ge hq),List.append_assoc] using h

private noncomputable def reducedRatBits : Machine :=
  let gcd := Machine.gcdBinary
  let newNum := (Machine.keepFrameContext.pairOutput gcd).compose (Machine.divideBinary.compose Machine.keepFrameContext)
  let newDen := (Machine.takeFramePayload.pairOutput gcd).compose (Machine.divideBinary.compose Machine.keepFrameContext)
  newNum.pairOutput newDen

noncomputable def Machine.nonnegativeFraction : Machine := reducedRatBits.compose printNonnegativeRat

theorem Machine.runs_nonnegativeFraction (a b : Word) (h : 0 < binaryValue b) :
    Machine.nonnegativeFraction.runs (frameWord a b) (ratWord (mkRat (binaryValue a) (binaryValue b))) := by
  let u := binaryValue a
  let v := binaryValue b
  let g := u.gcd v
  let q := mkRat ((u : ℤ)) v
  let input := frameWord a b
  have hg := Machine.runs_gcdBinary a b
  have hpos : 0 < g := Nat.gcd_pos_of_pos_right _ h
  have hpos' : 0 < binaryValue (Computability.encodeNat g) := by rwa [binaryValue_encode]
  have hA := Machine.runs_divideBinary a (Computability.encodeNat g) hpos'
  rw [binaryValue_encode] at hA
  have hB := Machine.runs_divideBinary b (Computability.encodeNat g) hpos'
  rw [binaryValue_encode] at hB
  have hQ₁ := Machine.runs_compose _ _ _ _ _ hA
    (Machine.runs_keepFrameContext (Computability.encodeNat (u/g)) (Computability.encodeNat (u%g)))
  have hQ₂ := Machine.runs_compose _ _ _ _ _ hB
    (Machine.runs_keepFrameContext (Computability.encodeNat (v/g)) (Computability.encodeNat (v%g)))
  have hLeft := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ (Machine.runs_keepFrameContext a b) hg) hQ₁
  have hRight := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ (Machine.runs_takeFramePayload a b) hg) hQ₂
  have hv : 0 < v := h
  have hNum : q.num = ((u/g : ℕ) : ℤ) := by
    simp only [q,Rat.num_mkRat,ite_eq_right hv.ne',Int.natAbs_natCast, Nat.gcd_comm v u, g,Int.ofNat_ediv_ofNat]
  have hDen : q.den = v/g := by
    simp only [q,Rat.den_mkRat,ite_eq_right hv.ne',Int.natAbs_natCast,Nat.gcd_comm v u,g]
  have hNonneg : 0 ≤ q := Rat.num_nonneg.mp (by rw [hNum]; exact Int.natCast_nonneg _)
  have hm := runs_printNonnegativeRat q hNonneg
  simp only [rationalNumeratorBits,hNum,Int.natAbs_natCast,rationalDenominatorBits,hDen] at hm
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hLeft hRight) hm

/-- Multiply two nonnegative rational prices and emit the reduced rational word. -/
noncomputable def Machine.multiplyNonnegativeRat : Machine :=
  let ap := Machine.keepFrameContext
  let bp := Machine.takeFramePayload
  let aNum := ap.compose rationalNumeratorMachine
  let bNum := bp.compose rationalNumeratorMachine
  let aDen := ap.compose rationalDenominatorMachine
  let bDen := bp.compose rationalDenominatorMachine
  let num := (aNum.pairOutput bNum).compose Machine.multiplyBinary
  let den := (aDen.pairOutput bDen).compose Machine.multiplyBinary
  (num.pairOutput den).compose Machine.nonnegativeFraction

theorem Machine.runs_multiplyNonnegativeRat (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Machine.multiplyNonnegativeRat.runs (frameWord (ratWord a) (ratWord b)) (ratWord (a*b)) := by
  let input := frameWord (ratWord a) (ratWord b)
  have hp := Machine.runs_keepFrameContext (ratWord a) (ratWord b)
  have hq := Machine.runs_takeFramePayload (ratWord a) (ratWord b)
  have hAn := rational_numerator_machine_computes a []
  have hAd := rational_denominator_machine_computes a []
  have hBn := rational_numerator_machine_computes b []
  have hBd := rational_denominator_machine_computes b []
  simp only [List.append_nil] at hAn hAd hBn hBd
  have hNumInput := Machine.runs_pairOutput _ _ input _ _
    (Machine.runs_compose _ _ _ _ _ hp hAn) (Machine.runs_compose _ _ _ _ _ hq hBn)
  have hDenInput := Machine.runs_pairOutput _ _ input _ _
    (Machine.runs_compose _ _ _ _ _ hp hAd) (Machine.runs_compose _ _ _ _ _ hq hBd)
  obtain ⟨num,_,hNum,hNumRun⟩ := Machine.runs_multiplyBinary (rationalNumeratorBits a) (rationalNumeratorBits b)
  obtain ⟨den,_,hDen,hDenRun⟩ := Machine.runs_multiplyBinary (rationalDenominatorBits a) (rationalDenominatorBits b)
  simp only [rationalNumeratorBits,rationalDenominatorBits,binaryValue_encode] at hNum hDen
  have hpos : 0 < binaryValue den := hDen.symm ▸ Nat.mul_pos a.pos b.pos
  have h := Machine.runs_nonnegativeFraction num den hpos
  have hVal : mkRat (((binaryValue num) : ℤ)) (binaryValue den) = a*b := by
    rw [hNum,hDen,Rat.mul_def',Int.natCast_mul,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr ha),
      Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hb)]
  rw [hVal] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _
    (Machine.runs_compose _ _ _ _ _ hNumInput hNumRun) (Machine.runs_compose _ _ _ _ _ hDenInput hDenRun)) h

/-- Invert a positive rational with no additional reduction. -/
noncomputable def Machine.positiveReciprocal : Machine :=
  (rationalDenominatorMachine.pairOutput rationalNumeratorMachine).compose printNonnegativeRat

theorem Machine.runs_positiveReciprocal (a : ℚ) (ha : 0 < a) :
    Machine.positiveReciprocal.runs (ratWord a) (ratWord a⁻¹) := by
  have hNum := rational_numerator_machine_computes a []
  have hDen := rational_denominator_machine_computes a []
  simp only [List.append_nil] at hNum hDen
  have hp := Machine.runs_pairOutput _ _ _ _ _ hDen hNum
  have h := runs_printNonnegativeRat a⁻¹ (inv_nonneg.mpr ha.le)
  have ha' : 0 < a.num := lt_of_not_ge (fun h => (not_le_of_gt ha) (Rat.num_nonpos.mp h))
  simp only [rationalNumeratorBits,rationalDenominatorBits,Rat.num_inv,Rat.den_inv,ha'.ne',ite_false,
    Int.sign_eq_one_iff_pos.mpr ha',one_mul,Int.natAbs_natCast] at h
  exact Machine.runs_compose _ _ _ _ _ hp h

end BoundedWeights
