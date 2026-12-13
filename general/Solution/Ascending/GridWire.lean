module

public import Solution.Ascending.GridEncodingBounds
public import Solution.Optimization.RationalPowers
import Solution.Machines.BitFolds
import Solution.Machines.BinaryFields
import Solution.Machines.BoundedIndices
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.UnaryLookups
import Solution.Machines.Composition
import Mathlib.Tactic

/-! Read the first upper price and the unary band count from the encoded
grid. Padding supplied by the graph length bounds both unary conversions. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS
open Graph

private noncomputable def unaryNatPrefix : Machine :=
  boundedBinaryIndexMachine.compose Machine.takeUnaryPrefix

private theorem runs_unaryNatPrefix (n : ℕ) (tail : Word) (h : n ≤ tail.length) :
    unaryNatPrefix.runs (natWord n ++ tail) (List.replicate n true) := by
  apply Machine.runs_compose _ _ _ _ _ (Machine.runs_boundedBinaryIndex n tail h)
  simpa only [unaryIndexWord,List.append_assoc,List.singleton_append] using Machine.runs_takeUnaryPrefix n tail

private noncomputable def initialGridPower : Machine :=
  let abs := Machine.dropBit.compose unaryNatPrefix
  Machine.firstBit.chooseQuery (abs.compose (Machine.unaryPowerRat qGrid⁻¹))
    (abs.compose (Machine.unaryPowerRat qGrid))

private theorem runs_initialGridPower (k : ℤ) (tail : Word) (h : k.natAbs ≤ tail.length) :
    initialGridPower.runs (ratWord (k : ℚ) ++ tail) (ratWord (qGrid^k)) := by
  let rest := natWord k.natAbs ++ natWord 1 ++ tail
  let sign := decide ((k : ℚ) < 0)
  have he : ratWord (k : ℚ) ++ tail = sign :: rest := by
    simp only [ratWord,Rat.num_intCast,Rat.den_intCast,List.append_assoc,List.cons_append,List.nil_append,sign,rest]
  rw [he]
  have hlen : k.natAbs ≤ (natWord 1 ++ tail).length := by simp only [List.length_append]; omega
  have hunary := runs_unaryNatPrefix k.natAbs (natWord 1 ++ tail) hlen
  have hu := Machine.runs_compose _ _ _ _ _ (Machine.runs_dropBit sign rest)
    (by simpa only [rest,List.append_assoc] using hunary)
  have hpositive (hp : sign = false) : (qGrid : ℚ)^k = qGrid^k.natAbs := by
    have hk : (0 : ℤ) ≤ k := by
      by_contra! h
      have hh : (k : ℚ) < 0 := by exact_mod_cast h
      simp [sign,hh] at hp
    exact (zpow_natCast qGrid k.natAbs ▸ (congrArg (fun z : ℤ => qGrid^z) (Int.natAbs_of_nonneg hk).symm))
  have hnegative (hp : sign = true) : (qGrid : ℚ)^k = (qGrid⁻¹)^k.natAbs := by
    have hk : k < 0 := by exact_mod_cast (show (k : ℚ) < 0 from of_decide_eq_true hp)
    have heq : -(↑k.natAbs : ℤ) = k := by
      simpa only [Int.natAbs_neg,neg_neg] using congrArg Neg.neg (Int.natAbs_of_nonneg (neg_nonneg.mpr hk.le))
    calc
      _ = qGrid ^ (-(↑k.natAbs : ℤ)) := congrArg (fun z : ℤ => qGrid^z) heq.symm
      _ = _ := by rw [zpow_neg,zpow_natCast,inv_pow]
  apply Machine.runs_chooseQuery _ _ _ (Machine.runs_firstBit sign rest)
  · intro hn
    rw [hnegative hn]
    have hrun := Machine.runs_unaryPowerRat qGrid⁻¹ (List.replicate k.natAbs true)
    rw [List.length_replicate] at hrun
    exact Machine.runs_compose _ _ _ _ _ hu hrun
  · intro hp
    rw [hpositive hp]
    have hrun := Machine.runs_unaryPowerRat qGrid (List.replicate k.natAbs true)
    rw [List.length_replicate] at hrun
    exact Machine.runs_compose _ _ _ _ _ hu hrun

noncomputable def Machine.readGrid : Machine :=
  let drop := Machine.dropRatWord
  let power := drop.compose initialGridPower
  let top := (Machine.readRatWord.pairOutput power).compose Machine.multiplyRat
  let count := (drop.compose drop).compose unaryNatPrefix
  count.pairOutput top

theorem Machine.runs_readGrid (p : Grid) (padding : Word)
    (hfirst : p.first.natAbs ≤ padding.length) (hcount : p.count ≤ padding.length) :
    Machine.readGrid.runs (p.word ++ padding) (frameWord (List.replicate p.count true) (ratWord (p.top 0))) := by
  let tail := natWord p.count ++ padding
  let first := ratWord (p.first : ℚ) ++ tail
  let w := ratWord p.phase ++ first
  have hdrop := Machine.runs_dropRatWord p.phase first
  have hcount' := Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ hdrop (Machine.runs_dropRatWord (p.first : ℚ) tail))
    (runs_unaryNatPrefix p.count padding hcount)
  have hp := Machine.runs_readRatWord p.phase first
  have hlen : p.first.natAbs ≤ tail.length := by simp only [tail,List.length_append]; omega
  have hpow := Machine.runs_compose _ _ _ _ _ hdrop (runs_initialGridPower p.first tail hlen)
  have htop := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hp hpow)
    (Machine.runs_multiplyRat p.phase (qGrid^p.first))
  have hOut : ratWord (p.phase * qGrid^p.first) = ratWord (p.top 0) := by simp [Grid.top]
  rw [hOut] at htop
  simpa only [Machine.readGrid,Grid.word,List.append_assoc,tail,first] using
    Machine.runs_pairOutput _ _ w _ _ hcount' htop

end WeightedECSS
