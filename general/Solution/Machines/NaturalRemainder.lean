module

public import Solution.Machines.QueryFields
import all Solution.Optimization.ExactLP.Slack.BinaryDivMod
import Solution.Optimization.ExactLPBridge
import Solution.Machines.BinaryCanonical
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Compute the remainder of two length-prefixed binary naturals. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

private def unframeNatDigits : Machine := Machine.dropUnaryPrefix

private theorem runs_unframeNatDigits (n : ℕ) : unframeNatDigits.runs (natWord n) (Computability.encodeNat n) := by
  simpa only [unframeNatDigits,natWord,List.append_assoc,List.singleton_append] using Machine.runs_dropUnaryPrefix (Computability.encodeNat n).length (Computability.encodeNat n)

def Machine.naturalRemainder : Machine :=
  let left := Machine.keepFrameContext.compose unframeNatDigits
  let right := Machine.takeFramePayload.compose unframeNatDigits
  (left.pairOutput right).compose ((ExactLP.binaryDivModMachine.toMachine.compose Machine.takeFramePayload).compose (Machine.canonicalBinary.compose Machine.frameEntry))

theorem Machine.runs_naturalRemainder (a b : ℕ) (hb : 0 < b) :
    Machine.naturalRemainder.runs (frameWord (natWord a) (natWord b)) (natWord (a%b)) := by
  have h := ExactLP.binary_div_mod_machine_computes (Computability.encodeNat a) (Computability.encodeNat b)
    (by simpa only [ExactLP.binary_word_value_encode] using hb)
  have hDiv := ExactLP.binaryDivModMachine.runs_toMachine h
  simp only [ExactLP.binary_word_value_encode,ExactLP.slackContextWord,frameWord] at hDiv
  have left := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (natWord a) (natWord b)) (runs_unframeNatDigits a)
  have right := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (natWord a) (natWord b)) (runs_unframeNatDigits b)
  have hRem := Machine.runs_compose _ _ _ _ _ hDiv
    (Machine.runs_takeFramePayload (Computability.encodeNat (a/b)) (Computability.encodeNat (a%b)))
  have hn := Machine.runs_frameBinaryNat (Computability.encodeNat (a%b))
  simp only [binaryValue_encode] at hn
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ left right)
    (Machine.runs_compose _ _ _ _ _ hRem hn)

end WeightedECSS
