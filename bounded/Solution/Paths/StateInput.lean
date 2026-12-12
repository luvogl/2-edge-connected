module

public import Solution.Paths.LargeStateLaw
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.PowerOfTwoEncoding
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordTransforms

/-! Read component ranks and prepare the counters for state enumeration. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def stateRankWord (G : Graph) : Word :=
  (List.ofFn fun v : V G => natWord (G.componentRanks (G.comp v)).val).flatten

@[expose] def stateAssignmentInput (G : Graph) (K : ℚ) : Word :=
  frameWord (natWord G.k) (frameWord (List.replicate (siteDimension K G.k) true)
    (frameWord (List.replicate G.n true) (stateRankWord G)))

private noncomputable def unaryCube : Machine :=
  let sq := (Machine.identityWord.pairOutput Machine.identityWord).compose Machine.repeatWord
  (sq.pairOutput Machine.identityWord).compose Machine.repeatWord

private lemma runs_unaryCube (q : ℕ) :
    unaryCube.runs (List.replicate q true) (List.replicate (q^3) true) := by
  let w := List.replicate q true
  have hId := Machine.runs_identityWord w
  have hs := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hId hId)
    (Machine.runs_multiplyUnary q q)
  have he : q^3 = (q*q)*q := by ring
  rw [he]
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hs hId)
    (Machine.runs_multiplyUnary (q*q) q)

private noncomputable def prepareStates (K : ℚ) : Machine :=
  let blocks := Machine.partitionCount.compose Machine.takeUnaryPrefix
  let power := (blocks.compose (Machine.maxUnary (2*layers K))).compose Machine.unaryCeilingPower
  let seedCount := (power.compose Machine.keepFrameContext).compose unaryCube
  let blockCount := blocks.compose Machine.unaryToNat
  let d := (power.compose Machine.takeFramePayload).compose (Machine.ceilDivideUnary (stateWidth K))
  let vertices := Machine.keepFrameContext.pairOutput Machine.partitionRanks
  seedCount.pairOutput (blockCount.pairOutput (d.pairOutput vertices))

private lemma runs_prepareStates (G : Graph) (K : ℚ) :
    (prepareStates K).runs (partitionInput G.freePartition)
      (frameWord (List.replicate (stateCount K G.k) true) (stateAssignmentInput G K)) := by
  let p := G.freePartition
  let k := List.replicate G.k true
  let width := List.replicate G.n true
  let input := partitionInput p
  let m := max G.k (2*layers K)
  let q := nextPower m
  let s := stateExponent K G.k
  have hBlocks := Machine.runs_partitionCount p
  rw [show p.representatives.card = G.k from G.freePartition_count] at hBlocks
  have hk : (Machine.partitionCount.compose Machine.takeUnaryPrefix).runs input k :=
    Machine.runs_compose _ _ _ _ _ hBlocks (Machine.runs_takeUnaryPrefix G.k [])
  have hMax := Machine.runs_compose _ _ _ _ _ hk (Machine.runs_maxUnary (2*layers K) G.k)
  have hm : 0 < m := (show 0 < 2*layers K by rw [← stateWidth_layers]; positivity).trans_le (le_max_right _ _)
  have hPower := Machine.runs_compose _ _ _ _ _ hMax (Machine.runs_unaryCeilingPower m hm)
  have hSize := Machine.runs_compose _ _ _ _ _ hPower
    (Machine.runs_keepFrameContext (List.replicate q true) (List.replicate s true))
  have hExp := Machine.runs_compose _ _ _ _ _ hPower
    (Machine.runs_takeFramePayload (List.replicate q true) (List.replicate s true))
  have hC := Machine.runs_compose _ _ _ _ _ hSize (runs_unaryCube q)
  have hD := Machine.runs_compose _ _ _ _ _ hExp (Machine.runs_ceilDivideUnary s (stateWidth K) (stateWidth_pos K))
  have hn := Machine.runs_compose _ _ _ _ _ hk (Machine.runs_unaryToNat G.k)
  have hWidth := Machine.runs_keepFrameContext width (wordBatch (partitionRows p))
  have hRanks := Machine.runs_partitionRanks p
  have hWord : (List.ofFn fun v => natWord (p.rank v).val).flatten = stateRankWord G := by
    simp only [stateRankWord,G.componentRanks_apply,p]
  rw [hWord] at hRanks
  exact Machine.runs_pairOutput _ _ input _ _ hC (Machine.runs_pairOutput _ _ input _ _ hn
    (Machine.runs_pairOutput _ _ input _ _ hD (Machine.runs_pairOutput _ _ input _ _ hWidth hRanks)))

noncomputable def Machine.prepareStateList (K : ℚ) : Machine :=
  Machine.readFreePartition.compose (prepareStates K)

theorem Machine.runs_prepareStateList (G : Graph) (K : ℚ) :
    (Machine.prepareStateList K).runs (graphWord G)
      (frameWord (List.replicate (stateCount K G.k) true) (stateAssignmentInput G K)) := by
  have h := Machine.runs_readFreePartition G []
  rw [List.append_nil] at h
  exact Machine.runs_compose _ _ _ _ _ h (runs_prepareStates G K)

end BoundedWeights
