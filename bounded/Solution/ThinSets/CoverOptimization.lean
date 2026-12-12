module

public import Solution.ThinSets.OptimizerInput
public import Solution.Optimization.DyadicMachine
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordTransforms

/-! Turn a minimum-weight priced-cover query into an exact thin-ratio search. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

namespace ThinInput

@[expose] def costWord (a : ThinInput) (q : ℚ) (C W : Finset (Edges a.G)) : Word :=
  frameWord (ratWord (a.G.coverValue a.T q C W)) (ratWord (a.G.ratio a.T a.U C) ++ familyWord C)

@[expose] def Optimizes (M : Machine) (b : ℕ) : Prop :=
  ∀ (a : ThinInput) (q : ℚ), ∃ C W : Finset (Edges a.G),
    a.G.pricedCover a.T b a.U C W ∧
    (∀ D Z, a.G.pricedCover a.T b a.U D Z → a.G.coverValue a.T q C W ≤ a.G.coverValue a.T q D Z) ∧
    M.runs (frameWord (ratWord q) a.word) (a.costWord q C W)

private noncomputable def queryBelow (M : Machine) : Machine :=
  M.compose (Machine.keepFrameContext.compose Machine.firstBit)

private theorem runs_queryBelow (M : Machine) {b : ℕ} (hM : Optimizes M b) (hb : 1 ≤ b)
    (a : ThinInput) (q : ℚ) :
    (queryBelow M).runs (frameWord (ratWord q) a.word) [decide (a.G.h a.T b a.U < q)] := by
  obtain ⟨C,W,hCover,hMin,hRun⟩ := hM a q
  let val := a.G.coverValue a.T q C W
  have hCut : (val < 0) ↔ a.G.h a.T b a.U < q := by
    rw [← a.G.exists_negative_cover_iff a.reference hb]
    exact ⟨fun hh => ⟨C,W,hCover,hh⟩,fun ⟨D,Z,hz,hneg⟩ => (hMin D Z hz).trans_lt hneg⟩
  have hSign : Machine.firstBit.runs (ratWord val) [decide (a.G.h a.T b a.U < q)] := by
    simpa only [ratWord,List.singleton_append,List.cons_append,List.nil_append,hCut] using
      Machine.runs_firstBit (decide (val < 0)) (natWord val.num.natAbs ++ natWord val.den)
  exact Machine.runs_compose _ _ _ _ _ hRun (Machine.runs_compose _ _ _ _ _
    (Machine.runs_keepFrameContext (ratWord val) _) hSign)

def thresholdSteps (a : ThinInput) : ℕ := (graphWord a.G).length * 6 + 2

private noncomputable def thresholdPrep : WordQuery word (fun a => frameWord (List.replicate (thresholdSteps a) true) a.word) :=
  (inputGraph.mapOutput (Machine.unaryLengthAffine 6 2) (fun a => Machine.runs_unaryLengthAffine 6 2 (graphWord a.G))).pair
    (WordQuery.id word)

set_option maxHeartbeats 800000 in
theorem thresholdNear (a : ThinInput) (b : ℕ) (hb : 1 ≤ b) :
    let x := a.G.h a.T b a.U
    let q := (DyadicInterval.search x (thresholdSteps a)).upper
    0 < x ∧ x ≤ 1 ∧ x < q ∧ q ≤ x + 1/((2:ℚ)^(3*(graphWord a.G).length))^2 := by
  let x := a.G.h a.T b a.U
  obtain ⟨_,_,_,hx,hx'⟩ := Graph.h_attained a.G a.reference hb
  have hNear := DyadicInterval.search_upper x ⟨hx.le,hx'.trans_lt (by norm_num)⟩ (thresholdSteps a)
  let n := (graphWord a.G).length
  have hGap : 2 / (2:ℚ)^(n*6+2) ≤ 1/((2:ℚ)^(3*n))^2 := by
    rw [← pow_mul,pow_add,show 3*n*2 = n*6 by omega]
    have hp : 0 < (2:ℚ)^(n*6) := by positivity
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    norm_num
    linarith only [hp]
  exact ⟨hx,hx',hNear.1,hNear.2.trans (add_le_add_right hGap x)⟩

noncomputable def ratioMachine (M : Machine) : Machine :=
  thresholdPrep.machine.compose ((Machine.dyadicSearch (queryBelow M)).compose (M.compose Machine.takeFramePayload))

attribute [local irreducible] Graph.h

set_option maxHeartbeats 2000000 in
theorem runs_ratioMachine (M : Machine) {b : ℕ} (hM : Optimizes M b) (hb : 1 ≤ b) (a : ThinInput) :
    ∃ C, a.G.eligible a.T b a.U C ∧ a.G.ratio a.T a.U C = a.G.h a.T b a.U ∧
      0 < a.G.h a.T b a.U ∧ a.G.h a.T b a.U ≤ 1 ∧
      (ratioMachine M).runs a.word (ratWord (a.G.h a.T b a.U) ++ familyWord C) := by
  let x := a.G.h a.T b a.U
  let q := (DyadicInterval.search x (thresholdSteps a)).upper
  have hNear := a.thresholdNear b hb
  have hSearch := Machine.runs_dyadicSearch (queryBelow M) a.word x (thresholdSteps a)
    (runs_queryBelow M hM hb a)
  obtain ⟨C,W,hCover,hMin,hRun⟩ := hM a q
  obtain ⟨D,Z,hOther,hNegative⟩ := (a.G.exists_negative_cover_iff a.reference hb q).mpr hNear.2.2.1
  have hVal := (hMin D Z hOther).trans_lt hNegative
  obtain ⟨hEligible,hRatio⟩ := a.G.near_threshold_attains a.reference hb hCover hVal hNear.2.2.2
  have hFinish := Machine.runs_takeFramePayload (ratWord (a.G.coverValue a.T q C W))
    (ratWord (a.G.ratio a.T a.U C) ++ familyWord C)
  change Machine.takeFramePayload.runs (a.costWord q C W) _ at hFinish
  have hFinal : Machine.takeFramePayload.runs (a.costWord q C W) (ratWord x ++ familyWord C) := by
    simpa only [hRatio,x] using hFinish
  exact ⟨C,hEligible,hRatio,hNear.1,hNear.2.1,Machine.runs_compose _ _ _ _ _ (thresholdPrep.runs a)
    (Machine.runs_compose _ _ _ _ _ hSearch (Machine.runs_compose _ _ _ _ _ hRun hFinal))⟩

end ThinInput
end BoundedWeights
