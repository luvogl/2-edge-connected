module

public import Solution.Rounding.GreedyRound
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.FiniteLookup
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Finish by buying the remaining references once their weight reaches the cheap-tree threshold. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS.GreedyRound

private abbrev Request := ℚ × GreedyRound

@[expose] def cheapWord (u : ℚ) (a : GreedyRound) : Word := frameWord (ratWord u) a.word

private def requestWord (x : Request) : Word := cheapWord x.1 x.2

private def thresholdTest : WordQuery requestWord (fun x =>
    [decide ((1+x.1/2)*x.2.rowSpend < x.2.input.G.familyPrice x.2.input.T x.2.input.U)]) :=
  let fields := WordQuery.id requestWord
  let half := fields.left.mulRat (WordQuery.const requestWord (ratWord (1/2)))
  let factor := (WordQuery.const requestWord (ratWord 1)).addRat half
  let threshold := factor.mulRat (fields.right.pipe (spend.reindex Prod.snd))
  let refPrice := fields.right.pipe (referencePrice.reindex Prod.snd)
  (threshold.lessRat refPrice).castOutput fun x => by
    have h : x.1 * (1/2 : ℚ) = x.1/2 := by ring
    simp only [h]

private def buyRemaining : Machine :=
  let args := (table.pair refs).machine
  let H := args.compose ThinInput.buyFamily
  (Machine.constantWord [false]).concatOutput (H.pairOutput (Machine.constantWord []))

def cheapStep (h : ℚ) : Machine :=
  thresholdTest.machine.chooseQuery (Machine.takeFramePayload.compose (runStep h))
    (Machine.takeFramePayload.compose buyRemaining)

theorem runs_cheapStep (h u : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100) (a : GreedyRound) :
    let G := a.input.G
    let T := a.input.T
    let U := a.input.U
    let x := realPoint a.guide
    (¬ G.thinRow h x T U ∧ (cheapStep h).runs (cheapWord u a) [true]) ∨
    (∃ buy, (G.familyPrice T U : ℝ) ≤ cheapThreshold G x u ∧ buysProviders G T U buy ∧
      (cheapStep h).runs (cheapWord u a) (false :: frameWord (setWord (U.image buy)) [])) ∨
    ∃ C buy, cheapThreshold G x u < (G.familyPrice T U : ℝ) ∧ G.thinRow h x T U ∧
      G.eligible T (thinness h) U C ∧ G.ratio T U C = G.h T (thinness h) U ∧ buysProviders G T C buy ∧
      (cheapStep h).runs (cheapWord u a)
        (false :: frameWord (setWord (C.image buy)) (wordBatch (familyMasks (U \ G.drop U C)))) := by
  let G := a.input.G
  let T := a.input.T
  let U := a.input.U
  let x := realPoint a.guide
  let w := cheapWord u a
  have hp := Machine.runs_takeFramePayload (ratWord u) a.word
  have hTest := thresholdTest.runs (u,a)
  change thresholdTest.machine.runs w [decide ((1+u/2)*rowSpend a < G.familyPrice T U)] at hTest
  have he : (((1+u/2)*rowSpend a : ℚ) : ℝ) = cheapThreshold G x u := by
    push_cast
    rw [rowSpend_eq]
    rfl
  by_cases hb : (1+u/2)*rowSpend a < G.familyPrice T U
  · have hb' : cheapThreshold G x u < (G.familyPrice T U : ℝ) := he ▸ Rat.cast_lt.mpr hb
    have hTrue : thresholdTest.machine.runs w [true] := by
      simpa only [decide_eq_true hb] using hTest
    have hwrap {out : Word} (hR : (runStep h).runs a.word out) : (cheapStep h).runs w out :=
      Machine.runs_chooseQuery _ _ _ hTrue (fun _ => Machine.runs_compose _ _ _ _ _ hp hR) (by simp)
    rcases runs_step h hh hh' a with ⟨hn,hR⟩ | ⟨C,buy,hrow,hC,hr,hbuy,hR⟩
    · exact Or.inl ⟨hn,hwrap hR⟩
    · exact Or.inr (Or.inr ⟨C,buy,hb',hrow,hC,hr,hbuy,hwrap hR⟩)
  · have hb' : (G.familyPrice T U : ℝ) ≤ cheapThreshold G x u := he ▸ Rat.cast_le.mpr (le_of_not_gt hb)
    have hFalse : thresholdTest.machine.runs w [false] := by
      simpa only [decide_eq_false hb] using hTest
    have hEdge : Nonempty (E G) := by
      obtain ⟨P,hP⟩ := a.input.reference.1
      obtain ⟨e,_⟩ := (a.input.reference.2.1 P hP).1.1
      exact ⟨e⟩
    obtain ⟨buy,hbuy,hbr⟩ := ThinInput.runs_buyOrderedFamily a.input U
      (fun P hp => (a.input.reference.2.1 P hp).1) hEdge
    have hpurchase := Machine.runs_compose _ _ _ _ _ ((table.pair refs).runs a) hbr
    have hResult := Machine.runs_concatOutput _ _ a.word _ _ (Machine.runs_constantWord _ [false])
      (Machine.runs_pairOutput _ _ a.word _ _ hpurchase (Machine.runs_constantWord _ []))
    exact Or.inr (Or.inl ⟨buy,hb',hbuy,Machine.runs_chooseQuery _ _ _ hFalse (by simp)
      (fun _ => Machine.runs_compose _ _ _ _ _ hp hResult)⟩)

end WeightedECSS.GreedyRound
