module

public import Solution.Ascending.NearMST
public import Solution.Rounding.AmplifiedTolerance
import Solution.Exchanges.SingleGuideReduction
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Combine the initial rounding and repricing with the near-MST oracle
on the same guide point. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

private def roundingAt (R near : Machine) : Machine :=
  let payload := R.compose Machine.dropBit
  let second := payload.compose Machine.firstBit
  let price := payload.compose Machine.dropBit
  let buy := (Machine.identityWord.concatOutput price).compose near
  (R.compose Machine.firstBit).chooseQuery (second.chooseQuery buy R) R

theorem search_rounding_oracle (assembly : Machine) (ha : assembles assembly qGrid largeL) :
    ∃ M : Machine, ∀ (G : Graph) (g : Guide G),
      let x := realPoint g
      let input := graphWord G ++ guideWord g
      G.context x →
        (∃ H, M.runs input (false :: setWord H) ∧ G.feasible H ∧
          (G.price H : ℝ) ≤ (2 - (epsilon searchTolerance : ℝ))*G.z x) ∨
        ∃ w, M.runs input (true :: w) ∧ G.separatesDiamond assembly x w := by
  obtain ⟨R,hR⟩ := repricing searchTolerance searchTolerance_pos searchTolerance_le
  obtain ⟨N,hN⟩ := near_mst assembly ha
  refine ⟨roundingAt R N,fun G g h => ?_⟩
  let x := realPoint g
  let w := graphWord G ++ guideWord g
  rcases hR G g h with ⟨H,hRun,hH,hCost⟩ | ⟨v,hRun,hV⟩ | ⟨d,hRun,hd,hMST,hCost⟩
  · have hFirst := Machine.runs_compose _ _ _ _ _ hRun (Machine.runs_firstBit false (setWord H))
    exact Or.inl ⟨H,Machine.runs_chooseQuery _ _ _ hFirst (fun h => by contradiction) (fun _ => hRun),hH,hCost⟩
  · have hFirst := Machine.runs_compose _ _ _ _ _ hRun (Machine.runs_firstBit true (false :: v))
    have hPayload := Machine.runs_compose _ _ _ _ _ hRun (Machine.runs_dropBit true (false :: v))
    have hSecond := Machine.runs_compose _ _ _ _ _ hPayload (Machine.runs_firstBit false v)
    refine Or.inr ⟨false :: v,Machine.runs_chooseQuery _ _ _ hFirst (fun _ => ?_) (fun he => by contradiction),
      Or.inl ⟨v,rfl,G.thinViolation_of_search hV⟩⟩
    exact Machine.runs_chooseQuery _ _ _ hSecond (fun he => by contradiction) (fun _ => hRun)
  · have hFirst := Machine.runs_compose _ _ _ _ _ hRun (Machine.runs_firstBit true (true :: guideWord d))
    have hPayload := Machine.runs_compose _ _ _ _ _ hRun (Machine.runs_dropBit true (true :: guideWord d))
    have hSecond := Machine.runs_compose _ _ _ _ _ hPayload (Machine.runs_firstBit true (guideWord d))
    have hPrice := Machine.runs_compose _ _ _ _ _ hPayload (Machine.runs_dropBit true (guideWord d))
    have hInput := Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_identityWord w) hPrice
    have emit (v : Word) (hv : N.runs (w ++ guideWord d) v) : (roundingAt R N).runs w v :=
      Machine.runs_chooseQuery _ _ _ hFirst (fun _ =>
        Machine.runs_chooseQuery _ _ _ hSecond
          (fun _ => Machine.runs_compose _ _ _ _ _ hInput hv) (fun he => by contradiction))
        (fun he => by contradiction)
    rcases hN G g d h.1 h.2.1 h.2.2.1 h.2.2.2.1 hd with ⟨v,hNear,hV⟩ | ⟨H,hNear,hH,hBudget⟩
    · exact Or.inr ⟨v,emit _ hNear,hV⟩
    · have hCost' := (Rat.cast_le (K := ℝ)).mpr (G.price_le_admissible_cost hd H)
      exact Or.inl ⟨H,emit _ hNear,hH,
        repriced_search_bound h.2.2.2.2.le hCost hMST.le (hCost'.trans hBudget)⟩

theorem rounding_oracle (assembly : Machine) (ha : assembles assembly qGrid largeL) :
    ∃ M : Machine, ∀ (G : Graph) (g : Guide G),
      let x := realPoint g
      let input := graphWord G ++ guideWord g
      G.context x →
        (∃ H, M.runs input (false :: setWord H) ∧ G.feasible H ∧
          (G.price H : ℝ) ≤ (2 - (epsilon kappa : ℝ))*G.z x) ∨
        ∃ w, M.runs input (true :: w) ∧ G.separatesDiamond assembly x w := by
  obtain ⟨M,hM⟩ := search_rounding_oracle assembly ha
  refine ⟨M,fun G g h => ?_⟩
  rcases hM G g h with ⟨H,hRun,hF,hCost⟩ | he
  · have hε : (epsilon kappa : ℝ) ≤ (epsilon searchTolerance : ℝ) := Rat.cast_le.mpr epsilon_search_gt.le
    exact Or.inl ⟨H,hRun,hF,hCost.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hε _) h.2.2.2.2.le)⟩
  · exact Or.inr he

end WeightedECSS
