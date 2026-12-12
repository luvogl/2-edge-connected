module

public import Solution.Optimization.ExactLP.Slack.EllipsoidCenterUpdate
public import Solution.Optimization.ExactLP.Slack.EllipsoidShapeUpdate
import all Solution.Optimization.ExactLP.Slack.EllipsoidCenterUpdate
import all Solution.Optimization.ExactLP.Slack.EllipsoidShapeUpdate
import Solution.Optimization.ExactLP.Imports

/-! # Computing a complete fixed-width ellipsoid update for a nonzero cut -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open scoped Matrix

private def ellipsoidCutUpdateInputWord (n : ℕ) (state : Word) (inflation : BinaryRationalWord) (normal : Word) : Word :=
  slackContextWord (unaryNatWord n) (slackContextWord state (slackContextWord inflation.wire normal))

private noncomputable def ellipsoidCutUpdateDirectionMachine : PolyMachine :=
  let count := keepFrameContextMachine
  let payload := takeFramePayloadMachine
  let state := composePolyMachines payload keepFrameContextMachine
  let cut := composePolyMachines payload takeFramePayloadMachine
  let inflation := composePolyMachines cut keepFrameContextMachine
  let normal := composePolyMachines cut takeFramePayloadMachine
  let vectorInput := pairOutputMachine count (pairOutputMachine state normal)
  let direction := composePolyMachines vectorInput ellipsoidCutDirectionMachine
  pairOutputMachine count (pairOutputMachine state (pairOutputMachine inflation direction))

private theorem ellipsoid_cut_update_direction_machine_computes {n outer step grid steps : ℕ}
    {s : RationalEllipsoidState n} (h : EllipsoidWireBounds s outer step grid) (hj : step ≤ steps)
    (inflation : BinaryRationalWord) (normal : Fin n → BinaryRationalWord) (hNormal : ∀ j, (normal j).valid) :
    let width := ellipsoidSlotWidth grid outer steps
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    let g := fun i => (normal i).value
    ∃ (v : Fin n → BinaryRationalWord) (d : BinaryRationalWord), (∀ j, (v j).valid) ∧ d.valid ∧
      (fun j => (v j).value) = s.shape *ᵥ g ∧ d.value = g ⬝ᵥ (s.shape *ᵥ g) ∧
      ellipsoidCutUpdateDirectionMachine.computes (ellipsoidCutUpdateInputWord n state inflation (binaryRationalVectorWire normal))
        (slackContextWord (unaryNatWord n) (slackContextWord state
          (slackContextWord inflation.wire (slackContextWord (binaryRationalVectorWire v) d.wire)))) := by
  let width := ellipsoidSlotWidth grid outer steps
  let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
  let encodedNormal := binaryRationalVectorWire normal
  let cut := slackContextWord inflation.wire encodedNormal
  let payload := slackContextWord state cut
  have hCount := keep_frame_context_machine_computes (unaryNatWord n) payload
  have hPayload := take_frame_payload_computes (unaryNatWord n) payload
  have hState := compose_poly_machines_computes _ _ _ _ _ hPayload (keep_frame_context_machine_computes state cut)
  have hCut := compose_poly_machines_computes _ _ _ _ _ hPayload (take_frame_payload_computes state cut)
  have hInflation := compose_poly_machines_computes _ _ _ _ _ hCut
    (keep_frame_context_machine_computes inflation.wire encodedNormal)
  have hNormalRun := compose_poly_machines_computes _ _ _ _ _ hCut
    (take_frame_payload_computes inflation.wire encodedNormal)
  obtain ⟨v, d, hV, hD, hVVal, hDVal, hDirection⟩ := ellipsoid_cut_direction_machine_computes h hj normal hNormal
  have hRun := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hCount (pair_output_machine_computes _ _ _ _ _ hState hNormalRun)) hDirection
  exact ⟨v, d, hV, hD, hVVal, hDVal, pair_output_machine_computes _ _ _ _ _ hCount
    (pair_output_machine_computes _ _ _ _ _ hState (pair_output_machine_computes _ _ _ _ _ hInflation hRun))⟩

private noncomputable def ellipsoidCutUpdateFromDirectionMachine : PolyMachine :=
  let count := keepFrameContextMachine
  let payload := takeFramePayloadMachine
  let state := composePolyMachines payload keepFrameContextMachine
  let cut := composePolyMachines payload takeFramePayloadMachine
  let inflation := composePolyMachines cut keepFrameContextMachine
  let direction := composePolyMachines cut takeFramePayloadMachine
  let vector := composePolyMachines direction keepFrameContextMachine
  let quadratic := composePolyMachines direction takeFramePayloadMachine
  let nextCount := unarySumMachine count (mapWordMachine (fun _ => []) (unaryNatWord 1))
  let divisor := composePolyMachines nextCount unaryNatToBinaryRationalMachine
  let centerInput := pairOutputMachine count (pairOutputMachine state (pairOutputMachine vector (pairOutputMachine divisor quadratic)))
  let center := composePolyMachines centerInput ellipsoidCenterUpdateMachine
  let factors := composePolyMachines (pairOutputMachine count (pairOutputMachine inflation quadratic)) ellipsoidShapeFactorsMachine
  let shapeInput := pairOutputMachine count (pairOutputMachine state (pairOutputMachine vector factors))
  let shape := composePolyMachines shapeInput ellipsoidShapeUpdateMachine
  composePolyMachines (concatenateOutputsMachine center shape) (addWordPrefixMachine [false, false])

private theorem ellipsoid_cut_update_from_direction_machine_computes {n outer step steps : ℕ}
    {s : RationalEllipsoidState n} (h : EllipsoidWireBounds s outer step (ellipsoidGridExponent n steps)) (hj : step + 1 ≤ steps)
    (hn : 2 ≤ n) (g : Fin n → ℚ) (hg : g ≠ 0)
    (inflation : BinaryRationalWord) (hInflation : inflation.valid) (hEta : inflation.value = ellipsoidInflation n)
    (v : Fin n → BinaryRationalWord) (d : BinaryRationalWord) (hv : ∀ j, (v j).valid) (hd : d.valid)
    (hV : (fun j => (v j).value) = s.shape *ᵥ g) (hD : d.value = g ⬝ᵥ (s.shape *ᵥ g)) :
    let grid := ellipsoidGridExponent n steps
    let width := ellipsoidSlotWidth grid outer steps
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    let updated : RationalEllipsoidState n :=
      ⟨dyadicCutCenter grid s.center s.shape g, dyadicRoundedCutShape grid (ellipsoidInflation n) s.shape g, none⟩
    ellipsoidCutUpdateFromDirectionMachine.computes
      (slackContextWord (unaryNatWord n) (slackContextWord state
        (slackContextWord inflation.wire (slackContextWord (binaryRationalVectorWire v) d.wire))))
      (rationalEllipsoidStateWord grid width updated) := by
  let grid := ellipsoidGridExponent n steps
  let width := ellipsoidSlotWidth grid outer steps
  let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
  let vector := binaryRationalVectorWire v
  let direction := slackContextWord vector d.wire
  let cut := slackContextWord inflation.wire direction
  let payload := slackContextWord state cut
  let input := slackContextWord (unaryNatWord n) payload
  let divisor := binaryRationalWordOfRat ((n + 1 : ℕ) : ℚ)
  have hDivisor : divisor.valid := binary_rational_word_of_rat_valid _
  have hDivisorVal : divisor.value = (n : ℚ) + 1 := by
    simp only [divisor, binary_rational_word_of_rat_value, Nat.cast_add, Nat.cast_one]
  have hjPrev : step ≤ steps := (Nat.le_succ _).trans hj
  have hNext := h.cut_succ hn hjPrev g hg
  have hCount := keep_frame_context_machine_computes (unaryNatWord n) payload
  have hPayload := take_frame_payload_computes (unaryNatWord n) payload
  have hState := compose_poly_machines_computes _ _ _ _ _ hPayload (keep_frame_context_machine_computes state cut)
  have hCut := compose_poly_machines_computes _ _ _ _ _ hPayload (take_frame_payload_computes state cut)
  have hInflationRun := compose_poly_machines_computes _ _ _ _ _ hCut (keep_frame_context_machine_computes inflation.wire direction)
  have hDirection := compose_poly_machines_computes _ _ _ _ _ hCut (take_frame_payload_computes inflation.wire direction)
  have hVector := compose_poly_machines_computes _ _ _ _ _ hDirection (keep_frame_context_machine_computes vector d.wire)
  have hQuadratic := compose_poly_machines_computes _ _ _ _ _ hDirection (take_frame_payload_computes vector d.wire)
  have hNextCount := unary_sum_machine_computes hCount (constant_word_machine_computes input (unaryNatWord 1))
  have hDivisorRun := compose_poly_machines_computes _ _ _ _ _ hNextCount (unary_nat_to_binary_rational_machine_computes (n + 1))
  have hCenterInput := pair_output_machine_computes _ _ _ _ _ hCount (pair_output_machine_computes _ _ _ _ _ hState
    (pair_output_machine_computes _ _ _ _ _ hVector (pair_output_machine_computes _ _ _ _ _ hDivisorRun hQuadratic)))
  have hCenter := compose_poly_machines_computes _ _ _ _ _ hCenterInput
    (ellipsoid_center_update_machine_computes h hjPrev g hg v divisor d hv hDivisor hd hV hDivisorVal hD
      (fun i => ellipsoid_wire_center_slot_fits hNext hj i))
  have hdPos : 0 < d.value := by rw [hD]; exact ellipsoid_cut_quadratic_pos h g hg
  obtain ⟨projection, scale, hProjection, hScale, hProjectionVal, hScaleVal, hFactors⟩ :=
    ellipsoid_shape_factors_machine_computes n hn inflation d hInflation hd hdPos.ne'
  rw [hD] at hProjectionVal
  rw [hEta] at hScaleVal
  have hCoefficients := compose_poly_machines_computes _ _ _ _ _ (pair_output_machine_computes _ _ _ _ _ hCount
    (pair_output_machine_computes _ _ _ _ _ hInflationRun hQuadratic)) hFactors
  have hShapeInput := pair_output_machine_computes _ _ _ _ _ hCount (pair_output_machine_computes _ _ _ _ _ hState
    (pair_output_machine_computes _ _ _ _ _ hVector hCoefficients))
  have hShape := compose_poly_machines_computes _ _ _ _ _ hShapeInput
    (ellipsoid_shape_update_machine_computes h hjPrev g (ellipsoidInflation n) v projection scale hv hProjection hScale
      hV hProjectionVal hScaleVal (fun i j => ellipsoid_wire_shape_slot_fits hNext hj i j))
  let center := (List.finRange n).flatMap (fun i =>
    ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (dyadicCutCenter grid s.center s.shape g i)))
  let shape := (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
    ellipsoidFixedIntWord width (scaledEllipsoidInteger grid (dyadicRoundedCutShape grid (ellipsoidInflation n) s.shape g i j))))
  have hOut := compose_poly_machines_computes _ _ _ _ _ (concatenate_outputs_machine_computes hCenter hShape)
    (add_word_prefix_machine_computes [false, false] (center ++ shape))
  have hWire : [false, false] ++ (center ++ shape) = rationalEllipsoidStateWord grid width
      (⟨dyadicCutCenter grid s.center s.shape g, dyadicRoundedCutShape grid (ellipsoidInflation n) s.shape g, none⟩ :
        RationalEllipsoidState n) := by
    simp only [rationalEllipsoidStateWord, Option.isSome_none, Option.getD_none, List.append_assoc, center, shape]
  rwa [hWire] at hOut

private noncomputable def ellipsoidCutUpdateMachine : PolyMachine :=
  composePolyMachines ellipsoidCutUpdateDirectionMachine ellipsoidCutUpdateFromDirectionMachine

/-- One nonzero rational cut computes the whole successor, including the
fixed-width center and shape regions. -/
private theorem ellipsoid_cut_update_machine_computes {n outer step steps : ℕ}
    {s : RationalEllipsoidState n} (h : EllipsoidWireBounds s outer step (ellipsoidGridExponent n steps)) (hj : step + 1 ≤ steps)
    (hn : 2 ≤ n) (inflation : BinaryRationalWord) (hInflation : inflation.valid) (hEta : inflation.value = ellipsoidInflation n)
    (normal : Fin n → BinaryRationalWord) (hNormal : ∀ j, (normal j).valid) (hg : (fun i => (normal i).value) ≠ 0) :
    let grid := ellipsoidGridExponent n steps
    let width := ellipsoidSlotWidth grid outer steps
    let g := fun i => (normal i).value
    let state := ellipsoidSlotAccessWord grid width (rationalEllipsoidStateWord grid width s)
    let updated : RationalEllipsoidState n :=
      ⟨dyadicCutCenter grid s.center s.shape g, dyadicRoundedCutShape grid (ellipsoidInflation n) s.shape g, none⟩
    ellipsoidCutUpdateMachine.computes (ellipsoidCutUpdateInputWord n state inflation (binaryRationalVectorWire normal))
      (rationalEllipsoidStateWord grid width updated) := by
  let g := fun i => (normal i).value
  obtain ⟨v, d, hv, hd, hV, hD, hDirection⟩ :=
    ellipsoid_cut_update_direction_machine_computes h ((Nat.le_succ _).trans hj) inflation normal hNormal
  have hUpdate := ellipsoid_cut_update_from_direction_machine_computes h hj hn g hg inflation hInflation hEta v d hv hd hV hD
  exact compose_poly_machines_computes _ _ _ _ _ hDirection hUpdate

end BoundedWeights.ExactLP
