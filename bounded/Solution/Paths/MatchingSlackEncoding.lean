module

public import Solution.Paths.MatchingFaceLP
public import Solution.Optimization.VectorArithmetic
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryLookups

/-! Evaluate a stored matching slack by a rational dot product. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def affineRowWord {m : ℕ} (c : ℚ) (coeff : Fin m → ℚ) : Word :=
  ratWord c ++ vectorWord coeff

@[expose] def slackQueryWord {m : ℕ} (w : ℚ) (p : Fin m → ℚ) (row : Word) : Word :=
  frameWord (List.replicate m true) (frameWord (ratWord w) (frameWord (vectorWord p) row))

noncomputable def Machine.affineValue : Machine :=
  let dim := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let w := rest.compose Machine.keepFrameContext
  let dataWord := rest.compose Machine.takeFramePayload
  let p := dataWord.compose Machine.keepFrameContext
  let row := dataWord.compose Machine.takeFramePayload
  let c := row.compose Machine.readRatWord
  let coeff := row.compose Machine.dropRatWord
  let cr := (c.pairOutput w).compose Machine.multiplyRat
  let value := (dim.pairOutput (coeff.pairOutput p)).compose Machine.dotRat
  (cr.pairOutput value).compose Machine.addRat

theorem Machine.runs_affineValue {m : ℕ} (w c : ℚ) (p coeff : Fin m → ℚ) :
    Machine.affineValue.runs (slackQueryWord w p (affineRowWord c coeff))
      (ratWord (c*w + lpDot (List.ofFn coeff) (List.ofFn p))) := by
  let width := List.replicate m true
  let row := affineRowWord c coeff
  let ps := vectorWord p
  let as := vectorWord coeff
  let d := frameWord ps row
  let rest := frameWord (ratWord w) d
  let input := frameWord width rest
  have hDim := Machine.runs_keepFrameContext width rest
  have hRest := Machine.runs_takeFramePayload width rest
  have hW := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_keepFrameContext (ratWord w) d)
  have hData := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_takeFramePayload (ratWord w) d)
  have hP := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_keepFrameContext ps row)
  have hRow := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_takeFramePayload ps row)
  have hC := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_readRatWord c as)
  have hCoeff := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_dropRatWord c as)
  have hCr := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hC hW)
    (Machine.runs_multiplyRat c w)
  have hDot := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hDim
    (Machine.runs_pairOutput _ _ input _ _ hCoeff hP)) (Machine.runs_dotRat coeff p)
  exact Machine.runs_compose _ _ input _ _ (Machine.runs_pairOutput _ _ input _ _ hCr hDot)
    (Machine.runs_addRat (c*w) (lpDot (List.ofFn coeff) (List.ofFn p)))

theorem Machine.runs_matchingSlack {m : ℕ} {L R : Type} (B : MatchingSystem (Fin m) L R)
    (w : ℚ) (p : Fin m → ℚ) (i : MatchingSystem.Row (A := Fin m) (L := L) (R := R)) :
    Machine.affineValue.runs (slackQueryWord w p (affineRowWord (MatchingSystem.rowConstant i) (B.rowCoefficient i)))
      (ratWord (B.slack w p i)) := by
  rw [B.slack_eq_dot]
  exact Machine.runs_affineValue w (MatchingSystem.rowConstant i) p (B.rowCoefficient i)

end BoundedWeights
