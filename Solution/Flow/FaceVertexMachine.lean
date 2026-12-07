module

public import Solution.Flow.FacePrecision
import Solution.Machines.Composition
import Solution.Machines.FrameOperations

/-! Return the integral capacity coordinates selected by the face LP. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

open Flow

noncomputable def Machine.chooseFaceVertex : Machine :=
  let count := Machine.keepFrameContext.compose Machine.rootedArcCount
  let optimum := Machine.prepareFaceInput.compose (Machine.encodeFaceLP.compose Machine.optimizeLinearProgram)
  (count.pairOutput optimum).compose Machine.takeRatWords

theorem Machine.runs_chooseFaceVertex (N : RootedPurchaseNetwork)
    (hEnabled : ∀ a, N.enabled a = true) (hPrice : ∀ a, N.price a = 0) (hDemand : N.demand = 2)
    (p : Fin N.m → ℚ) (w : ℚ) (hw : 0 < w) (hp : N.cutSystem.scaledFeasible w p) :
    ∃ y : Fin N.m → ℚ, (∀ e, y e = 0 ∨ y e = 1) ∧ N.cutSystem.inFace w p y ∧
      Machine.chooseFaceVertex.runs (N.faceState p w) (N.capacityWord y) := by
  let t := N.faceEpsilon p w
  obtain ⟨D,hD,hwi,hpi,ht,htw,hstep⟩ := N.faceEpsilon_spec hDemand p w hw
  obtain ⟨point,y,hBinary,hFace,hCoords,hLen,hOpt⟩ := N.optimizeFace hEnabled hPrice p w t D hD hp hwi hpi ht htw hstep
  let first := point.take N.m
  let rest := point.drop N.m
  have hn : N.m ≤ point.length := by rw [hLen,N.faceLP_columns]; exact N.capacityColumns_le.trans (Nat.le_add_right _ _)
  have hFirst : first.length = N.m := List.length_take_of_le hn
  have hVector : first = List.ofFn y := by
    apply List.ext_getElem
    · simp only [hFirst,List.length_ofFn]
    · intro i hi hj
      have h := hCoords ⟨i,by simpa only [hFirst] using hi⟩
      have hPoint : i < point.length := (show i < N.m by simpa only [hFirst] using hi).trans_le hn
      simpa only [List.getElem_ofFn,first,List.getElem_take,List.getElem?_eq_getElem hPoint,Option.getD_some] using h
  have hData := Machine.runs_takeRatWords first rest
  rw [hFirst,show first ++ rest = point from List.take_append_drop _ _,hVector] at hData
  let input := N.faceState p w
  have hArc := Machine.runs_compose _ _ _ _ _
    (Machine.runs_keepFrameContext N.word (frameWord (ratWord w) (N.capacityWord p))) (Machine.runs_rootedArcCount N)
  have hRun := Machine.runs_compose _ _ _ _ _ (Machine.runs_prepareFaceInput N p w)
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_encodeFaceLP N p w t) hOpt)
  exact ⟨y,hBinary,hFace,Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hArc hRun) hData⟩

end BoundedWeights
