module

public import Solution.Ascending.GridExistence
public import Solution.Ascending.GuideMasks
public import Solution.Machines.FrameFields
import Solution.Machines.GraphRows
import Solution.Machines.GraphPrefix
import Solution.Machines.UnaryLookups
import Solution.Machines.UnaryArithmetic
import Solution.Machines.FrameOperations
import Solution.Machines.Composition
import Solution.Machines.TrimSuffix
import Mathlib.Tactic

/-! Read the graph, both guides, and the finite geometric range used for
phase selection. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS
open Graph

@[expose] def gridDataFields (G : Graph) (g d : Guide G) : List Word :=
  [List.replicate G.m true, List.replicate G.phaseBandCount true, List.replicate G.phaseRadius true,
    ratWord (G.phaseScale 0), graphWord G, guideWord g, guideWord d]

@[expose] def gridData (G : Graph) (g d : Guide G) : Word := frameFields (gridDataFields G g d)

private noncomputable def dropFirstGuide : Machine :=
  (Machine.edgeCount.pairOutput Machine.dropGraph).compose Machine.dropRatWords

private theorem runs_dropFirstGuide (G : Graph) (g d : Guide G) :
    dropFirstGuide.runs (graphWord G ++ (guideWord g ++ guideWord d)) (guideWord d) := by
  let tail := guideWord g ++ guideWord d
  let w := graphWord G ++ tail
  have h := Machine.runs_dropRatWords (List.ofFn g) (guideWord d) G.m (by simp)
  simp only [← guideWord_flatMap,(show (List.ofFn g).drop G.m = [] by simp),List.flatMap_nil,List.nil_append] at h
  exact Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _
    (Machine.runs_edgeCount G tail) (Machine.runs_dropGraph G tail)) h

private noncomputable def measureGridRadius (k : ℕ) : Machine :=
  Machine.graphPrefix.compose (Machine.unaryLengthAffine k (2*k))

private theorem runs_measureGridRadius (G : Graph) (tail : Word) (k : ℕ) :
    (measureGridRadius k).runs (graphWord G ++ tail) (List.replicate (k*((graphWord G).length+2)) true) := by
  have h := Machine.runs_unaryLengthAffine k (2*k) (graphWord G)
  have he : (graphWord G).length*k+2*k = k*((graphWord G).length+2) := by ring
  rw [he] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_graphPrefix G tail) h

noncomputable def Machine.readGridData : Machine :=
  let radius := measureGridRadius (10^40)
  let count := radius.compose (Machine.unaryLengthAffine 2 1)
  let exponent := radius.compose (Machine.unaryLengthAffine 1 1)
  let base := exponent.compose (Machine.unaryPowerRat qGrid⁻¹)
  let g := (dropFirstGuide.pairOutput Machine.dropGraph).compose Machine.trimSuffix
  Machine.frameOutputs [Machine.edgeCount,count,radius,base,Machine.graphPrefix,g,dropFirstGuide]

theorem Machine.runs_readGridData (G : Graph) (g d : Guide G) :
    Machine.readGridData.runs (graphWord G ++ guideWord g ++ guideWord d) (gridData G g d) := by
  let tail := guideWord g ++ guideWord d
  let w := graphWord G ++ tail
  let rad := List.replicate G.phaseRadius true
  have hm := Machine.runs_edgeCount G tail
  have hd := runs_dropFirstGuide G g d
  have hg := Machine.runs_compose _ _ w _ _
    (Machine.runs_pairOutput _ _ w _ _ hd (Machine.runs_dropGraph G tail))
    (Machine.runs_trimSuffix (guideWord d) (guideWord g) (guideWord d) rfl)
  have hr : (measureGridRadius (10^40)).runs w rad := runs_measureGridRadius G tail (10^40)
  have hcount := Machine.runs_unaryLengthAffine 2 1 rad
  have hcount' : (Machine.unaryLengthAffine 2 1).runs rad (List.replicate G.phaseBandCount true) := by
    simpa only [rad,List.length_replicate,phaseBandCount,mul_comm 2 G.phaseRadius] using hcount
  have hn := Machine.runs_compose _ _ w _ _ hr hcount'
  have hexp := Machine.runs_unaryLengthAffine 1 1 rad
  simp only [rad,List.length_replicate,mul_one] at hexp
  have hb := Machine.runs_unaryPowerRat qGrid⁻¹ (List.replicate (G.phaseRadius+1) true)
  have hEq : G.phaseScale 0 = (qGrid⁻¹)^(G.phaseRadius+1) := by
    unfold phaseScale
    simp only [Nat.cast_zero]
    rw [show (0 : ℤ) - (G.phaseRadius : ℤ) - 1 = -(((G.phaseRadius+1 : ℕ) : ℤ)) by push_cast; ring,
      zpow_neg,zpow_natCast,inv_pow]
  rw [List.length_replicate,← hEq] at hb
  have hbase := Machine.runs_compose _ _ w _ _ (Machine.runs_compose _ _ w _ _ hr hexp) hb
  have h := Machine.runs_frameOutputs w _ _ (List.Forall₂.cons hm (.cons hn (.cons hr (.cons hbase
    (.cons (Machine.runs_graphPrefix G tail) (.cons hg (.cons hd .nil)))))))
  simpa only [Machine.readGridData,gridData,gridDataFields,w,tail,List.append_assoc] using h

end WeightedECSS
