module

public import Solution.Rounding.SearchParameters
public import Solution.Rounding.GuideProjection
import all Solution.Rounding.SearchParameters
import all Solution.Rounding.EllipsoidSearch
import all Solution.Optimization.ExactLP.Slack.BinaryLPEllipsoidCut
import all Solution.Optimization.ExactLP.Slack.BinaryLPEllipsoidInitial
import all Solution.Optimization.ExactLP.Slack.EllipsoidStateLookup
import all Solution.Optimization.ExactLP.Slack.EllipsoidWireBounds
import all Solution.Optimization.ExactLP.Slack.BinaryRationalCanonicalization
import all Solution.Optimization.RationalArithmetic
import Solution.Optimization.ExactLPBridge
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Reuse the fixed-width dyadic state and the central-cut update from
the listed LP solver. This layer exchanges ordinary rational vectors
with the graph oracle. -/

public section
noncomputable section
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace WeightedECSS.Rounding
open ExactLP

private abbrev searchWidth (L n : ℕ) :=
  ellipsoidSlotWidth (CutPlan.grid (n := n) L) (CutPlan.outer (n := n) L) (CutPlan.steps (n := n) L)

private def searchStateWord {n : ℕ} (L : ℕ) (s : RationalEllipsoidState n) : Word :=
  rationalEllipsoidStateWord (CutPlan.grid (n := n) L) (searchWidth L n) s

private lemma search_state_length {n L j k : ℕ} {s t : RationalEllipsoidState n}
    (hs : EllipsoidWireBounds s (CutPlan.outer (n := n) L) j (CutPlan.grid (n := n) L))
    (ht : EllipsoidWireBounds t (CutPlan.outer (n := n) L) k (CutPlan.grid (n := n) L))
    (hj : j ≤ CutPlan.steps (n := n) L) (hk : k ≤ CutPlan.steps (n := n) L) :
    (searchStateWord L s).length = (searchStateWord L t).length :=
  (ellipsoid_state_word_length hs hj).trans (ellipsoid_state_word_length ht hk).symm

private def prepareParameters : Machine := ellipsoidLoopParametersMachine.toMachine

private theorem runs_prepareParameters (lp : ListedRationalLP) :
    prepareParameters.runs (listedLPWord lp) (ellipsoidLoopParametersWord lp) :=
  ellipsoidLoopParametersMachine.runs_toMachine (ellipsoid_loop_parameters_machine_computes lp)

private def prepareInitial : Machine := binaryLPEllipsoidInitialMachine.toMachine

private theorem runs_prepareInitial (lp : ListedRationalLP) (hRect : ListedLPRectangular lp)
    {n : ℕ} (hDim : lp.1.length = n) :
    let L := (listedLPWord lp).length
    prepareInitial.runs (listedLPWord lp)
      (searchStateWord L (⟨0,initialLPEllipsoidShape L n,none⟩ : RationalEllipsoidState n)) := by
  subst n
  exact binaryLPEllipsoidInitialMachine.runs_toMachine (binary_lp_ellipsoid_initial_machine_computes lp hRect)

private def prepareSteps : Machine := ellipsoidCutCountMachine.toMachine

private theorem runs_prepareSteps (lp : ListedRationalLP) {n : ℕ} (hDim : lp.1.length = n) :
    prepareSteps.runs (listedLPWord lp) (List.replicate (CutPlan.steps (n := n) (listedLPWord lp).length) true) := by
  subst n
  exact ellipsoidCutCountMachine.runs_toMachine (ellipsoid_cut_count_machine_computes lp)

private def centerEntry : Machine :=
  ellipsoidRationalSlotAtMachine.toMachine.compose canonicalBinaryRationalMachine.toMachine

private theorem runs_centerEntry {n L j : ℕ} {s : RationalEllipsoidState n}
    (h : EllipsoidWireBounds s (CutPlan.outer (n := n) L) j (CutPlan.grid (n := n) L))
    (hj : j ≤ CutPlan.steps (n := n) L) (i : Fin n) :
    centerEntry.runs (frameWord (List.replicate i.val true)
      (ellipsoidSlotAccessWord (CutPlan.grid (n := n) L) (searchWidth L n) (searchStateWord L s)))
      (ratWord (s.center i)) := by
  let grid := CutPlan.grid (n := n) L
  let width := searchWidth L n
  let q := ellipsoidCenterRationalWord grid width s i
  have hRead := ellipsoidRationalSlotAtMachine.runs_toMachine (ellipsoid_center_at_machine_computes h hj i)
  have hValid : q.valid := ellipsoid_center_rational_word_valid grid width s i
  have hVal : q.value = s.center i := ellipsoid_center_rational_word_value grid width s i (h.center_on_grid i)
  have hCanon := canonicalBinaryRationalMachine.runs_toMachine (canonical_binary_rational_machine_computes q hValid)
  rw [hVal,ExactLP.ratWord_eq] at hCanon
  exact Machine.runs_compose _ _ _ _ _ hRead hCanon

private def centerRead : Machine :=
  let raw := binaryLPEllipsoidQueryInputMachine.toMachine
  let state := raw.compose Machine.keepFrameContext
  let lp := (raw.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let n := lp.compose listedLPDimensionTicksMachine.toMachine
  (n.pairOutput state).compose (Machine.indexedBatch centerEntry)

private theorem runs_centerRead (lp : ListedRationalLP) {n : ℕ} (hDim : lp.1.length = n)
    {j : ℕ} (s : RationalEllipsoidState n)
    (h : EllipsoidWireBounds s (CutPlan.outer (n := n) (listedLPWord lp).length) j
      (CutPlan.grid (n := n) (listedLPWord lp).length))
    (hj : j ≤ CutPlan.steps (n := n) (listedLPWord lp).length) :
    let L := (listedLPWord lp).length
    centerRead.runs (frameWord (searchStateWord L s) (ellipsoidLoopParametersWord lp)) (vectorWord s.center) := by
  subst n
  let L := (listedLPWord lp).length
  let n := lp.1.length
  let state := ellipsoidSlotAccessWord (CutPlan.grid (n := n) L) (searchWidth L n) (searchStateWord L s)
  let r := robustFeasibilityInputWord lp
  have hRaw := binaryLPEllipsoidQueryInputMachine.runs_toMachine
    (binary_lp_ellipsoid_query_input_machine_computes lp (searchStateWord L s))
  have hs := Machine.runs_compose _ _ _ _ _ hRaw (Machine.runs_keepFrameContext state r)
  have hR := Machine.runs_compose _ _ _ _ _ hRaw (Machine.runs_takeFramePayload state r)
  have hlp := Machine.runs_compose _ _ _ _ _ hR (Machine.runs_keepFrameContext (listedLPWord lp) _)
  have hN := Machine.runs_compose _ _ _ _ _ hlp
    (listedLPDimensionTicksMachine.runs_toMachine (listed_lp_dimension_ticks_machine_computes lp))
  have hr := Machine.runs_indexedBatch centerEntry n state (fun i => ratWord (s.center i))
    (fun i => runs_centerEntry h hj i)
  simpa only [centerRead,WeightedECSS.frameWord,slackContextWord,List.append_assoc,List.singleton_append,List.cons_append,
    List.nil_append,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def] using
    Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hN hs) hr

private structure BinaryNormalInput where
  n : ℕ
  normal : Fin n → ℚ

private def BinaryNormalInput.word (x : BinaryNormalInput) : Word :=
  frameWord (List.replicate x.n true) (vectorWord x.normal)

private abbrev NormalEntry := (x : BinaryNormalInput) × Fin x.n

private def normalEntryWord (a : NormalEntry) : Word :=
  frameWord (List.replicate a.2.val true) (vectorWord a.1.normal)

private def encodeNormalEntry : WordQuery normalEntryWord (fun a =>
    batchEntryWord (binaryRationalWordOfRat (a.1.normal a.2)).wire) :=
  let raw := WordQuery.id normalEntryWord
  (raw.left.ratAt raw.right).mapOutput frameBinaryRat (fun a => runs_frameBinaryRat (a.1.normal a.2))

private def encodeNormal : WordQuery BinaryNormalInput.word
    (fun a => binaryRationalVectorWire (fun i => binaryRationalWordOfRat (a.normal i))) :=
  ((WordQuery.id BinaryNormalInput.word).indexed (dataWord := fun a => vectorWord a.normal)
    (entry := fun a i => batchEntryWord (binaryRationalWordOfRat (a.normal i)).wire) encodeNormalEntry).castOutput
      (fun a => by simp only [binaryRationalVectorWire,ExactLP.wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def,
        ExactLP.batchEntryWord,WeightedECSS.batchEntryWord,WeightedECSS.frameWord,
        List.singleton_append,List.cons_append,List.append_nil])

private def gridCut : Machine := binaryLPEllipsoidCutMachine.toMachine

private theorem runs_gridCut (lp : ListedRationalLP) {n : ℕ} (hDim : lp.1.length = n)
    {j : ℕ} (s : RationalEllipsoidState n) (g : Fin n → ℚ) (hg : g ≠ 0)
    (h : EllipsoidWireBounds s (CutPlan.outer (n := n) (listedLPWord lp).length) j
      (CutPlan.grid (n := n) (listedLPWord lp).length))
    (hj : j+1 ≤ CutPlan.steps (n := n) (listedLPWord lp).length) (hn : 2 ≤ n) :
    let L := (listedLPWord lp).length
    gridCut.runs (frameWord (frameWord (searchStateWord L s) (ellipsoidLoopParametersWord lp))
      (binaryRationalVectorWire (fun i => binaryRationalWordOfRat (g i))))
      (searchStateWord L (CutPlan.ellipsoid L s g)) := by
  subst n
  let q := fun i => binaryRationalWordOfRat (g i)
  have hValue : (fun i => (q i).value) = g := by
    funext i
    exact binary_rational_word_of_rat_value (g i)
  have hRun := binary_lp_ellipsoid_cut_with_normal_machine_computes lp s j hn q
    (fun i => binary_rational_word_of_rat_valid (g i)) (hValue.symm ▸ hg) h hj
  rw [hValue] at hRun
  exact binaryLPEllipsoidCutMachine.runs_toMachine hRun

end WeightedECSS.Rounding
