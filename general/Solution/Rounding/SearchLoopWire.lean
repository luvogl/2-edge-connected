module

public import Solution.Rounding.GraphPlan
public import Solution.Rounding.EllipsoidEncoding
public import Solution.Rounding.BestPurchaseWire
import all Solution.Rounding.GraphPlan
import all Solution.Rounding.EllipsoidEncoding
import all Solution.Rounding.EllipsoidSearch
import all Solution.Rounding.SearchParameters
import all Solution.Optimization.ExactLP.Slack.EllipsoidWireBounds
import all Solution.Optimization.ExactLP.Slack.EllipsoidIterationParameters
import Solution.Ascending.EligibilityEncoding
import Solution.Graph.QueryOperations
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms
import Solution.Machines.Composition
import Solution.Machines.UnaryArithmetic
import Mathlib.Tactic

/-! Run the central-cut loop using a fixed-width state and a single
incumbent mask. Each entry supplies the same immutable graph data. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Rounding
open Graph ExactLP

private def searchHeader (G : Graph) : Word :=
  frameWord (graphWord G) (frameWord (setWord G.fixedEdges) (ellipsoidLoopParametersWord (precisionData G)))

private def headerQuery : WordQuery graphWord searchHeader :=
  let raw := WordQuery.id graphWord
  let params := precisionQuery.mapOutput prepareParameters (fun G => runs_prepareParameters (precisionData G))
  raw.pair (fixedMaskQuery.pair params)

private abbrev Steps (G : Graph) := CutPlan.steps (n := Dimension G) (precisionLength G)

private def stepTicks : WordQuery graphWord (fun G => List.replicate (Steps G) true) :=
  precisionQuery.mapOutput prepareSteps (fun G => runs_prepareSteps (precisionData G) (precision_dim G))

private def initialWord (G : Graph) : Word :=
  frameWord (searchStateWord (precisionLength G)
    (⟨0,initialLPEllipsoidShape (precisionLength G) (Dimension G),none⟩ : RationalEllipsoidState (Dimension G)))
    (setWord (univ : Edges G))

private def initialQuery : WordQuery graphWord initialWord :=
  let raw := WordQuery.id graphWord
  let initial := precisionQuery.mapOutput prepareInitial (fun G =>
    runs_prepareInitial (precisionData G) (precision_rect G) (precision_dim G))
  initial.pair (raw.edgeTicks (G := id)).univMask

private def startLoop : WordQuery graphWord (fun G => frameWord (initialWord G) (wordBatch (List.replicate (Steps G) (searchHeader G)))) :=
  let header := headerQuery.frame
  let entries := (stepTicks.pair header).mapOutput Machine.repeatWord (fun G =>
    Machine.runs_repeatWord (Steps G) (batchEntryWord (searchHeader G)))
  let needed := entries.castOutput (right := fun G => wordBatch (List.replicate (Steps G) (searchHeader G))) fun G => by
    unfold wordBatch
    simp only [List.flatMap_def,List.map_replicate]
  initialQuery.pair needed

variable {oracle assembly : Machine} (ho : GuideOracleCorrect oracle assembly)
  (ha : assembles assembly qGrid largeL)

private def accumulator (a : SearchInstance) (j : ℕ) : Word :=
  let L := precisionLength a.G
  let r := (a.plan ho ha).run L j
  frameWord (searchStateWord L r.1) (setWord r.2)

private abbrev Step := (a : SearchInstance) × {j : ℕ // j < Steps a.G}

private def stepInput (s : Step) : Word :=
  frameWord (accumulator ho ha s.1 s.2.val) (searchHeader s.1.G)

private def current (s : Step) :=
  (s.1.plan ho ha).run (precisionLength s.1.G) s.2.val

private def cutInputs : WordQuery (stepInput ho ha) (fun s =>
    frameWord (searchStateWord (precisionLength s.1.G) (current ho ha s).1)
      (ellipsoidLoopParametersWord (precisionData s.1.G))) :=
  let raw := WordQuery.id (stepInput ho ha)
  raw.left.left.pair raw.right.right.right

private theorem current_wire (s : Step) :
    EllipsoidWireBounds (current ho ha s).1 (CutPlan.outer (n := Dimension s.1.G) (precisionLength s.1.G)) s.2.val
      (CutPlan.grid (n := Dimension s.1.G) (precisionLength s.1.G)) :=
  (s.1.plan ho ha).run_wire _ (by unfold Dimension; omega) _ s.2.property.le

private def projectionInput : WordQuery (stepInput ho ha) (fun s =>
    (⟨s.1.G,(current ho ha s).1.center⟩ : ProjectionRequest).word) :=
  let raw := WordQuery.id (stepInput ho ha)
  let center := (cutInputs ho ha).mapOutput centerRead (fun s =>
    runs_centerRead (precisionData s.1.G) (precision_dim s.1.G) _ (current_wire ho ha s) s.2.property.le)
  raw.right.left.pair (raw.right.right.left.pair center)

private def answerQuery : WordQuery (stepInput ho ha) (fun s =>
    (s.1.answer ho (current ho ha s).1.center).word) :=
  let project := (projectionInput ho ha).pipe
    (ProjectionRequest.toProjected.reindex (fun s : Step => ⟨s.1.G,(current ho ha s).1.center⟩))
  project.mapOutput (GuideProbe.query oracle) (fun s => s.1.answer_run ho (current ho ha s).1.center)

private def stepNormal : WordQuery (stepInput ho ha) (fun s =>
    binaryRationalVectorWire (fun i => binaryRationalWordOfRat (liftNormal s.1.G (s.1.answer ho (current ho ha s).1.center).normal i))) :=
  let raw := WordQuery.id (stepInput ho ha)
  let d (s : Step) : Guide s.1.G := (s.1.answer ho (current ho ha s).1.center).normal
  let m : WordQuery (stepInput ho ha) (fun s => List.replicate s.1.G.m true) :=
    raw.right.left.edgeTicks (G := fun s : Step => s.1.G)
  let v : WordQuery (stepInput ho ha) (fun s => vectorWord (liftNormal s.1.G (d s))) :=
    liftNormalQuery (G := fun s : Step => s.1.G) (d := d) m raw.right.right.left (answerQuery ho ha).left
  let n : WordQuery (stepInput ho ha) (fun s => List.replicate (Dimension s.1.G) true) :=
    m.nextTicks.nextTicks
  (n.pair v).pipe (encodeNormal.reindex (fun s : Step => ⟨Dimension s.1.G,liftNormal s.1.G (d s)⟩))

private def selectPurchase : WordQuery (stepInput ho ha) (fun s =>
    setWord ((s.1.plan ho ha).advance (precisionLength s.1.G) (current ho ha s)).2) :=
  let raw := WordQuery.id (stepInput ho ha)
  let update (s : Step) : PickPurchase :=
    ⟨s.1.G,(current ho ha s).2,(s.1.answer ho (current ho ha s).1.center).buy⟩
  let args : WordQuery (stepInput ho ha) (fun s => (update s).word) :=
    raw.right.left.pair (raw.left.right.pair (answerQuery ho ha).right)
  (args.pipe (PickPurchase.query.reindex update)).castOutput fun s => by
    let a := update s
    let P := s.1.plan ho ha
    change setWord a.selected = setWord (P.keep a.best a.next)
    unfold PickPurchase.selected CutPlan.keep
    cases a.next with
    | none => rfl
    | some H =>
      have he : a.G.price H < a.G.price a.best ↔ P.cost H < P.cost a.best := (Rat.cast_lt (K := ℝ)).symm
      simp only [Option.elim_some,he]

private def stepQuery : WordQuery (stepInput ho ha) (fun s => accumulator ho ha s.1 (s.2.val+1)) :=
  let cut := ((cutInputs ho ha).pair (stepNormal ho ha)).mapOutput gridCut (fun s =>
    runs_gridCut (precisionData s.1.G) (precision_dim s.1.G) (current ho ha s).1
      _ ((s.1.plan ho ha).nonzero _) (current_wire ho ha s) s.2.property (by unfold Dimension; omega))
  cut.pair (selectPurchase ho ha)

private theorem accumulator_width (a : SearchInstance) {j : ℕ} (hj : j < Steps a.G) :
    (accumulator ho ha a (j+1)).length = (accumulator ho ha a j).length := by
  let P := a.plan ho ha
  have hn : 2 ≤ Dimension a.G := by unfold Dimension; omega
  have h1 := P.run_wire (precisionLength a.G) hn _ hj
  have h0 := P.run_wire (precisionLength a.G) hn _ hj.le
  have hLen := search_state_length h1 h0 hj hj.le
  simp only [accumulator,frameWord_length,setWord,List.length_ofFn]
  change 2*(searchStateWord (precisionLength a.G) (P.run (precisionLength a.G) (j+1)).1).length+1+a.G.m =
    2*(searchStateWord (precisionLength a.G) (P.run (precisionLength a.G) j).1).length+1+a.G.m
  rw [hLen]

private theorem loop_trace (a : SearchInstance) (j fuel : ℕ) (h : j+fuel ≤ Steps a.G) :
    WidthPreservingWordFold (stepQuery ho ha).machine (accumulator ho ha a j) (List.replicate fuel (searchHeader a.G))
      (accumulator ho ha a (j+fuel)) := by
  induction fuel generalizing j with
  | zero => exact .nil _
  | succ fuel ih =>
    have hj : j < Steps a.G := by omega
    rw [List.replicate_succ,show j+(fuel+1) = j+1+fuel by omega]
    exact .cons ((stepQuery ho ha).runs ⟨a,⟨j,hj⟩⟩) (accumulator_width ho ha a hj).symm (ih (j+1) (by omega))

def searchMachine : Machine :=
  (startLoop.machine.compose (Machine.foldWords (stepQuery ho ha).machine)).compose Machine.takeFramePayload

theorem search_machine_runs (a : SearchInstance) :
    ∃ H, (searchMachine ho ha).runs (graphWord a.G) (setWord H) ∧ a.G.feasible H ∧
      (a.G.price H : ℝ) ≤ targetFactor*a.G.zDiamond assembly := by
  let r := (a.plan ho ha).run (precisionLength a.G) (Steps a.G)
  have ht := loop_trace ho ha a 0 (Steps a.G) (by omega)
  rw [Nat.zero_add] at ht
  have hr := Machine.runs_foldWords _ _ _ _ ht
  have hRun := Machine.runs_compose _ _ _ _ _ (startLoop.runs a.G) hr
  have hOut := Machine.runs_compose _ _ _ _ _ hRun (Machine.runs_takeFramePayload
    (searchStateWord (precisionLength a.G) r.1) (setWord r.2))
  exact ⟨r.2,hOut,a.plan_correct ho ha⟩

end WeightedECSS.Rounding
