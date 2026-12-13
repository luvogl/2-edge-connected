module

public import Solution.Ascending.WorkingBridgeEncoding
public import Solution.Terminal.TraceBatch
import all Solution.Ascending.MergerInput
import all Solution.Graph.DenseComponentEncoding
import Solution.Ascending.EligibilityEncoding
import Mathlib.Tactic

/-! Assemble the hierarchy and trace tables with the working graph, keeping physical label indices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

private def WireInput.history (x : WireInput) : Word :=
  x.c.a.traceFields x.c.t x.c.i

private def WireInput.hierarchy (x : WireInput) : Word :=
  x.c.a.bandTable (x.c.i + 2)

private def WireInput.tables (x : WireInput) : Word :=
  frameWord x.parsed (frameWord x.hierarchy x.history)

private def mergerTables : WordQuery WireInput.parsed WireInput.tables :=
  let raw := WordQuery.id WireInput.parsed
  let grid := raw.right.right.right.left
  let i := raw.right.right.right.right.left
  let n := i.nextTicks.nextTicks
  let bands := (n.pair (raw.left.pair (raw.right.right.left.pair grid.right))).mapOutput Machine.bandTable
    (fun x => Machine.runs_bandTable x.c.a (x.c.i+2))
  let m := raw.left.edgeTicks (G := fun x : WireInput => x.c.G)
  let vertices := raw.left.vertexTicks (G := fun x : WireInput => x.c.G)
  let trace := raw.right.right.right.right.right.right
  let history := (m.pair (vertices.pair (i.pair trace))).mapOutput Machine.frameTrace
    (fun x => Machine.runs_frameTrace x.c.G x.c.a x.c.t x.c.i x.c.n_pos)
  raw.pair (bands.pair history)

private def graphQuery : WordQuery WireInput.tables (fun a => graphWord a.c.G) :=
  (WordQuery.id WireInput.tables).left.left

private def labelGuideQuery : WordQuery WireInput.tables (fun a => guideWord a.guide) :=
  (WordQuery.id WireInput.tables).left.right.left

private def bandIndexQuery : WordQuery WireInput.tables (fun a => List.replicate a.c.i true) :=
  (WordQuery.id WireInput.tables).left.right.right.right.right.left

private def shoreQuery : WordQuery WireInput.tables (fun a => setWord a.c.C) :=
  (WordQuery.id WireInput.tables).left.right.right.right.right.right.left

private def entryQuery : WordQuery WireInput.tables (fun a => setWord a.c.A) :=
  (WordQuery.id WireInput.tables).right.right.right.right.right.left

private def hierarchyQuery : WordQuery WireInput.tables WireInput.hierarchy :=
  (WordQuery.id WireInput.tables).right.left

private def reserveAtMerger : WordQuery WireInput.tables (fun a => setWord (a.c.a.reserve a.c.i a.c.A)) :=
  (graphQuery.pair (entryQuery.pair (bandIndexQuery.pair hierarchyQuery))).mapOutput Machine.reserveMask
    (fun x => Machine.runs_reserveMask x.c.a x.c.i x.c.A)

private def exposedAtMerger : WordQuery WireInput.tables (fun a => setWord a.c.old) :=
  (graphQuery.pair (labelGuideQuery.pair (entryQuery.pair reserveAtMerger))).mapOutput Machine.exposedBridgeMask
    (fun x => by simpa only [Merger.old,Climb.workingForest,x.realGuide] using
      Machine.runs_exposedBridgeMask x.c.G x.guide x.c.A (x.c.a.reserve x.c.i x.c.A))

private def insideAtMerger : WordQuery WireInput.tables (fun a => setWord a.c.inside) :=
  entryQuery.diffMask exposedAtMerger

private def WireInput.dense (x : WireInput) : DenseInput := ⟨x.c.G,x.c.inside,x.c.n_pos⟩

private def denseDataAtMerger : WordQuery WireInput.tables (fun a => a.dense.rootsWord) :=
  (graphQuery.pair insideAtMerger).pipe (prepareRoots.reindex WireInput.dense)

private def workingGraphAtMerger : WordQuery WireInput.tables (fun a => graphWord a.c.Q) :=
  denseDataAtMerger.pipe (denseGraphQuery.reindex WireInput.dense)

private def WireInput.working (x : WireInput) : Word :=
  frameWord x.tables (frameWord (setWord x.c.old) (frameWord (setWord (x.c.a.reserve x.c.i x.c.A))
    (frameWord (setWord x.c.inside) (frameWord (graphWord x.c.Q) (frameWord x.dense.table (setWord (x.c.G.componentRoots x.c.inside)))))))

private def workingTables : WordQuery WireInput.tables WireInput.working :=
  (WordQuery.id WireInput.tables).pair (exposedAtMerger.pair (reserveAtMerger.pair
    (insideAtMerger.pair (workingGraphAtMerger.pair (denseDataAtMerger.left.right.pair denseDataAtMerger.right)))))

private def readMerger : WordQuery WireInput.word WireInput.working := parseWire.pipe (mergerTables.pipe workingTables)

end WeightedECSS.Graph.Climb.Merger
