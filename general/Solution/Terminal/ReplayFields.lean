module

public import Solution.Terminal.ReplayResets
public import Solution.Terminal.TraceLookup
public import Solution.Terminal.LongReplayEncoding
import Solution.Ascending.BandChildCount
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.FamilyMembership
import Mathlib.Tactic

/-! Read the parent, old child, exterior, and connector data for one band of a replay. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.TerminalReplay
open Graph

private structure Input where
  G : Graph
  a : Climb G
  g : Guide G
  hg : a.x = realPoint g
  t : Trace G
  count : ℕ
  S : Shore G
  f : E G
  valid : a.valid

private theorem Input.positive (x : Input) : 0 < x.G.n := by have := x.valid.1.1; omega

private def Input.word (x : Input) : Word :=
  frameWord (graphWord x.G) (frameWord (guideWord x.g) (frameWord (List.replicate x.count true)
    (frameWord (x.a.bandTable (x.count+2)) (frameWord (x.a.historyTable x.t x.count)
      (frameWord (natWord x.t.residue) (frameWord (setWord x.S) (List.replicate x.f.val true)))))))

private def graphQuery : WordQuery Input.word (fun x => graphWord x.G) := (WordQuery.id Input.word).left
private def guideQuery : WordQuery Input.word (fun x => guideWord x.g) := (WordQuery.id Input.word).right.left
private def countQuery : WordQuery Input.word (fun x => List.replicate x.count true) := (WordQuery.id Input.word).right.right.left
private def hierarchyQuery : WordQuery Input.word (fun x => x.a.bandTable (x.count+2)) := (WordQuery.id Input.word).right.right.right.left
private def historyQuery : WordQuery Input.word (fun x => x.a.historyTable x.t x.count) := (WordQuery.id Input.word).right.right.right.right.left
private def residueQuery : WordQuery Input.word (fun x => natWord x.t.residue) := (WordQuery.id Input.word).right.right.right.right.right.left
private def shoreQuery : WordQuery Input.word (fun x => setWord x.S) := (WordQuery.id Input.word).right.right.right.right.right.right.left
private def labelQuery : WordQuery Input.word (fun x => List.replicate x.f.val true) := (WordQuery.id Input.word).right.right.right.right.right.right.right

private def endsQuery : WordQuery Input.word (fun x => frameWord (List.replicate (x.G.ends x.f).1.val true)
    (List.replicate (x.G.ends x.f).2.val true)) :=
  labelQuery.endTicks (G := Input.G) (e := Input.f) graphQuery

private abbrev Band := (x : Input) × Fin x.count

private def bandWord (b : Band) : Word := frameWord (List.replicate b.2.val true) b.1.word

private def fromInput {f : Input → Word} (q : WordQuery Input.word f) : WordQuery bandWord (fun b => f b.1) :=
  (WordQuery.id bandWord).right.pipe (q.reindex fun b : Band => b.1)

private def bandAt : WordQuery bandWord (fun b => b.1.a.bandRow b.2.val) :=
  (fromInput hierarchyQuery).bandRowAt (G := fun b : Band => b.1.G) (a := fun b => b.1.a)
    (count := fun b => b.1.count+2) (j := fun b => b.2.val) (fun b => by have := b.2.isLt; omega) (WordQuery.id bandWord).left

private def bandAfter : WordQuery bandWord (fun b => b.1.a.bandRow (b.2.val+1)) :=
  (fromInput hierarchyQuery).bandRowAt (G := fun b : Band => b.1.G) (a := fun b => b.1.a)
    (count := fun b => b.1.count+2) (j := fun b => b.2.val+1) (fun b => by have := b.2.isLt; omega) (WordQuery.id bandWord).left.nextTicks

private def beforeEntry : WordQuery bandWord (fun b => traceEntryFields b.1.G b.1.t b.2.val) :=
  (fromInput historyQuery).traceEntryAt (G := fun b : Band => b.1.G) (a := fun b => b.1.a) (t := fun b => b.1.t)
    (i := fun b => b.1.count) (j := fun b => b.2.val) (fun b => b.2.isLt.le) (WordQuery.id bandWord).left

private def afterEntry : WordQuery bandWord (fun b => traceEntryFields b.1.G b.1.t (b.2.val+1)) :=
  (fromInput historyQuery).traceEntryAt (G := fun b : Band => b.1.G) (a := fun b => b.1.a) (t := fun b => b.1.t)
    (i := fun b => b.1.count) (j := fun b => b.2.val+1) (fun b => b.2.isLt) (WordQuery.id bandWord).left.nextTicks

private def parentQuery : WordQuery bandWord (fun b => setWord (b.1.a.crossingParent b.2.val b.1.f)) :=
  bandAfter.bandPartAt (v := fun b : Band => (b.1.G.ends b.1.f).1) (fromInput endsQuery).left

private def oldChild : WordQuery bandWord (fun b => setWord (b.1.a.splitChild b.2.val b.1.f)) :=
  bandAt.bandPartAt (v := fun b : Band => (b.1.G.ends b.1.f).1) (fromInput endsQuery).left

private def oldChildEligible : WordQuery bandWord (fun b => [decide (b.1.a.eligibleChild b.2.val (b.1.a.splitChild b.2.val b.1.f))]) :=
  let fields := (fromInput graphQuery).pair ((fromInput guideQuery).pair (oldChild.pair (bandAt.left.pair bandAfter.left)))
  fields.mapOutput Machine.childEligible (fun b => Machine.runs_childEligible b.1.a b.1.g b.1.hg b.2.val (b.1.a.splitChild b.2.val b.1.f))

private def parentLarge : WordQuery bandWord (fun b => [decide (b.1.a.large b.2.val (b.1.a.crossingParent b.2.val b.1.f))]) :=
  let n : WordQuery bandWord (fun b => natWord (b.1.a.kids b.2.val (b.1.a.crossingParent b.2.val b.1.f)).card) :=
    ((fromInput graphQuery).pair (bandAt.pair parentQuery)).mapOutput Machine.bandChildCount
      (fun b => Machine.runs_bandChildCount b.1.a b.2.val (b.1.a.crossingParent b.2.val b.1.f))
  ((WordQuery.const bandWord (natWord largeL)).compareNat n).castOutput fun b => by
    have h := b.1.a.partAt_mem (b.2.val+1) (b.1.G.ends b.1.f).1
    simp only [Climb.large,Climb.crossingParent,h,true_and]
    congr 1

private def exteriorQuery : WordQuery bandWord (fun b => setWord (b.1.a.external b.2.val (b.1.a.crossingParent b.2.val b.1.f))) :=
  let now := (fromInput hierarchyQuery).bandNowAt (G := fun b : Band => b.1.G) (a := fun b => b.1.a)
    (count := fun b => b.1.count+2) (j := fun b => b.2.val) (fun b => by have := b.2.isLt; omega) (WordQuery.id bandWord).left
  ((fromInput graphQuery).pair (parentQuery.pair (now.pair bandAt))).mapOutput Machine.externalMask (fun b =>
    Machine.runs_externalMask b.1.a b.2.val (b.1.a.crossingParent b.2.val b.1.f) b.1.valid (b.1.a.partAt_mem _ _))

private def freshQuery : WordQuery bandWord (fun b => setWord (b.1.a.fresh b.1.t b.2.val (b.1.a.crossingParent b.2.val b.1.f) b.1.S)) :=
  (fromInput graphQuery).cutMask (G := fun b : Band => b.1.G) (exteriorQuery.diffMask afterEntry.left) (fromInput shoreQuery)

private def oldCut : WordQuery bandWord (fun b => setWord (b.1.G.cut (b.1.t.entry b.2.val) b.1.S)) :=
  (fromInput graphQuery).cutMask (G := fun b : Band => b.1.G) beforeEntry.right.left (fromInput shoreQuery)

private def connectorQuery : WordQuery bandWord (fun b => setWord (b.1.t.connectors b.2.val (b.1.a.crossingParent b.2.val b.1.f))) :=
  let graph := fromInput graphQuery
  let records := (fromInput historyQuery).traceClusterTable (G := fun b : Band => b.1.G) (a := fun b => b.1.a) (t := fun b => b.1.t)
    (i := fun b => b.1.count) (j := fun b => b.2.val) (fun b => b.2.isLt) (WordQuery.id bandWord).left
  (((graph.vertexTicks (G := fun b : Band => b.1.G)).pair ((graph.edgeTicks (G := fun b : Band => b.1.G)).pair (parentQuery.pair records))).mapOutput
    Machine.traceClusterAt (fun b => Machine.runs_traceClusterAt b.1.a b.1.t b.2.val (b.1.a.crossingParent b.2.val b.1.f) (b.1.a.partAt_mem _ _))).right

private def bandLong (b : Band) : Edges b.1.G :=
  let C := b.1.a.crossingParent b.2.val b.1.f
  b.1.a.longLabels b.2.val C (b.1.t.connectors b.2.val C) (b.1.a.fresh b.1.t b.2.val C b.1.S)

private def longQuery : WordQuery bandWord (fun b => setWord (bandLong b)) :=
  ((fromInput graphQuery).pair (bandAt.pair (connectorQuery.pair freshQuery))).mapOutput Machine.longDeferrals fun b =>
    Machine.runs_longDeferrals b.1.a b.2.val (b.1.a.crossingParent b.2.val b.1.f) _ _ b.1.valid (b.1.a.partAt_mem _ _)
      ((filter_subset _ _).trans sdiff_subset)

private def parentSaving : WordQuery bandWord (fun b => [decide (b.1.a.crossingParent b.2.val b.1.f ∈ b.1.t.saving b.2.val)]) :=
  let width := (fromInput graphQuery).vertexTicks (G := fun b : Band => b.1.G)
  (width.pair (parentQuery.pair beforeEntry.right.right.right)).mapOutput Machine.memberMaskFamily
    (fun b => Machine.runs_memberMaskFamily (b.1.a.crossingParent b.2.val b.1.f) _ b.1.positive)

end WeightedECSS.TerminalReplay
