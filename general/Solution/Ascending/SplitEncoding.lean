module

public import Solution.Ascending.OrderedSplits
import all Solution.Ascending.MergerTables
import all Solution.Ascending.MergerSelectors
import Solution.Ascending.EligibilityEncoding
import all Solution.Machines.MaskRanks
import Mathlib.Tactic

/-! Read temporary splits by counting the incident labels preceding the supplied edge at either end. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

private abbrev MergerEdge := (x : WireInput) × E x.c.G

private def mergerEdgeWord (e : MergerEdge) : Word := frameWord (List.replicate e.2.val true) e.1.working

private def oldMask : WordQuery WireInput.working (fun x => setWord x.c.old) :=
  (WordQuery.id WireInput.working).right.left

private def internalOldMask : WordQuery WireInput.working (fun x => setWord (x.c.G.internal x.c.old x.c.C)) :=
  mergerGraph.internalMask (G := fun x : WireInput => x.c.G) oldMask mergerShore

private def splitEndpoints : WordQuery mergerEdgeWord (fun e => frameWord (List.replicate (e.1.c.G.ends e.2).1.val true)
    (List.replicate (e.1.c.G.ends e.2).2.val true)) :=
  let raw := WordQuery.id mergerEdgeWord
  raw.left.endTicks (G := fun e : MergerEdge => e.1.c.G) (e := fun e : MergerEdge => e.2) (raw.right.pipe (mergerGraph.reindex fun e : MergerEdge => e.1))

private def splitEnd (e : MergerEdge) (side : Bool) : V e.1.c.G := if side then (e.1.c.G.ends e.2).2 else (e.1.c.G.ends e.2).1

private def splitEndTicks (side : Bool) : WordQuery mergerEdgeWord (fun e => List.replicate (splitEnd e side).val true) :=
  match side with
  | false => splitEndpoints.left
  | true => splitEndpoints.right

private def excessAtEnd (side : Bool) : WordQuery mergerEdgeWord (fun e => [decide
    (2 ≤ ((setWord (e.1.c.G.cut e.1.c.A (e.1.c.G.component e.1.c.inside (splitEnd e side)))).take e.2.val).countP id)]) :=
  let raw := WordQuery.id mergerEdgeWord
  let vertex (e : MergerEdge) : MergerVertex := ⟨e.1,splitEnd e side⟩
  let block := ((splitEndTicks side).pair raw.right).pipe (blockMask.reindex vertex)
  let cut := (raw.right.pipe (mergerGraph.reindex fun e : MergerEdge => e.1)).cutMask (G := fun e : MergerEdge => e.1.c.G) (raw.right.pipe (mergerEntry.reindex fun e : MergerEdge => e.1)) block
  let earlier : WordQuery mergerEdgeWord (fun e => natWord
      (((setWord (e.1.c.G.cut e.1.c.A (e.1.c.G.component e.1.c.inside (splitEnd e side)))).take e.2.val).countP id)) :=
    (raw.left.pair cut).mapOutput Machine.maskRank fun e => by
      exact Machine.runs_maskPrefixCount _ _ (by have := e.2.isLt; simpa only [setWord,List.length_ofFn] using this.le)
  (earlier.compareNat (WordQuery.const mergerEdgeWord (natWord 2))).notBit.castOutput (fun e => by
    simp only [← decide_not,not_lt])

private def splitLabelBit : WordQuery mergerEdgeWord (fun e => [decide (e.2 ∈ e.1.c.discard)]) :=
  let raw := WordQuery.id mergerEdgeWord
  let parent := raw.left.maskBit (i := fun e : MergerEdge => e.2) (raw.right.pipe (internalOldMask.reindex fun e : MergerEdge => e.1))
  (parent.andBit ((excessAtEnd false).orBit (excessAtEnd true))).castOutput fun e => by
    simp only [← Bool.decide_or,← Bool.decide_and,e.1.c.mem_discard_iff,splitEnd,ite_true,Bool.false_eq_true,ite_false]

private def mergerSplits : WordQuery WireInput.working (fun x => setWord x.c.discard) :=
  let raw := WordQuery.id WireInput.working
  ((mergerGraph.edgeTicks (G := fun x : WireInput => x.c.G)).pair raw).writeMask (dataWord := WireInput.working)
    (p := fun x (e : E x.c.G) => e ∈ x.c.discard) splitLabelBit |>.castOutput fun x => by congr 1; ext e; simp

end WeightedECSS.Graph.Climb.Merger
