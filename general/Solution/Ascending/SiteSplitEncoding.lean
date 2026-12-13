module

public import Solution.Ascending.OrderedSplits
import Solution.Graph.QueryOperations
public import Solution.Machines.QueryFields
import all Solution.Machines.MaskRanks
import Mathlib.Tactic

/-! Read temporary splits by counting the incident labels preceding the supplied edge at either end. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.PurchaseSite

variable (c : PurchaseSite)

@[expose] def splitInput : Word :=
  frameWord (graphWord c.G) (frameWord (setWord c.C) (frameWord (setWord c.A)
    (frameWord (setWord c.old) (wordBatch (List.ofFn fun v : V c.G => setWord (c.G.component c.inside v))))))

private def graphQuery : WordQuery splitInput (fun c => graphWord c.G) := (WordQuery.id splitInput).left

private def entryQuery : WordQuery splitInput (fun c => setWord c.A) := (WordQuery.id splitInput).right.right.left

private abbrev SiteEdge := (x : PurchaseSite) × E x.G

private def siteEdgeWord (e : SiteEdge) : Word := frameWord (List.replicate e.2.val true) e.1.splitInput

private def oldMask : WordQuery splitInput (fun x => setWord x.old) :=
  (WordQuery.id splitInput).right.right.right.left

private def internalOldMask : WordQuery splitInput (fun x => setWord (x.G.internal x.old x.C)) :=
  graphQuery.internalMask (G := PurchaseSite.G) oldMask (WordQuery.id splitInput).right.left

private def splitEndpoints : WordQuery siteEdgeWord (fun e => frameWord (List.replicate (e.1.G.ends e.2).1.val true)
    (List.replicate (e.1.G.ends e.2).2.val true)) :=
  let raw := WordQuery.id siteEdgeWord
  raw.left.endTicks (G := fun e : SiteEdge => e.1.G) (e := fun e : SiteEdge => e.2) (raw.right.pipe (graphQuery.reindex fun e : SiteEdge => e.1))

private def splitEnd (e : SiteEdge) (side : Bool) : V e.1.G := if side then (e.1.G.ends e.2).2 else (e.1.G.ends e.2).1

private def splitEndTicks (side : Bool) : WordQuery siteEdgeWord (fun e => List.replicate (splitEnd e side).val true) :=
  match side with
  | false => splitEndpoints.left
  | true => splitEndpoints.right

private def excessAtEnd (side : Bool) : WordQuery siteEdgeWord (fun e => [decide
    (2 ≤ ((setWord (e.1.G.cut e.1.A (e.1.G.component e.1.inside (splitEnd e side)))).take e.2.val).countP id)]) :=
  let raw := WordQuery.id siteEdgeWord
  let block := (splitEndTicks side).batchLookup (i := fun e => splitEnd e side)
    (record := fun e u => setWord (e.1.G.component e.1.inside u)) raw.right.right.right.right.right
  let cut := (raw.right.pipe (graphQuery.reindex fun e : SiteEdge => e.1)).cutMask (G := fun e : SiteEdge => e.1.G) (raw.right.pipe (entryQuery.reindex fun e : SiteEdge => e.1)) block
  let earlier : WordQuery siteEdgeWord (fun e => natWord
      (((setWord (e.1.G.cut e.1.A (e.1.G.component e.1.inside (splitEnd e side)))).take e.2.val).countP id)) :=
    (raw.left.pair cut).mapOutput Machine.maskRank fun e => by
      exact Machine.runs_maskPrefixCount _ _ (by have := e.2.isLt; simpa only [setWord,List.length_ofFn] using this.le)
  (earlier.compareNat (WordQuery.const siteEdgeWord (natWord 2))).notBit.castOutput (fun e => by
    simp only [← decide_not,not_lt])

private def splitLabelBit : WordQuery siteEdgeWord (fun e => [decide (e.2 ∈ e.1.discard)]) :=
  let raw := WordQuery.id siteEdgeWord
  let parent := raw.left.maskBit (i := fun e : SiteEdge => e.2) (raw.right.pipe (internalOldMask.reindex fun e : SiteEdge => e.1))
  (parent.andBit ((excessAtEnd false).orBit (excessAtEnd true))).castOutput fun e => by
    simp only [← Bool.decide_or,← Bool.decide_and,e.1.mem_discard_iff,splitEnd,ite_true,Bool.false_eq_true,ite_false]

def readSiteSplits : WordQuery splitInput (fun x => setWord x.discard) :=
  let raw := WordQuery.id splitInput
  ((graphQuery.edgeTicks (G := fun x : PurchaseSite => x.G)).pair raw).writeMask (dataWord := splitInput)
    (p := fun x (e : E x.G) => e ∈ x.discard) splitLabelBit |>.castOutput fun x => by congr 1; ext e; simp

end WeightedECSS.Graph.Climb.PurchaseSite
