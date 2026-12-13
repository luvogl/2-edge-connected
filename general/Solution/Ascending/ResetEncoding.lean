module

public import Solution.Ascending.ResetChoice
import Solution.Ascending.EligibilityEncoding
import Solution.Ascending.WorkingBridgeEncoding
import Solution.Machines.NaturalRemainder
import Solution.Terminal.ReplayActions
import Mathlib.Tactic

/-! Rebuild a trace entry at a scheduled reset by adding the stored labels
whose recorded parent meets a chosen leaf vertex. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

private def beforeResetReserve : WordQuery PrefixInput.word (fun d => setWord (d.x.climb.reserve d.i d.B)) :=
  (prefixGraph.pair (prefixBought.pair (prefixIndex.pair prefixBands))).mapOutput Machine.reserveMask
    (fun d => Machine.runs_reserveMask d.x.climb d.i d.B)

private def resetForest : WordQuery PrefixInput.word (fun d => setWord (d.x.climb.workingForest d.i d.B)) :=
  (prefixGraph.pair (prefixGuide.pair (prefixBought.pair beforeResetReserve))).mapOutput
    Machine.exposedBridgeMask (fun d => Machine.runs_exposedBridgeMask d.x.G d.x.g d.B (d.x.climb.reserve d.i d.B))

private def resetBlocks : WordQuery PrefixInput.word (fun d =>
    wordBatch (List.ofFn fun u : V d.x.G => setWord (d.x.G.component d.inside u))) :=
  prefixGraph.componentMasks (G := fun d : PrefixInput => d.x.G) (prefixBought.diffMask resetForest)

private def choiceContext (d : PrefixInput) : Word :=
  frameWord (graphWord d.x.G) (frameWord (setWord d.B)
    (wordBatch (List.ofFn fun u : V d.x.G => setWord (d.x.G.component d.inside u))))

private abbrev ChoiceJob := (d : PrefixInput) × V d.x.G

private def choiceWord (v : ChoiceJob) : Word := frameWord (List.replicate v.2.val true) (choiceContext v.1)

private def choiceBit : WordQuery choiceWord (fun v => [decide (v.1.choice v.2)]) :=
  let raw := WordQuery.id choiceWord
  let C := raw.left.batchLookup (i := fun v : ChoiceJob => v.2)
    (record := fun v u => setWord (v.1.x.G.component v.1.inside u)) raw.right.right.right
  let root : WordQuery choiceWord (fun v => List.replicate (v.1.x.G.componentRoot v.1.inside v.2).val true) :=
    C.mapOutput Machine.minimumMaskIndex (fun v =>
      Machine.runs_minimumMaskIndex _ (v.1.x.G.component_nonempty_at _ _))
  let degree := (raw.right.left.cutMask (G := fun v : ChoiceJob => v.1.x.G) raw.right.right.left C).maskCard
  ((root.natValue.eqNat raw.left.natValue).andBit
    (degree.eqNat (WordQuery.const choiceWord (natWord 1)))).castOutput fun v => by
      simp only [← Bool.decide_and,Fin.val_inj,PrefixInput.choice]
      congr 1
      exact decide_eq_decide.mpr Iff.rfl

private def resetChosen : WordQuery PrefixInput.word (fun d => setWord d.chosen) :=
  ((prefixGraph.vertexTicks (G := fun d : PrefixInput => d.x.G)).pair
    (prefixGraph.pair (prefixBought.pair resetBlocks))).writeMask
    (dataWord := choiceContext) (p := PrefixInput.choice) choiceBit

private def revisitContext (d : PrefixInput) : Word :=
  frameWord d.word (setWord d.chosen)

private abbrev ResetEdge := (d : PrefixInput) × E d.x.G
private abbrev ResetJob := (e : ResetEdge) × Fin e.1.i

private def resetEdgeWord (e : ResetEdge) : Word := frameWord (List.replicate e.2.val true) (revisitContext e.1)

private def resetJobWord (j : ResetJob) : Word := frameWord (List.replicate j.2.val true) (resetEdgeWord j.1)

private def revisitBit : WordQuery resetJobWord (fun j => [decide (j.1.1.resetLabel j.2 j.1.2)]) :=
  let raw := WordQuery.id resetJobWord
  let fields := raw.right.right.left
  let graph := fields.pipe (prefixGraph.reindex (fun j : ResetJob => j.1.1))
  let idx := raw.right.left
  let endpoint := (idx.endTicks (G := fun j : ResetJob => j.1.1.x.G) (e := fun j : ResetJob => j.1.2) graph).left
  let table := fields.left.climbRows (x := fun j : ResetJob => j.1.1.x)
  let row := table.bandRowAt (G := fun j : ResetJob => j.1.1.x.G)
    (a := fun j : ResetJob => j.1.1.x.climb) (j := fun j : ResetJob => j.2.val+1)
    (fun j => Nat.add_lt_add_right (j.2.isLt.trans_le j.1.1.bound) 1) raw.left.nextTicks
  let C := row.bandPartAt (v := fun j : ResetJob => (j.1.1.x.G.ends j.1.2).1) endpoint
  let previous := fields.pipe (prefixBatches.reindex (fun j : ResetJob => j.1.1))
  let data := previous.traceClusterTable (fun j : ResetJob => j.2.isLt) raw.left
  let stored := ((graph.vertexTicks (G := fun j : ResetJob => j.1.1.x.G)).pair
    ((graph.edgeTicks (G := fun j : ResetJob => j.1.1.x.G)).pair (C.pair data))).mapOutput
    Machine.traceClusterAt (fun j => Machine.runs_traceClusterAt j.1.1.x.climb j.1.1.t j.2.val _
      (j.1.1.x.climb.partAt_mem _ _))
  let meets := (WordQuery.const resetJobWord (natWord 0)).compareNat (C.interMask raw.right.right.right).maskCard
  (meets.andBit (idx.maskBit (i := fun j : ResetJob => j.1.2) stored.left)).castOutput fun j => by
    simp only [← Bool.decide_and,PrefixInput.resetLabel,card_pos]
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private def resetEdgeBit : WordQuery resetEdgeWord (fun e => [decide (∃ j : Fin e.1.i, e.1.resetLabel j e.2)]) :=
  let raw := WordQuery.id resetEdgeWord
  ((raw.right.left.pipe (prefixIndex.reindex (fun e : ResetEdge => e.1))).pair raw).checkExists
    (dataWord := resetEdgeWord) (p := fun e (j : Fin e.1.i) => e.1.resetLabel j e.2) revisitBit

private def resetAdds : WordQuery PrefixInput.word (fun d => setWord d.resetAdditions) :=
  ((prefixGraph.edgeTicks (G := fun d : PrefixInput => d.x.G)).pair ((WordQuery.id PrefixInput.word).pair resetChosen)).writeMask
    (dataWord := revisitContext) (p := fun d (e : E d.x.G) => ∃ j : Fin d.i, d.resetLabel j e) resetEdgeBit

private def resetBit : WordQuery PrefixInput.word (fun d => [decide (Climb.resetAt d.t d.i)]) :=
  let rem : WordQuery PrefixInput.word (fun d => natWord (d.i % periodB)) :=
    (prefixIndex.natValue.pair (WordQuery.const PrefixInput.word (natWord periodB))).mapOutput
      Machine.naturalRemainder (fun d => Machine.runs_naturalRemainder d.i periodB (by norm_num [periodB]))
  (rem.eqNat prefixFields.left).castOutput fun _ => by
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

def resetEntryQuery : WordQuery PrefixInput.word (fun d => setWord d.afterReset) :=
  (resetBit.choose (prefixBought.unionMask resetAdds) prefixBought).castOutput fun d => by
    by_cases h : Climb.resetAt d.t d.i <;> simp [h,PrefixInput.afterReset]

def resetPrefix : WordQuery PrefixInput.word (fun d =>
    frameWord d.x.context (frameWord (List.replicate d.i true) (d.x.climb.traceWord d.updated d.i))) :=
  let raw := WordQuery.id PrefixInput.word
  let newEntry := prefixBought.append (resetEntryQuery.append (prefixFlags.append prefixSaving))
  let trace := prefixFields.left.append (prefixIndex.natValue.append (prefixPast.append newEntry))
  (raw.left.pair (prefixIndex.pair trace)).castOutput fun d => by
    have h := (Climb.updateEntry_same d.t d.i d.afterReset).bandWords d.x.climb
    simp only [d.x.climb.traceWord_parts,listWord,List.length_range,List.append_assoc,PrefixInput.updated,← h]
    simp only [traceEntryWord,Climb.updateEntry,Function.update_self,List.append_assoc]

end WeightedECSS
