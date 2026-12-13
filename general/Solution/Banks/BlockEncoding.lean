module

public import Solution.Banks.BlockMasks
public import Solution.Banks.SeedEncoding
import all Solution.Banks.SeedEncoding
import Solution.Graph.DegreeEncoding
import Solution.Machines.GraphRows
import Solution.Machines.UnaryLookups
import Solution.Paths.InducedMask
import Mathlib.Tactic

/-! Read the bridge and triangle blocks from their edge endpoints. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def seedLabelTicks : WordQuery SeedData.word (fun a => List.replicate a.graph.m true) :=
  (WordQuery.id SeedData.word).left.mapOutput Machine.edgeCount fun a => by
    simpa only [List.append_nil] using Machine.runs_edgeCount a.graph []

private abbrev BlockIndex := (a : SeedData) × E a.graph
private def blockIndexWord (a : BlockIndex) : Word := frameWord (List.replicate a.2.val true) a.1.word

private def blockEndpoints : WordQuery blockIndexWord (fun a =>
    frameWord (List.replicate (a.1.graph.ends a.2).1.val true) (List.replicate (a.1.graph.ends a.2).2.val true)) :=
  let raw := WordQuery.id blockIndexWord
  (raw.left.pair raw.right.left).mapOutput Machine.edgeEndpointsAt fun a =>
    Machine.runs_edgeEndpointsAt a.1.graph a.2

private abbrev BlockVertex := (b : BlockIndex) × V b.1.graph
private def blockVertexWord (a : BlockVertex) : Word := frameWord (List.replicate a.2.val true) (blockIndexWord a.1)

private def asBlockSeed (a : BlockVertex) : SeedInput :=
  ⟨a.1.1,(a.1.1.graph.ends a.1.2).1,(a.1.1.graph.ends a.1.2).2,a.2,a.2⟩

private def blockSeedQuery : WordQuery blockVertexWord (fun a => (asBlockSeed a).word) :=
  let raw := WordQuery.id blockVertexWord
  let ends := raw.right.pipe (blockEndpoints.reindex Sigma.fst)
  raw.left.pair (raw.left.pair (ends.right.pair (ends.left.pair raw.right.right)))

private def blockVertexBit : WordQuery blockVertexWord (fun a => [decide (a.2 ∈ a.1.1.graph.bankBlockMask a.1.1.labels a.1.2)]) :=
  let read (i : Fin 4) := blockSeedQuery.pipe ((seedPosition i).reindex asBlockSeed)
  let eq (i : Fin 4) := (read 2).natValue.eqNat (read i).natValue
  let adj (i : Fin 4) := blockSeedQuery.pipe ((seedAdjacent i 2).reindex asBlockSeed)
  (((eq 0).orBit (eq 1)).orBit ((adj 0).andBit (adj 1))).castOutput fun a => by
    congr 1
    rw [← Bool.decide_and,← Bool.decide_or,← Bool.decide_or]
    apply decide_eq_decide.mpr
    simp only [asBlockSeed,bankBlockMask,commonNeighbors,mem_union,mem_insert,mem_singleton,mem_filter,mem_univ,true_and,
      Fin.val_inj,seed_at_zero,seed_at_one,seed_at_two]

private def blockMask : WordQuery blockIndexWord
    (fun a => setWord (a.1.graph.bankBlockMask a.1.labels a.2)) :=
  let raw := WordQuery.id blockIndexWord
  let n := raw.right.pipe (seedVertexTicks.reindex Sigma.fst)
  ((n.pair raw).writeMask (n := fun a => a.1.graph.n) (dataWord := blockIndexWord)
    (p := fun a (v : V a.1.graph) => v ∈ a.1.graph.bankBlockMask a.1.labels a.2) blockVertexBit).castOutput
    (fun a => by congr 1; ext v; simp)

private def blockTableWord (a : SeedData) : Word :=
  wordBatch (List.ofFn fun e : E a.graph => setWord (a.graph.bankBlockMask a.labels e))

private def blockTable : WordQuery SeedData.word blockTableWord :=
  let raw := WordQuery.id SeedData.word
  (seedLabelTicks.pair raw).indexedFramed (n := fun a => a.graph.m) (dataWord := SeedData.word)
    (entry := fun a e => setWord (a.graph.bankBlockMask a.labels e)) blockMask

private def blockDataWord (a : SeedData) : Word :=
  frameWord a.word (blockTableWord a)

private def blockData : WordQuery SeedData.word blockDataWord :=
  (WordQuery.id SeedData.word).pair blockTable

private def cachedBlockWord (a : BlockIndex) : Word :=
  frameWord (List.replicate a.2.val true) (blockDataWord a.1)

private def cachedBlockMask : WordQuery cachedBlockWord (fun a => setWord (a.1.graph.bankBlockMask a.1.labels a.2)) :=
  let raw := WordQuery.id cachedBlockWord
  raw.left.batchLookup (n := fun a : BlockIndex => a.1.graph.m)
    (i := fun a : BlockIndex => a.2)
    (record := fun (a : BlockIndex) (e : E a.1.graph) => setWord (a.1.graph.bankBlockMask a.1.labels e)) raw.right.right

private def blockLabels : WordQuery cachedBlockWord
    (fun a => setWord (a.1.graph.induceEdges a.1.labels (a.1.graph.bankBlockMask a.1.labels a.2))) :=
  let raw := WordQuery.id cachedBlockWord
  let base := raw.right.left
  (base.left.pair (base.right.pair cachedBlockMask)).mapOutput Machine.induceEdgeMask (fun a =>
    Machine.runs_induceEdgeMask a.1.graph a.1.labels _)

private def isBlockOwner : WordQuery cachedBlockWord (fun a => [decide (a.2 ∈ a.1.graph.blockOwnerLabels a.1.labels)]) :=
  let raw := WordQuery.id cachedBlockWord
  ((raw.left.pair blockLabels).mapOutput Machine.firstSelectedBit (fun a => Machine.runs_firstSelectedBit _ a.2)).castOutput
    (fun a => by
      congr 1
      apply decide_eq_decide.mpr
      refine ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp h.1).1,h⟩,fun h => (mem_filter.mp h).2⟩)

private def blockOwners : WordQuery blockDataWord (fun a => setWord (a.graph.blockOwnerLabels a.labels)) :=
  let raw := WordQuery.id blockDataWord
  let m := raw.left.pipe seedLabelTicks
  ((m.pair raw).writeMask (n := fun a => a.graph.m) (dataWord := blockDataWord)
    (p := fun a (e : E a.graph) => e ∈ a.graph.blockOwnerLabels a.labels) isBlockOwner).castOutput
    (fun a => by congr 1; ext e; simp)

private def ownerDataWord (a : SeedData) : Word := frameWord (blockDataWord a) (setWord (a.graph.blockOwnerLabels a.labels))

private def ownerData : WordQuery SeedData.word ownerDataWord :=
  blockData.pair (blockData.pipe blockOwners)

end WeightedECSS.Bank
