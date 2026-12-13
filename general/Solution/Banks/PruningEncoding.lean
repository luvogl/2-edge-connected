module

public import Solution.Banks.BlockEncoding
public import Solution.Banks.PrunedMasks
import all Solution.Banks.BlockEncoding
import all Solution.Banks.SeedEncoding
import Solution.Machines.FlagCounts
import Solution.Machines.MaskOperations
import Solution.Machines.MaskRanks
import Solution.Machines.MaskTests
import Mathlib.Tactic

/-! Count block incidences and write the mask of the surviving paths. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private abbrev VertexIndex := (a : SeedData) × V a.graph
private def vertexIndexWord (a : VertexIndex) : Word :=
  frameWord (List.replicate a.2.val true) (ownerDataWord a.1)

private abbrev IncidenceIndex := (v : VertexIndex) × E v.1.graph
private def incidenceIndexWord (a : IncidenceIndex) : Word :=
  frameWord (List.replicate a.2.val true) (vertexIndexWord a.1)

private def incidentBlock (a : IncidenceIndex) : BlockIndex := ⟨a.1.1,a.2⟩

private def incidenceBit : WordQuery incidenceIndexWord (fun a =>
    [decide (a.2 ∈ a.1.1.graph.bankIncidences a.1.1.labels a.1.2)]) :=
  let raw := WordQuery.id incidenceIndexWord
  let owner := raw.left.maskBit raw.right.right.right
  let block := (raw.left.pair raw.right.right.left).pipe (cachedBlockMask.reindex incidentBlock)
  (owner.andBit (raw.right.left.maskBit block)).castOutput fun a => by
    congr 1
    rw [← Bool.decide_and]
    exact decide_eq_decide.mpr (by simp only [bankIncidences,mem_filter,incidentBlock])

private def incidenceMask : WordQuery vertexIndexWord (fun a => setWord (a.1.graph.bankIncidences a.1.labels a.2)) :=
  let raw := WordQuery.id vertexIndexWord
  let m := raw.right.left.left.pipe (seedLabelTicks.reindex Sigma.fst)
  ((m.pair raw).writeMask (n := fun a => a.1.graph.m) (dataWord := vertexIndexWord)
    (p := fun a (e : E a.1.graph) => e ∈ a.1.graph.bankIncidences a.1.labels a.2) incidenceBit).castOutput
    (fun a => by congr 1; ext e; simp)

private def countMask {X : Type} {input : X → Word} {n : X → ℕ} {S : (a : X) → Finset (Fin (n a))}
    (q : WordQuery input (fun a => setWord (S a))) : WordQuery input (fun a => natWord (S a).card) :=
  q.mapOutput Machine.countFlags fun a => by
    simpa only [setWord_countP] using Machine.runs_countFlags (setWord (S a))

private def highIncidenceBit (k : ℕ) : WordQuery vertexIndexWord
    (fun a => [decide (k < (a.1.graph.bankIncidences a.1.labels a.2).card)]) :=
  (WordQuery.const vertexIndexWord (natWord k)).compareNat (countMask incidenceMask)

private def highIncidence (k : ℕ) : WordQuery ownerDataWord
    (fun a => setWord (univ.filter fun v => k < (a.graph.bankIncidences a.labels v).card)) :=
  let raw := WordQuery.id ownerDataWord
  let n := raw.left.left.pipe seedVertexTicks
  (n.pair raw).writeMask (n := fun a => a.graph.n) (dataWord := ownerDataWord)
    (p := fun a (v : V a.graph) => k < (a.graph.bankIncidences a.labels v).card) (highIncidenceBit k)

private def artMask : WordQuery ownerDataWord (fun a => setWord (a.graph.articulationMask a.labels)) :=
  (highIncidence 1).castOutput fun _ => by congr 1

private def highMask : WordQuery ownerDataWord (fun a => setWord (a.graph.branchMask a.labels)) :=
  (highIncidence 2).castOutput fun _ => by congr 1

private def spineDataWord (a : SeedData) : Word :=
  frameWord (blockDataWord a) (frameWord (setWord (a.graph.articulationMask a.labels)) (setWord (a.graph.branchMask a.labels)))

private def spineData : WordQuery SeedData.word spineDataWord :=
  let raw := WordQuery.id ownerDataWord
  ownerData.pipe (raw.left.pair (artMask.pair highMask))

private def spineIndexWord (a : BlockIndex) : Word :=
  frameWord (List.replicate a.2.val true) (spineDataWord a.1)

private def spineIndex : WordQuery spineIndexWord cachedBlockWord :=
  let raw := WordQuery.id spineIndexWord
  raw.left.pair raw.right.left

private def spineBlock : WordQuery spineIndexWord (fun a => setWord (a.1.graph.bankBlockMask a.1.labels a.2)) :=
  spineIndex.pipe cachedBlockMask

private def blockArt : WordQuery spineIndexWord
    (fun a => setWord (a.1.graph.bankBlockMask a.1.labels a.2 ∩ a.1.graph.articulationMask a.1.labels)) :=
  let raw := WordQuery.id spineIndexWord
  (spineBlock.pair raw.right.right.left).mapOutput (Machine.zipMasks (· && ·)) fun a => by
    let B := a.1.graph.bankBlockMask a.1.labels a.2
    let A := a.1.graph.articulationMask a.1.labels
    have h := Machine.runs_zipMasks (· && ·) (setWord B) (setWord A) (by simp only [setWord,List.length_ofFn])
    rwa [zipMasks_setWord (· && ·) B A (B ∩ A) (fun v => by simp only [mem_inter,Bool.decide_and])] at h

private def keepBlock : WordQuery spineIndexWord (fun a => [decide (a.1.graph.keptBlockLabel a.1.labels a.2)]) :=
  let raw := WordQuery.id spineIndexWord
  let two := (countMask blockArt).eqNat (WordQuery.const spineIndexWord (natWord 2))
  let dis := (spineBlock.pair raw.right.right.right).mapOutput Machine.disjointMasks
    (fun a => Machine.runs_disjointMasks (a.1.graph.bankBlockMask a.1.labels a.2) (a.1.graph.branchMask a.1.labels))
  (two.andBit dis).castOutput fun _ => by
    congr 1
    rw [← Bool.decide_and]
    exact decide_eq_decide.mpr Iff.rfl

private def openBlock : WordQuery spineIndexWord (fun a => [decide (a.1.graph.openedBlockLabel a.1.labels a.2)]) :=
  let raw := WordQuery.id spineIndexWord
  let ends := (raw.left.pair raw.right.left.left).pipe blockEndpoints
  let art := raw.right.right.left
  let lo := ends.left.maskBit art
  let hi := ends.right.maskBit art
  let two := (countMask spineBlock).eqNat (WordQuery.const spineIndexWord (natWord 2))
  (two.orBit (lo.notBit.orBit hi.notBit)).castOutput fun _ => by
    congr 1
    rw [← decide_not,← decide_not,← Bool.decide_or,← Bool.decide_or]
    exact decide_eq_decide.mpr Iff.rfl

private def survivesPruning : WordQuery spineIndexWord (fun a => [decide (a.2 ∈ a.1.graph.prunedBanks a.1.labels)]) :=
  let raw := WordQuery.id spineIndexWord
  let present := raw.left.maskBit raw.right.left.left.right
  (present.andBit (keepBlock.andBit openBlock)).castOutput fun _ => by
    congr 1
    rw [← Bool.decide_and,← Bool.decide_and]
    exact decide_eq_decide.mpr (by simp only [prunedBanks,mem_filter])

private def prunedMask : WordQuery spineDataWord (fun a => setWord (a.graph.prunedBanks a.labels)) :=
  let raw := WordQuery.id spineDataWord
  let m := raw.left.left.pipe seedLabelTicks
  ((m.pair raw).writeMask (n := fun a => a.graph.m) (dataWord := spineDataWord)
    (p := fun a (e : E a.graph) => e ∈ a.graph.prunedBanks a.labels) survivesPruning).castOutput
    (fun a => by congr 1; ext e; simp)

private def pruneToPaths : WordQuery SeedData.word (fun a => setWord (a.graph.prunedBanks a.labels)) :=
  spineData.pipe prunedMask

end WeightedECSS.Bank
