module

public import Solution.Graph.PathDegreeWords
public import Solution.Machines.NaturalQueries
public import Solution.Machines.MaskMinimum
public import Solution.Paths.ChainCover
import Solution.Graph.ComponentEncoding
import Solution.Graph.ExteriorEncoding
import Solution.Graph.PathEncoding

/-! Compute component membership and terminal ranks from a path endpoint. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

abbrev PathRoot := (a : MarkedInput) × V a.1

@[expose] def pathRootContext (a : MarkedInput) : Word :=
  frameWord (markedInput a) (frameWord (List.replicate a.1.n true)
    (frameWord (setWord (degreeOne a.1 a.2))
      (frameWord (setWord (a.1.terminals univ)) (wordBatch (List.ofFn fun v : V a.1 => setWord (a.1.component a.2 v))))))

def readPathRootContext : WordQuery markedInput pathRootContext :=
  let fields := WordQuery.id markedInput
  let terminals := fields.left.pipe (terminalMask.reindex (fun a : MarkedInput => a.1))
  let comps := (fields.left.append fields.right).mapOutput Machine.markedComponentMasks fun a =>
    Machine.runs_markedComponentMasks a.1 a.2
  fields.pair (markedVertexWidth.pair (degreeOneMask.pair (terminals.pair comps)))

@[expose] def pathRootWord (x : PathRoot) : Word :=
  frameWord (List.replicate x.2.val true) (pathRootContext x.1)

@[expose] def pathRootIsFirst (x : PathRoot) : Prop :=
  firstSelected (x.1.1.component x.1.2 x.2 ∩ degreeOne x.1.1 x.1.2) x.2

private def rootComponent : WordQuery pathRootWord (fun x => setWord (x.1.1.component x.1.2 x.2)) :=
  let fields := WordQuery.id pathRootWord
  fields.left.batchLookup fields.right.right.right.right.right

def pathRootFirst : WordQuery pathRootWord (fun x => [decide (pathRootIsFirst x)]) :=
  let fields := WordQuery.id pathRootWord
  let flags := rootComponent.intersectMask fields.right.right.right.left
  (fields.left.pair flags).mapOutput Machine.firstSelectedBit fun x =>
    Machine.runs_firstSelectedBit (x.1.1.component x.1.2 x.2 ∩ degreeOne x.1.1 x.1.2) x.2

@[expose] def rootTerminals (x : PathRoot) : Shore x.1.1 :=
  x.1.1.terminals (x.1.1.component x.1.2 x.2)

private def rootTerminalMask : WordQuery pathRootWord (fun x => setWord (rootTerminals x)) :=
  let terminal := (WordQuery.id pathRootWord).right.right.right.right.left
  (rootComponent.intersectMask terminal).castOutput fun x => by
    congr 1
    ext v
    simp only [rootTerminals,Graph.terminals,mem_inter,mem_filter,mem_univ,true_and]

@[expose] def rootDistance (x : PathRoot) (v : V x.1.1) : ℕ := (x.1.1.path x.1.2 x.2 v).card

private def distanceWord (x : (a : PathRoot) × V a.1.1) : Word := frameWord (List.replicate x.2.val true) (pathRootWord x.1)

private def readDistance : WordQuery distanceWord (fun x => natWord (rootDistance x.1 x.2)) :=
  let fields := WordQuery.id distanceWord
  let mask : WordQuery distanceWord (fun x => setWord (x.1.1.1.path x.1.1.2 x.1.2 x.2)) :=
    (fields.right.left.pair (fields.left.pair fields.right.right.left)).mapOutput Machine.pathMaskAt fun x =>
      Machine.runs_pathMaskAt x.1.1.1 x.1.1.2 x.1.2 x.2
  mask.countMask

private def rootDistances : WordQuery pathRootWord (fun x => wordBatch (List.ofFn fun v => natWord (rootDistance x v))) :=
  let size := (WordQuery.id pathRootWord).right.right.left
  WordQuery.indexedFramed (n := fun x : PathRoot => x.1.1.n) (dataWord := pathRootWord)
    (entry := fun x v => natWord (rootDistance x v)) (size.pair (WordQuery.id pathRootWord)) readDistance

private def rankContext (x : PathRoot) : Word :=
  frameWord (List.replicate x.1.1.n true)
    (frameWord (setWord (rootTerminals x)) (wordBatch (List.ofFn fun v => natWord (rootDistance x v))))

private def rankData : WordQuery pathRootWord rankContext :=
  let size := (WordQuery.id pathRootWord).right.right.left
  size.pair (rootTerminalMask.pair rootDistances)

private abbrev RankVertex := (a : PathRoot) × V a.1.1

private def rankVertexWord (x : RankVertex) : Word := frameWord (List.replicate x.2.val true) (rankContext x.1)

@[expose] def rootTerminalRank (x : PathRoot) (v : V x.1.1) : ℕ :=
  terminalRank x.1.1 (x.1.1.component x.1.2 x.2) (rootDistance x) v

private def earlierWord (x : (a : RankVertex) × V a.1.1.1) : Word :=
  frameWord (List.replicate x.2.val true) (rankVertexWord x.1)

private def earlierTerm (x : RankVertex) (u : V x.1.1.1) : Prop :=
  u ∈ rootTerminals x.1 ∧ rootDistance x.1 u < rootDistance x.1 x.2

private def earlierQuery : WordQuery earlierWord (fun x => [decide (earlierTerm x.1 x.2)]) :=
  let fields := WordQuery.id earlierWord
  let table := fields.right.right.right.right
  let mask := fields.right.right.right.left
  let before := fields.left.batchLookup table
  let target := fields.right.left.batchLookup table
  ((fields.left.maskBit mask).andBit (before.compareNat target)).castOutput fun x => by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rfl

private def rankVertex : WordQuery rankVertexWord (fun x => List.replicate (rootTerminalRank x.1 x.2) true) :=
  let size := (WordQuery.id rankVertexWord).right.left
  let mask := WordQuery.writeMask (n := fun x : RankVertex => x.1.1.1.n) (dataWord := rankVertexWord)
    (p := earlierTerm) (size.pair (WordQuery.id rankVertexWord)) earlierQuery
  mask.unaryCountMask.castOutput fun x => by
    have he : (univ : Shore x.1.1.1).filter (earlierTerm x) =
        (rootTerminals x.1).filter (fun v => rootDistance x.1 v < rootDistance x.1 x.2) := by
      ext v
      simp only [earlierTerm,mem_filter,mem_univ,true_and]
    exact congrArg (fun s : Shore x.1.1.1 => List.replicate s.card true) he

def rootRanks : WordQuery pathRootWord (fun x => wordBatch (List.ofFn fun v => List.replicate (rootTerminalRank x v) true)) :=
  let size := rankData.left
  WordQuery.indexedFramed (n := fun x : PathRoot => x.1.1.n) (dataWord := rankContext)
    (entry := fun x v => List.replicate (rootTerminalRank x v) true) (size.pair rankData) rankVertex

def pathRootTerminals : WordQuery pathRootWord (fun x => setWord (rootTerminals x)) := rootTerminalMask

end BoundedWeights
