module

public import Solution.Banks.CycleMaterialization
public import Solution.Banks.SeedSearch
public import Solution.Banks.MaskVerticesEncoding
import all Solution.Banks.SeedEncoding
import Solution.Graph.ForestScanMachine
import Solution.Graph.PathEncoding
import Solution.Machines.MaskOperations
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Emit the selected cycle's physical labels and vertex mask. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def noCycleLabels : WordQuery SeedInput.word (fun a => setWord (∅ : Edges a.data.graph)) :=
  seedBase.right.mapOutput (Machine.mapWord (fun _ => [false]) []) fun a => by
    simpa only [List.append_nil,← List.map_eq_flatMap,List.map_const',setWord,List.length_ofFn,
      notMem_empty,decide_false,List.ofFn_const] using Machine.runs_mapWord (fun _ => [false]) [] (setWord a.data.labels)

private def returnForest : WordQuery SeedInput.word
    (fun a => setWord (a.data.graph.cycleReturnForest a.data.labels a.v a.w)) :=
  (seedBase.left.pair (returnLabels.pair noCycleLabels)).mapOutput Machine.forestScan fun a =>
    Machine.runs_forestScan a.data.graph (seedReturnLabels a) ∅

private def returnPath : WordQuery SeedInput.word
    (fun a => setWord (a.data.graph.path (a.data.graph.cycleReturnForest a.data.labels a.v a.w) a.z a.u)) :=
  ((seedPosition 3).pair ((seedPosition 0).pair (seedBase.left.pair returnForest))).mapOutput
    Machine.pathMaskAt fun a => by
      simpa only [seed_at_zero,seed_at_three] using
        Machine.runs_pathMaskAt a.data.graph (a.data.graph.cycleReturnForest a.data.labels a.v a.w) a.z a.u

private def seedUnion {A B : (a : SeedInput) → Edges a.data.graph}
    (l : WordQuery SeedInput.word (fun a => setWord (A a))) (r : WordQuery SeedInput.word (fun a => setWord (B a))) :
    WordQuery SeedInput.word (fun a => setWord (A a ∪ B a)) :=
  (l.pair r).mapOutput (Machine.zipMasks (· || ·)) fun a => by
    have h := Machine.runs_zipMasks (· || ·) (setWord (A a)) (setWord (B a)) (by simp only [setWord,List.length_ofFn])
    rwa [zipMasks_setWord (· || ·) (A a) (B a) (A a ∪ B a) (fun e => by simp only [mem_union,Bool.decide_or])] at h

private def cycleEdges : WordQuery SeedInput.word
    (fun a => setWord (a.data.graph.seedCycleMask a.data.labels a.u a.v a.w a.z)) :=
  (seedUnion (seedUnion (seedUnion (sharedLabel 0 1) (sharedLabel 1 2)) (sharedLabel 2 3)) returnPath).castOutput
    (fun _ => by simp only [seedCycleMask,sharedBank,seed_at_zero,seed_at_one,seed_at_two,seed_at_three])

private def cycleVertices : WordQuery SeedInput.word
    (fun a => setWord (a.data.graph.activeVertices (a.data.graph.seedCycleMask a.data.labels a.u a.v a.w a.z))) :=
  (seedBase.left.pair cycleEdges).mapOutput Machine.activeVerticesMask fun a =>
    Machine.runs_activeVerticesMask a.data.graph _

private def encodeCycle : WordQuery SeedInput.word (fun a =>
    let K := a.data.graph.seedCycleMask a.data.labels a.u a.v a.w a.z
    frameWord (setWord K) (setWord (a.data.graph.activeVertices K))) :=
  cycleEdges.pair cycleVertices

end WeightedECSS.Bank
