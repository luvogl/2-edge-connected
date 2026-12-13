module

public import Solution.Banks.PhysicalSeeds
public import Solution.Machines.QueryFields
import Solution.Exchanges.ScanCuts
import Solution.Graph.JoinEncoding
import Solution.Machines.BitFolds
import Solution.Machines.ComponentMasks
import Solution.Machines.GraphHeader
import Solution.Machines.MaskOperations
import Solution.Paths.InducedMask
import Mathlib.Tactic

/-! Test a proposed cycle seed using the quotient's physical masks. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private structure SeedData where
  graph : Graph
  labels : Edges graph

private def SeedData.word (a : SeedData) : Word := frameWord (graphWord a.graph) (setWord a.labels)

private def seedVertexTicks : WordQuery SeedData.word (fun a => List.replicate a.graph.n true) :=
  (WordQuery.id SeedData.word).left.mapOutput Machine.takeUnaryPrefix fun a => by
    simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix a.graph.n _

private structure SeedInput where
  data : SeedData
  u : V data.graph
  v : V data.graph
  w : V data.graph
  z : V data.graph

private def SeedInput.record (a : SeedInput) (tail : Word := []) : Word :=
  frameWord (List.replicate a.z.val true) (frameWord (List.replicate a.w.val true)
    (frameWord (List.replicate a.v.val true) (frameWord (List.replicate a.u.val true) tail)))

private def SeedInput.word (a : SeedInput) : Word := a.record a.data.word

private def SeedInput.at (a : SeedInput) (i : Fin 4) : V a.data.graph :=
  Fin.cases a.u (Fin.cases a.v (Fin.cases a.w (fun _ => a.z))) i

@[simp] private theorem seed_at_zero (a : SeedInput) : a.at 0 = a.u := rfl
@[simp] private theorem seed_at_one (a : SeedInput) : a.at 1 = a.v := rfl
@[simp] private theorem seed_at_two (a : SeedInput) : a.at 2 = a.w := rfl
@[simp] private theorem seed_at_three (a : SeedInput) : a.at 3 = a.z := rfl

private def seedPosition (i : Fin 4) : WordQuery SeedInput.word (fun a => List.replicate (a.at i).val true) := by
  let raw := WordQuery.id SeedInput.word
  cases i using Fin.cases with
  | zero => exact raw.right.right.right.left
  | succ i =>
    cases i using Fin.cases with
    | zero => exact raw.right.right.left
    | succ i =>
      cases i using Fin.cases with
      | zero => exact raw.right.left
      | succ _ => exact raw.left

private def seedBase : WordQuery SeedInput.word (SeedData.word ∘ SeedInput.data) :=
  (WordQuery.id SeedInput.word).right.right.right.right

private def seedSingleton (i : Fin 4) : WordQuery SeedInput.word (fun a => setWord ({a.at i} : Shore a.data.graph)) :=
  let n := seedBase.pipe (seedVertexTicks.reindex SeedInput.data)
  let width := n.pair (WordQuery.const SeedInput.word [])
  ((seedPosition i).pair width).mapOutput Machine.singletonMask (fun a => Machine.runs_singletonMask (a.at i) [])

private def seedCut (i : Fin 4) : WordQuery SeedInput.word
    (fun a => setWord (a.data.graph.cut a.data.labels {a.at i})) :=
  (seedBase.left.pair ((seedSingleton i).pair seedBase.right)).mapOutput Machine.scanCutMask
    (fun a => Machine.runs_scanCutMask a.data.graph {a.at i} a.data.labels)

private def seedDistinct (i j : Fin 4) : WordQuery SeedInput.word (fun a => [decide (a.at i ≠ a.at j)]) :=
  (((seedPosition i).natValue.eqNat (seedPosition j).natValue).notBit).castOutput fun _ => by congr 1

private def sharedLabel (i j : Fin 4) : WordQuery SeedInput.word
    (fun a => setWord (a.data.graph.cut a.data.labels {a.at i} ∩ a.data.graph.cut a.data.labels {a.at j})) :=
  ((seedCut i).pair (seedCut j)).mapOutput (Machine.zipMasks (· && ·)) fun a => by
    let A := a.data.graph.cut a.data.labels {a.at i}
    let B := a.data.graph.cut a.data.labels {a.at j}
    have h := Machine.runs_zipMasks (· && ·) (setWord A) (setWord B) (by simp only [setWord,List.length_ofFn])
    rwa [zipMasks_setWord (· && ·) A B (A ∩ B) (fun e => by simp only [mem_inter,Bool.decide_and])] at h

private theorem any_setWord {n : ℕ} (S : Finset (Fin n)) :
    (setWord S).any id = decide S.Nonempty := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,id_eq,decide_eq_true_eq,setWord,List.mem_ofFn]
  exact ⟨fun ⟨b,⟨i,hi⟩,hb⟩ => ⟨i,of_decide_eq_true (hi.trans hb)⟩,
    fun ⟨i,hi⟩ => ⟨true,⟨i,decide_eq_true hi⟩,rfl⟩⟩

private def seedAdjacent (i j : Fin 4) : WordQuery SeedInput.word
    (fun a => [decide ((a.data.graph.simpleMask a.data.labels).Adj (a.at i) (a.at j))]) :=
  let adjacent : WordQuery SeedInput.word (fun a => [decide
      (a.data.graph.cut a.data.labels {a.at i} ∩ a.data.graph.cut a.data.labels {a.at j}).Nonempty]) :=
    (sharedLabel i j).mapOutput Machine.anyBit (fun a => by
      rw [← any_setWord]
      exact Machine.runs_anyBit _)
  ((seedDistinct i j).andBit adjacent).castOutput fun a => by
    congr 1
    rw [← Bool.decide_and]
    exact decide_eq_decide.mpr (a.data.graph.simpleMask_adj_iff_cuts a.data.labels (a.at i) (a.at j)).symm

private def avoidMiddle : WordQuery SeedInput.word (fun a => setWord (({a.v,a.w} : Shore a.data.graph)ᶜ)) :=
  ((seedSingleton 1).pair (seedSingleton 2)).mapOutput (Machine.zipMasks (fun a b => !(a || b))) fun a => by
    have h := Machine.runs_zipMasks (fun a b => !(a || b)) (setWord ({a.v} : Shore a.data.graph))
      (setWord ({a.w} : Shore a.data.graph)) (by simp only [setWord,List.length_ofFn])
    rwa [zipMasks_setWord _ _ _ ({a.v,a.w} : Shore a.data.graph)ᶜ (fun u => by
      rw [← Bool.decide_or,← decide_not]
      exact decide_eq_decide.mpr (by simp only [mem_singleton,mem_compl,mem_insert]))] at h

private def seedReturnLabels (a : SeedInput) : Edges a.data.graph :=
  a.data.graph.induceEdges a.data.labels ({a.v,a.w} : Shore a.data.graph)ᶜ

private def returnLabels : WordQuery SeedInput.word (fun a => setWord (seedReturnLabels a)) :=
  (seedBase.left.pair (seedBase.right.pair avoidMiddle)).mapOutput Machine.induceEdgeMask fun a =>
    Machine.runs_induceEdgeMask a.data.graph a.data.labels _

private def seedReturn : WordQuery SeedInput.word (fun a => [decide (a.data.graph.joined (seedReturnLabels a) a.z a.u)]) :=
  ((seedPosition 3).pair ((seedPosition 0).pair (seedBase.left.pair returnLabels))).mapOutput Machine.graphJoin fun a => by
    simpa only [Graph.mem_component_iff,seed_at_zero,seed_at_three] using
      Machine.runs_graphJoin a.data.graph (seedReturnLabels a) a.z a.u

private def seedTest : WordQuery SeedInput.word
    (fun a => [decide (a.data.graph.bankSeed a.data.labels a.u a.v a.w a.z)]) :=
  ((((seedAdjacent 0 1).andBit (seedAdjacent 1 2)).andBit (seedAdjacent 2 3)).andBit
    (seedDistinct 0 3)).andBit seedReturn |>.castOutput fun a => by
      simp only [← Bool.decide_and]
      congr 1
      exact decide_eq_decide.mpr (by simp [Graph.bankSeed,seedReturnLabels,and_assoc])

end WeightedECSS.Bank
