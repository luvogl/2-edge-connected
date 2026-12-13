module

public import Solution.Terminal.RecordTable
import all Solution.Terminal.Records
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.Determinism
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.QueryFields
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! Parse terminal inputs into the graph, guide, label mask, and ordered block records. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

theorem terminalRecord_injective (G : Graph) (T : G.Terminal) : Function.Injective (G.terminalRecord T) := by
  intro u v he
  apply setWord_injective
  have h (s : Shore G) : (G.terminalRecord T s).take G.n = setWord s := by
    have hLen : (setWord s).length = G.n := by simp [setWord]
    unfold Graph.terminalRecord
    exact List.take_left' hLen
  rw [← h u,← h v,he]

@[expose] def terminalLE (G : Graph) (T : G.Terminal) (v w : Shore G) : Prop :=
  G.terminalRecord T v ≤ G.terminalRecord T w

instance (G : Graph) (T : G.Terminal) : Std.Antisymm (terminalLE G T) :=
  ⟨fun _ _ h h' => terminalRecord_injective G T (le_antisymm h h')⟩

instance (G : Graph) (T : G.Terminal) : Std.Total (terminalLE G T) :=
  ⟨fun v w => le_total (G.terminalRecord T v) (G.terminalRecord T w)⟩

instance (G : Graph) (T : G.Terminal) : IsTrans (Shore G) (terminalLE G T) :=
  ⟨fun _ _ _ => le_trans⟩

@[expose] def Graph.orderedTerminals (G : Graph) (T : G.Terminal) : List (Shore G) :=
  T.blocks.sort (terminalLE G T)

theorem Graph.orderedTerminals_mem (G : Graph) (T : G.Terminal) (v : Shore G) :
    v ∈ G.orderedTerminals T ↔ v ∈ T.blocks := by
  unfold orderedTerminals
  exact Finset.mem_sort _

theorem Graph.orderedTerminals_nodup (G : Graph) (T : G.Terminal) : (G.orderedTerminals T).Nodup := by
  unfold orderedTerminals
  exact Finset.sort_nodup _ _

theorem Graph.orderedTerminals_length (G : Graph) (T : G.Terminal) :
    (G.orderedTerminals T).length = T.blocks.card := by
  unfold orderedTerminals
  exact Finset.length_sort _

theorem Graph.terminalWord_ordered (G : Graph) (T : G.Terminal) :
    G.terminalWord T = setWord T.labels ++ (natWord (G.orderedTerminals T).length ++
      ((G.orderedTerminals T).map (G.terminalRecord T)).flatten) := by
  let f : Shore G ↪ Word := ⟨G.terminalRecord T,terminalRecord_injective G T⟩
  have hOrder : ((G.orderedTerminals T).map (G.terminalRecord T)) =
      (T.blocks.val.map (G.terminalRecord T)).sort (· ≤ ·) := by
    unfold orderedTerminals
    exact Finset.map_sort f T.blocks _ _ (fun _ _ _ _ => Iff.rfl)
  unfold terminalWord
  have he : T.blocks.val.map (G.terminalRecord T) = T.blocks.val.map (fun v =>
      setWord v ++ natWord (T.demand v) ++ listWord (fun i => natWord i.val) (T.penalty v).coords ++
        listWord setWord (T.penalty v).cuts) := by
    congr 1
    funext v
    simp only [terminalRecord,List.append_assoc]
  rw [← he,← hOrder]
  simp only [listWord,List.length_map,List.flatten_eq_flatMap]

private def terminalRowsMachine : Machine :=
  let width := Machine.keepFrameContext
  let mark := Machine.takeFramePayload
  (width.pairOutput mark).compose ((Machine.frameRecordTable Machine.dropTerminalRecord).compose Machine.takeFramePayload)

private theorem runs_terminalRowsMachine (G : Graph) (T : G.Terminal) (hn : 0 < G.n) :
    terminalRowsMachine.runs (frameWord (List.replicate G.n true) (natWord (G.orderedTerminals T).length ++
      ((G.orderedTerminals T).map (G.terminalRecord T)).flatten))
      (wordBatch ((G.orderedTerminals T).map (G.terminalRecord T))) := by
  let xs := (G.orderedTerminals T).map (G.terminalRecord T)
  let width := List.replicate G.n true
  let raw := natWord (G.orderedTerminals T).length ++ xs.flatten
  let w := frameWord width raw
  have hSize : xs.length ≤ xs.flatten.length := by
    simp only [xs,List.length_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq]
    exact list_length_le_flatMap (G.orderedTerminals T) (G.terminalRecord T) (fun v _ => by
      simp only [Graph.terminalRecord,List.length_append,setWord,List.length_ofFn]
      omega)
  have hDrop (a : Word) (ha : a ∈ xs) (tail : Word) :
      Machine.dropTerminalRecord.runs (frameWord width (a++tail)) tail := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    exact Machine.runs_dropTerminalRecord G T v hn tail
  have h := Machine.runs_frameRecordTable Machine.dropTerminalRecord width xs []
    (by simpa only [List.append_nil] using hSize) hDrop
  have hh : xs.length = (G.orderedTerminals T).length := List.length_map _
  rw [hh,List.append_nil] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _
    (Machine.runs_keepFrameContext width raw) (Machine.runs_takeFramePayload width raw))
    (Machine.runs_compose _ _ _ _ _ h (Machine.runs_takeFramePayload [] (wordBatch xs)))

@[expose] def Graph.terminalTable (G : Graph) (T : G.Terminal) : Word :=
  wordBatch ((G.orderedTerminals T).map (G.terminalRecord T))

def Machine.parseTerminal : Machine :=
  let graph := Machine.graphPrefix
  let guide := Machine.graphGuide
  let width := graph.compose Machine.takeUnaryPrefix
  let m := Machine.edgeCount
  let terminal := Machine.dropGraphGuide
  let split := (m.pairOutput terminal).compose Machine.frameCountedPrefix
  let labels := split.compose Machine.keepFrameContext
  let rest := split.compose Machine.takeFramePayload
  let rows := (width.pairOutput rest).compose terminalRowsMachine
  graph.pairOutput (guide.pairOutput (labels.pairOutput rows))

theorem Machine.runs_parseTerminal (G : Graph) (x : Guide G) (T : G.Terminal) (hn : 0 < G.n) :
    Machine.parseTerminal.runs (graphWord G ++ (guideWord x ++ G.terminalWord T))
      (frameWord (graphWord G) (frameWord (guideWord x) (frameWord (setWord T.labels) (G.terminalTable T)))) := by
  let rest := natWord (G.orderedTerminals T).length ++ ((G.orderedTerminals T).map (G.terminalRecord T)).flatten
  let term := G.terminalWord T
  let after := guideWord x ++ term
  let w := graphWord G ++ after
  have hg := Machine.runs_graphPrefix G after
  have hx := Machine.runs_graphGuide G x term
  have hn' := Machine.runs_compose _ _ _ _ _ hg (by
    simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix G.n _)
  have he := Machine.runs_edgeCount G after
  have hTerm := Machine.runs_dropGraphGuide G x term
  have hSplit := Machine.runs_frameCountedPrefix (setWord T.labels) rest
  simp only [setWord,List.length_ofFn] at hSplit
  change Machine.frameCountedPrefix.runs (frameWord (List.replicate G.m true) (setWord T.labels ++ rest))
    (frameWord (setWord T.labels) rest) at hSplit
  have hEq : term = setWord T.labels ++ rest := G.terminalWord_ordered T
  rw [← hEq] at hSplit
  have hFields := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hTerm) hSplit
  have hLabels := Machine.runs_compose _ _ _ _ _ hFields (Machine.runs_keepFrameContext (setWord T.labels) rest)
  have hRest := Machine.runs_compose _ _ _ _ _ hFields (Machine.runs_takeFramePayload (setWord T.labels) rest)
  have hRows := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hn' hRest) (runs_terminalRowsMachine G T hn)
  exact Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hx
    (Machine.runs_pairOutput _ _ w _ _ hLabels hRows))

end WeightedECSS
