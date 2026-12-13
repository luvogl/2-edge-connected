module

public import Solution.Assembly.StateIndices
public import Solution.Assembly.SmallMasks
import Solution.Machines.RecordProducts
import Solution.Machines.SelectionQueries
import Solution.Machines.UnaryArithmetic
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Mathlib.Tactic

/-! List all candidate state keys in increasing cluster cardinality.
Each key carries an empty purchase mask so an inserted state fits
within the fold's input-length bound. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly.AssemblyBase
open Graph

variable (a : AssemblyBase)

@[reducible, expose] def rows : List (Shore a.G) := a.G.hierarchyRows a.d

@[reducible, expose] def exits : List (Edges a.G) := smallMasks a.G.m 2

@[expose] def atSize (k : ℕ) : List (StateKey a.G) :=
  (a.rows.filter (fun F => decide (F.card = k))).flatMap
    (fun F => a.exits.map (fun X => ⟨F,X⟩))

@[expose] def schedule : List (StateKey a.G) :=
  (List.finRange (a.G.n+1)).flatMap (fun i => a.atSize i.val)

lemma atSize_mem {k : ℕ} {key : StateKey a.G} :
    key ∈ a.atSize k ↔ key.cluster ∈ a.G.clusters a.d ∧ key.cluster.card = k ∧ key.exits.card ≤ 2 := by
  refine ⟨?_,?_⟩
  · intro hm
    obtain ⟨F,hF,h⟩ := List.mem_flatMap.mp hm
    obtain ⟨X,hX,rfl⟩ := List.mem_map.mp h
    obtain ⟨hF,hC⟩ := List.mem_filter.mp hF
    exact ⟨(a.G.mem_hierarchyRows a.d F).mp hF,of_decide_eq_true hC,mem_smallMasks.mp hX⟩
  · rintro ⟨hC,hCard,hX⟩
    exact List.mem_flatMap.mpr ⟨key.cluster,List.mem_filter.mpr
      ⟨(a.G.mem_hierarchyRows a.d _).mpr hC,decide_eq_true hCard⟩,List.mem_map.mpr
        ⟨key.exits,mem_smallMasks.mpr hX,by cases key; rfl⟩⟩

lemma schedule_cluster {key : StateKey a.G} (h : key ∈ a.schedule) : key.cluster ∈ a.G.clusters a.d := by
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
  exact (a.atSize_mem.mp hk).1

@[reducible, expose] def paddedKey {G : Graph} (k : StateKey G) : Word :=
  frameWord k.word (batchEntryWord (stateEntry (k.state ∅)))

@[reducible, expose] def scheduleData : Word :=
  frameWord (List.replicate (a.G.n+1) true)
    (frameWord (wordBatch (a.exits.map setWord))
      (frameWord (setWord (∅ : Edges a.G)) (wordBatch (a.rows.map setWord))))

private def hierarchyArgs : WordQuery parsed (fun a =>
    (⟨a.G,a.d,a.hd⟩ : HierarchyInput).word) :=
  let raw := WordQuery.id parsed
  (raw.left.pair raw.right.left).castOutput fun a => by
    simp only [HierarchyInput.word,guideWord,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

private def scheduleDataQuery : WordQuery parsed scheduleData :=
  let raw := WordQuery.id parsed
  let G := raw.left
  let n := G.vertexTicks (G := fun a : AssemblyBase => a.G)
  let m := G.edgeTicks (G := fun a : AssemblyBase => a.G)
  let full : WordQuery parsed (fun a => setWord (univ : Edges a.G)) := m.univMask
  let empty := (full.diffMask full).castOutput (right := fun a => setWord (∅ : Edges a.G))
    (fun _ => by rw [sdiff_self,bot_eq_empty])
  let lists := m.pipe ((enumerateSmallMasks 2).reindex (fun a : AssemblyBase => a.G.m))
  let rowsQ := hierarchyArgs.pipe (HierarchyInput.enumerate.reindex (fun a : AssemblyBase => ⟨a.G,a.d,a.hd⟩))
  n.nextTicks.pair (lists.pair (empty.pair rowsQ))

private abbrev Layer := (a : AssemblyBase) × Fin (a.G.n+1)

@[reducible] private def layerWord (r : Layer) : Word :=
  frameWord (List.replicate r.2.val true) r.1.scheduleData

private abbrev ClusterJob := (r : Layer) × Shore r.1.G

@[reducible] private def clusterJob (r : ClusterJob) : Word := frameWord (setWord r.2) (layerWord r.1)

private abbrev KeyJob := (r : ClusterJob) × Edges r.1.1.G

@[reducible] private def keyJob (r : KeyJob) : Word :=
  frameWord (setWord r.2) (frameWord (setWord r.1.2) (setWord (∅ : Edges r.1.1.1.G)))

private def keyQuery : WordQuery keyJob (fun r => batchEntryWord (paddedKey (⟨r.1.2,r.2⟩ : StateKey r.1.1.1.G))) :=
  let raw := WordQuery.id keyJob
  let key := raw.right.left.pair raw.left
  let blank := (raw.right.left.pair (raw.left.pair raw.right.right)).frame
  (key.pair blank).frame

private def allExits : WordQuery clusterJob (fun r => wordBatch
    (r.1.1.exits.map fun X => paddedKey (⟨r.2,X⟩ : StateKey r.1.1.G))) :=
  let raw := WordQuery.id clusterJob
  let empty : WordQuery clusterJob (fun r => setWord (∅ : Edges r.1.1.G)) := raw.right.right.right.right.left
  let lists := raw.right.right.right.left
  ((raw.left.pair empty).pair lists).mapOutput (Machine.mapSharedRecords keyQuery.machine) fun r => by
    have h := Machine.runs_mapSharedRecords keyQuery.machine (frameWord (setWord r.2) (setWord (∅ : Edges r.1.1.G)))
      r.1.1.exits setWord (fun X => batchEntryWord (paddedKey (⟨r.2,X⟩ : StateKey r.1.1.G))) (fun X _ =>
        keyQuery.runs ⟨r,X⟩)
    simpa only [wordBatch,List.flatMap_map,Function.comp_def] using h

private def clusterKeys : WordQuery clusterJob (fun r => if r.2.card = r.1.2.val then
    wordBatch (r.1.1.exits.map fun X => paddedKey (⟨r.2,X⟩ : StateKey r.1.1.G)) else []) :=
  let raw := WordQuery.id clusterJob
  let matched := raw.left.maskTicks.natValue.eqNat raw.right.left.natValue
  (matched.choose allExits (WordQuery.const clusterJob [])).castOutput fun r => by simp only [decide_eq_true_eq]

private def layerQuery : WordQuery layerWord (fun r => wordBatch ((r.1.atSize r.2.val).map paddedKey)) :=
  let raw := WordQuery.id layerWord
  (raw.pair raw.right.right.right.right).mapOutput (Machine.mapSharedRecords clusterKeys.machine) fun r => by
    have h := Machine.runs_mapSharedRecords clusterKeys.machine (layerWord r) r.1.rows setWord
      (fun F => if F.card = r.2.val then wordBatch (r.1.exits.map fun X => paddedKey (⟨F,X⟩ : StateKey r.1.G)) else [])
      (fun F _ => clusterKeys.runs ⟨r,F⟩)
    have hEq : r.1.rows.flatMap
        (fun F => if F.card = r.2.val then wordBatch (r.1.exits.map fun X => paddedKey (⟨F,X⟩ : StateKey r.1.G)) else []) =
        wordBatch ((r.1.atSize r.2.val).map paddedKey) := by
      unfold atSize wordBatch
      generalize r.1.rows = l
      induction l with
      | nil => rfl
      | cons F L ih =>
        by_cases he : F.card = r.2.val <;> simp [he,ih,Function.comp_def]
    rwa [hEq] at h

def scheduleQuery : WordQuery parsed (fun a => wordBatch (a.schedule.map paddedKey)) :=
  let raw := WordQuery.id scheduleData
  scheduleDataQuery.pipe (((raw.left.pair raw).indexed (dataWord := scheduleData)
    (entry := fun a i => wordBatch ((a.atSize i.val).map paddedKey)) layerQuery).castOutput
      (fun a => by
        unfold schedule wordBatch
        rw [List.map_flatMap,List.flatMap_assoc]
        simp only [List.flatMap_def,List.map_ofFn,List.finRange,Function.comp_def]))

end WeightedECSS.Assembly.AssemblyBase
