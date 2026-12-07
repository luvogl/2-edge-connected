module

public import Solution.Graph.ForestScanMachine
public import Solution.Paths.ChainLocalEncoding
import Solution.Graph.Connectivity
import Solution.Machines.ComponentMasks
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.GraphRows
import Solution.Machines.IndexedChoice
import Solution.Machines.WordTransforms
import Solution.Surplus.Choices

/-! Scan a spanning tree and choose a labelled backup for each tree edge. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

structure BackupInput where
  G : Graph
  A : Edges G
  T : Edges G
  twoVertices : 2 ≤ G.n
  feasible : G.feasible A
  tree : G.tree T

namespace BackupInput

@[expose] def word (a : BackupInput) : Word := frameWord (graphWord a.G)
  (frameWord (setWord (a.A \ a.T)) (setWord a.T))

@[expose] def options (a : BackupInput) (f : E a.G) : Edges a.G :=
  (a.A \ a.T).filter fun e => f ∈ a.G.route a.T e

theorem options_nonempty (a : BackupInput) {f : E a.G} (hf : f ∈ a.T) : (a.options f).Nonempty := by
  obtain ⟨e,he,hf⟩ := exists_backup_at a.G a.twoVertices a.feasible a.tree ⟨f,hf⟩
  exact ⟨e,mem_filter.mpr ⟨he,hf⟩⟩

@[expose] def pick (a : BackupInput) (f : E a.G) : E a.G :=
  if hf : f ∈ a.T then (a.options f).min' (a.options_nonempty hf) else f

lemma pick_spec (a : BackupInput) (f : E a.G) (hf : f ∈ a.T) :
    a.pick f ∈ a.A \ a.T ∧ f ∈ a.G.route a.T (a.pick f) := by
  rw [pick,dite_eq_left hf]
  exact mem_filter.mp (min'_mem _ _)

private def width : WordQuery word (fun a => List.replicate a.G.m true) :=
  (WordQuery.id word).left.mapOutput Machine.edgeCount fun a => by
    simpa only [List.append_nil] using Machine.runs_edgeCount a.G []

private def routeWord (a : BackupInput) := wordBatch (List.ofFn fun e : E a.G => setWord (a.G.route a.T e))

private def routes : WordQuery word routeWord :=
  let f := WordQuery.id word
  let ctx := (f.left.pair f.right.right).pair (WordQuery.const word [])
  ctx.pipe (ChainInput.routeTable.reindex (fun a : BackupInput => (⟨a.G,a.T,[]⟩ : ChainInput)))

private def recordData (a : BackupInput) : Word :=
  frameWord (List.replicate a.G.m true) (frameWord (setWord a.T) (frameWord (setWord (a.A \ a.T)) (routeWord a)))

private def recordArg : WordQuery word recordData :=
  let ctx := (WordQuery.id word).right
  width.pair (ctx.right.pair (ctx.left.pair routes))

private abbrev BackupJob := (a : BackupInput) × E a.G

private def recordWord (x : BackupJob) : Word := frameWord (List.replicate x.2.val true) (recordData x.1)

private def tryWord (y : (x : BackupJob) × E x.1.G) : Word :=
  frameWord (List.replicate y.2.val true) (recordWord y.1)

private def tryEdge : WordQuery tryWord (fun y => [decide (y.2 ∈ y.1.1.options y.1.2)]) :=
  let f := WordQuery.id tryWord
  let r := f.right.right.right.right
  let mask := f.left.maskBit r.left
  let row := f.left.batchLookup (record := fun (y : (x : BackupJob) × E x.1.G) e =>
    setWord (y.1.1.G.route y.1.1.T e)) r.right
  (mask.andBit (f.right.left.maskBit row)).castOutput fun y => by
    apply congrArg (fun b : Bool => [b])
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,options,mem_filter]

private def recordCandidate : WordQuery tryWord (fun y => setWord ({y.2} : Edges y.1.1.G)) :=
  let f := WordQuery.id tryWord
  ((f.left.pair f.right.right).mapOutput Machine.singletonMask fun y =>
    Machine.runs_singletonMask y.2 _)

private def chooseBackup : Machine :=
  let w := WordQuery.id recordWord
  let size := w.right.left
  let test := w.left.maskBit w.right.right.left
  let find := (size.pair w).machine.compose (Machine.indexedFirst tryEdge.machine recordCandidate.machine)
  test.machine.chooseQuery find Machine.singletonMask

private lemma runs_chooseBackup (a : BackupInput) (f : E a.G) :
    chooseBackup.runs (recordWord ⟨a,f⟩) (setWord {a.pick f}) := by
  let x : BackupJob := ⟨a,f⟩
  let q := WordQuery.id recordWord
  have ht := (q.left.maskBit q.right.right.left).runs x
  by_cases hf : f ∈ a.T
  · rw [decide_eq_true hf] at ht
    let e := a.pick f
    let p (i : E a.G) := decide (i ∈ a.options f)
    have hep : e ∈ a.options f := mem_filter.mpr (a.pick_spec f hf)
    have hFind : (List.finRange a.G.m).find? p = some e := by
      rw [← List.ofFn_id]
      apply (List.find?_ofFn_eq_some_of_injective (f := id) (i := e) Function.injective_id).mpr
      refine ⟨decide_eq_true hep,fun j hj => ?_⟩
      simp only [p,id_eq,decide_eq_true_eq]
      intro h
      have hm := min'_le (a.options f) j h
      rw [← show e = (a.options f).min' (a.options_nonempty hf) by simp only [e,pick,dite_eq_left hf]] at hm
      exact not_le_of_gt hj hm
    have h := Machine.runs_indexedFirst tryEdge.machine recordCandidate.machine a.G.m (recordWord x) p
      (fun j => setWord {j}) e (fun j => tryEdge.runs ⟨x,j⟩) (fun j _ => recordCandidate.runs ⟨x,j⟩) hFind
    exact Machine.runs_chooseQuery _ _ _ ht (fun _ =>
      Machine.runs_compose _ _ _ _ _ ((q.right.left.pair q).runs x) h) (by simp)
  · rw [decide_eq_false hf] at ht
    rw [pick,dite_eq_right hf]
    exact Machine.runs_chooseQuery _ _ _ ht (by simp) (fun _ => Machine.runs_singletonMask f _)

def backupsTable : WordQuery word (fun a => wordBatch (List.ofFn fun f : E a.G => setWord {a.pick f})) :=
  WordQuery.indexedFramed (n := fun a : BackupInput => a.G.m) (dataWord := recordData)
    (entry := fun a f => setWord {a.pick f}) (width.pair recordArg) ⟨chooseBackup,fun x => runs_chooseBackup x.1 x.2⟩

end BackupInput

abbrev TreeInput := (G : Graph) × Edges G
@[expose] def treeInput (x : TreeInput) : Word := frameWord (graphWord x.1) (setWord x.2)

def treeQuery : WordQuery treeInput (fun x => setWord (x.1.forestScan x.2 ∅)) :=
  let f := WordQuery.id treeInput
  let empty : WordQuery treeInput (fun x => setWord (∅ : Edges x.1)) :=
    let width : WordQuery treeInput (fun x => List.replicate x.1.m true) := f.left.mapOutput Machine.edgeCount fun x => by
      simpa only [List.append_nil] using Machine.runs_edgeCount x.1 []
    width.mapOutput (Machine.mapWord (fun _ => [false]) []) fun x => by
      simpa only [← List.map_eq_flatMap,List.map_replicate,List.append_nil,setWord,notMem_empty,decide_false,List.ofFn_const]
        using Machine.runs_mapWord (fun _ => [false]) [] (List.replicate x.1.m true)
  (f.left.pair (f.right.pair empty)).mapOutput Machine.forestScan fun x => Machine.runs_forestScan x.1 x.2 ∅

lemma scanned_tree (G : Graph) (A : Edges G) (hA : G.feasible A) :
    let T := G.forestScan A ∅
    T ⊆ A ∧ G.tree T := by
  obtain ⟨_,hSub,hFor,hSpan⟩ := G.forestScan_spec A ∅ (show G.forest ∅ from by simp [Graph.forest])
  rw [empty_union] at hSub
  refine ⟨hSub,hFor,fun u v => G.joined_of_spans hSpan ?_⟩
  intro S hS
  have hProper : G.proper S := ⟨⟨u,hS.1⟩,fun h => hS.2 (h.symm ▸ mem_univ v)⟩
  exact card_pos.mp ((by decide : 0 < 2).trans_le (hA S hProper))

end BoundedWeights
