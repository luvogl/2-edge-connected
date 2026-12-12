module

public import Solution.Graph.Reachability
import Solution.Graph.Connectivity
import Solution.Machines.AdjacencyMatrix
import Solution.Machines.Composition
import Solution.Machines.EdgeTable
import Solution.Machines.FrameOperations
import Solution.Machines.MarkedEdgeTable

/-! Connect the graph encoding to component reachability on its free edges. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

private lemma rowAdjacency_marked (G : Graph) (A : Edges G) (u v : V G) :
    rowAdjacency (markedRows G A) u.val v.val = true ↔ G.touching A u v := by
  classical
  simp only [rowAdjacency,Bool.or_eq_true,decide_eq_true_eq,Fin.val_inj,List.any_eq_true,
    markedRows,List.mem_ofFn,adjacencyRowMatches,Bool.and_eq_true,Graph.touching]
  constructor
  · rintro (h | ⟨r,⟨e,rfl⟩,he,hend⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e,by simpa only [decide_eq_true_eq] using he,by simpa only [Prod.ext_iff,Fin.val_inj] using hend⟩
  · rintro (h | ⟨e,he,hend⟩)
    · exact Or.inl h
    · exact Or.inr ⟨((G.ends e).1.val,(G.ends e).2.val,decide (e ∈ A)),⟨e,rfl⟩,
        decide_eq_true he,by simpa only [Prod.ext_iff,Fin.val_inj] using hend⟩

private noncomputable def tableComponents : Machine :=
  (Machine.keepFrameContext.pairOutput Machine.adjacencyMatrix).compose Machine.componentMasks

private lemma runs_tableComponents (G : Graph) (A : Edges G) :
    tableComponents.runs (frameWord (List.replicate G.n true) (wordBatch ((markedRows G A).map adjacencyRowWord)))
      (wordBatch (List.ofFn fun i : V G => setWord (G.component A i))) := by
  let rows := markedRows G A
  let table := wordBatch (rows.map adjacencyRowWord)
  have hwidth : ∀ r ∈ rows, r.1 ≤ G.n ∧ r.2.1 ≤ G.n := by
    intro r hr
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨(G.ends e).1.isLt.le,(G.ends e).2.isLt.le⟩
  have hm := Machine.runs_adjacencyMatrix rows G.n hwidth
  have hframe := Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_keepFrameContext (List.replicate G.n true) table) hm
  have hr := G.runs_graphComponentMasks A (fun u v => rowAdjacency rows u.val v.val) (rowAdjacency_marked G A)
  exact Machine.runs_compose _ _ _ _ _ hframe hr

/-- Return a length-prefixed component mask for each vertex in label order. -/
noncomputable def Machine.freeComponentMasks : Machine :=
  Machine.readEdgeTable.compose tableComponents

theorem Machine.runs_freeComponentMasks (G : Graph) (suffix : Word) :
    Machine.freeComponentMasks.runs (graphWord G ++ suffix)
      (wordBatch (List.ofFn fun i : V G => setWord (G.component G.free i))) := by
  have he : wordBatch ((markedRows G G.free).map adjacencyRowWord) = edgeTable G := by
    simp only [markedRows,List.map_ofFn,Function.comp_def,adjacencyRowWord,edgeTable,Graph.mem_free_iff]
  have h := runs_tableComponents G G.free
  rw [he] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_readEdgeTable G suffix) h

/-- Return a length-prefixed component mask for each vertex of the selected edge set. -/
noncomputable def Machine.markedComponentMasks : Machine := Machine.markedEdgeTable.compose tableComponents

theorem Machine.runs_markedComponentMasks (G : Graph) (A : Edges G) :
    Machine.markedComponentMasks.runs (graphWord G ++ setWord A)
      (wordBatch (List.ofFn fun i : V G => setWord (G.component A i))) :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_markedEdgeTable G A) (runs_tableComponents G A)

end BoundedWeights
