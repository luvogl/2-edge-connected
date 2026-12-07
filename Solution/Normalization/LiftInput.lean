module

public import Model
public import Solution.Machines.Framing
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.TrimSuffix
import Solution.Machines.UnaryLookups

/-! Read the edge map and the purchase mask from a normalization certificate. -/

public section
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def liftInput (G N : Graph) (R : Reduction G N) (A : Edges N) : Word :=
  graphWord G ++ R.word G ++ setWord A

@[expose] def liftEdgeLabels {G N : Graph} (R : Reduction G N) : List ℕ :=
  List.ofFn fun i => (R.edge i).val

@[expose] def liftArgs (G N : Graph) (R : Reduction G N) (A : Edges N) : Word :=
  frameWord (List.replicate N.m true) (frameWord (List.replicate G.m true)
    (frameWord (setWord A) ((liftEdgeLabels R).flatMap natWord)))

private noncomputable def dropTwoGraphs : Machine := Machine.dropGraph.compose Machine.dropGraph

private lemma runs_dropTwoGraphs (G N : Graph) (tail : Word) :
    dropTwoGraphs.runs (graphWord G ++ graphWord N ++ tail) tail := by
  rw [List.append_assoc]
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_dropGraph G (graphWord N ++ tail)) (Machine.runs_dropGraph N tail)

private noncomputable def readEdgeMapTail : Machine :=
  (Machine.takeUnaryPrefix.pairOutput (dropTwoGraphs.compose Machine.dropRatWord)).compose Machine.dropNatWords

private lemma runs_readEdgeMapTail (G N : Graph) (R : Reduction G N) (A : Edges N) :
    readEdgeMapTail.runs (liftInput G N R A) ((liftEdgeLabels R).flatMap natWord ++ setWord A) := by
  let vertices := List.ofFn fun i => (R.vertex i).val
  let edges := (liftEdgeLabels R).flatMap natWord ++ setWord A
  let suffix := vertices.flatMap natWord ++ edges
  let input := liftInput G N R A
  have hInput : input = graphWord G ++ graphWord N ++ (ratWord R.scale ++ suffix) := by
    simp only [input,liftInput,Reduction.word,List.append_assoc,suffix,List.flatMap_def,List.map_ofFn,vertices,
      Function.comp_def,edges,liftEdgeLabels]
  have hn : Machine.takeUnaryPrefix.runs input (List.replicate G.n true) := by
    simp only [hInput,graphWord,List.append_assoc,List.singleton_append]
    exact Machine.runs_takeUnaryPrefix G.n _
  have hRaw : dropTwoGraphs.runs input (ratWord R.scale ++ suffix) := hInput.symm ▸ runs_dropTwoGraphs G N _
  have hTail := Machine.runs_compose _ _ _ _ _ hRaw (Machine.runs_dropRatWord R.scale suffix)
  have hd := Machine.runs_dropNatWords vertices edges G.n (by simp [vertices])
  have he : vertices.drop G.n = [] := List.drop_eq_nil_iff.mpr (by simp [vertices])
  rw [he,List.flatMap_nil,List.nil_append] at hd
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hn hTail) hd

private noncomputable def liftWidths : Machine := Machine.dropGraph.compose Machine.edgeCount
private noncomputable def readLiftMask : Machine :=
  (liftWidths.pairOutput readEdgeMapTail).compose Machine.dropNatWords

private lemma runs_readLiftMask (G N : Graph) (R : Reduction G N) (A : Edges N) :
    readLiftMask.runs (liftInput G N R A) (setWord A) := by
  let mask := setWord A
  let edges := liftEdgeLabels R
  let width := List.replicate N.m true
  have hn : liftWidths.runs (liftInput G N R A) width := by
    simp only [liftWidths,liftInput,Reduction.word,List.append_assoc]
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_dropGraph G _) (Machine.runs_edgeCount N _)
  have hp := Machine.runs_pairOutput _ _ _ _ _ hn (runs_readEdgeMapTail G N R A)
  have hd := Machine.runs_dropNatWords edges mask N.m (by simp [edges,liftEdgeLabels])
  have he : edges.drop N.m = [] := List.drop_eq_nil_iff.mpr (by simp [edges,liftEdgeLabels])
  rw [he,List.flatMap_nil,List.nil_append] at hd
  exact Machine.runs_compose _ _ _ _ _ hp hd

private noncomputable def readEdgeMap : Machine :=
  (readLiftMask.pairOutput readEdgeMapTail).compose Machine.trimSuffix

/-- Return both edge counts, the selected-edge mask, and the edge map. -/
noncomputable def Machine.readLiftArgs : Machine :=
  liftWidths.pairOutput (Machine.edgeCount.pairOutput (readLiftMask.pairOutput readEdgeMap))

theorem Machine.runs_readLiftArgs (G N : Graph) (R : Reduction G N) (A : Edges N) :
    Machine.readLiftArgs.runs (liftInput G N R A) (liftArgs G N R A) := by
  let mask := setWord A
  have hn : liftWidths.runs (liftInput G N R A) (List.replicate N.m true) := by
    simp only [liftWidths,liftInput,Reduction.word,List.append_assoc]
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_dropGraph G _) (Machine.runs_edgeCount N _)
  have hw : Machine.edgeCount.runs (liftInput G N R A) (List.replicate G.m true) := by
    simpa only [liftInput,List.append_assoc] using Machine.runs_edgeCount G (R.word G ++ setWord A)
  have hm := runs_readLiftMask G N R A
  have hRaw := runs_readEdgeMapTail G N R A
  have hTail := Machine.runs_pairOutput _ _ _ _ _ hm hRaw
  have hMap : readEdgeMap.runs (liftInput G N R A) ((liftEdgeLabels R).flatMap natWord) :=
    Machine.runs_compose _ _ _ _ _ hTail
      (Machine.runs_trimSuffix mask ((liftEdgeLabels R).flatMap natWord) mask rfl)
  exact Machine.runs_pairOutput _ _ _ _ _ hn (Machine.runs_pairOutput _ _ _ _ _ hw
    (Machine.runs_pairOutput _ _ _ _ _ hm hMap))

end BoundedWeights
