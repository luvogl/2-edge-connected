module

public import Solution.ThinSets.CoverFacts
public import Solution.ThinSets.BagStateEncoding
public import Solution.ThinSets.RootedCoverEncoding
public import Solution.ThinSets.ShadowRecords
public import Solution.ThinSets.ReferenceRecords
import Solution.Machines.BatchLength

/-! The bounded tables shared by local cover constraints and objective queries. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.ThinInput

@[expose] def coverTableWord (a : ThinInput) : Word :=
  frameWord (List.replicate a.G.n true)
    (frameWord (List.replicate a.G.m true)
      (frameWord (List.replicate (a.G.n*a.G.n) true)
        (frameWord (List.replicate a.U.card true)
          (frameWord (setWord a.T)
            (frameWord (wordBatch (List.ofFn a.shadowRecord))
              (frameWord (wordBatch (List.ofFn a.rootPairWord)) (wordBatch (List.ofFn a.backupRecord))))))))

def coverTables : WordQuery word coverTableWord :=
  inputSize.pair (edgeSize.pair (shadowSize.pair (referenceSize.pair
    (inputTree.pair (shadowTable.pair (rootedEdges.pair backupTable))))))

section

variable {A : Type} {input : A → Word} {a : A → ThinInput}

def tableVertexSize (q : WordQuery input (fun x => (a x).coverTableWord)) :
    WordQuery input (fun x => List.replicate (a x).G.n true) := q.left

def tableEdgeSize (q : WordQuery input (fun x => (a x).coverTableWord)) :
    WordQuery input (fun x => List.replicate (a x).G.m true) := q.right.left

def tableShadowSize (q : WordQuery input (fun x => (a x).coverTableWord)) :
    WordQuery input (fun x => List.replicate ((a x).G.n*(a x).G.n) true) := q.right.right.left

def tableBackupSize (q : WordQuery input (fun x => (a x).coverTableWord)) :
    WordQuery input (fun x => List.replicate (a x).U.card true) := q.right.right.right.left

def tableTree (q : WordQuery input (fun x => (a x).coverTableWord)) :
    WordQuery input (fun x => setWord (a x).T) := q.right.right.right.right.left

def tableShadow {i : (x : A) → (a x).G.ShadowIndex}
    (q : WordQuery input (fun x => (a x).coverTableWord))
    (idx : WordQuery input (fun x => List.replicate (i x).val true)) :
    WordQuery input (fun x => (a x).shadowRecord (i x)) :=
  WordQuery.batchLookup (n := fun x => (a x).G.n*(a x).G.n) (i := i) (record := fun x => (a x).shadowRecord)
    idx q.right.right.right.right.right.left

def tableRootedEdge {e : (x : A) → E (a x).G}
    (q : WordQuery input (fun x => (a x).coverTableWord))
    (idx : WordQuery input (fun x => List.replicate (e x).val true)) :
    WordQuery input (fun x => (a x).rootPairWord (e x)) :=
  WordQuery.batchLookup (n := fun x => (a x).G.m) (i := e) (record := fun x => (a x).rootPairWord)
    idx q.right.right.right.right.right.right.left

def tableBackup {j : (x : A) → Fin (a x).U.card}
    (q : WordQuery input (fun x => (a x).coverTableWord))
    (idx : WordQuery input (fun x => List.replicate (j x).val true)) :
    WordQuery input (fun x => (a x).backupRecord (j x)) :=
  WordQuery.batchLookup (n := fun x => (a x).U.card) (i := j) (record := fun x => (a x).backupRecord)
    idx q.right.right.right.right.right.right.right

end

end BoundedWeights.ThinInput
