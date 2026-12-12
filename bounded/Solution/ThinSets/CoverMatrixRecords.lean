module

public import Solution.ThinSets.CoverMatrixLayout
public import Solution.ThinSets.CoverStateTests
import Solution.Machines.BatchLength
import Solution.Machines.FiniteLookup
import Mathlib.Data.List.Sort

/-! Prepare labelled vertex, edge, and bag records for the marginal matrix. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.ThinInput

@[expose] def vertexRecord (a : ThinInput) (v : V a.G) : Word :=
  frameWord (natWord v.val) (frameWord (setWord (a.allowedShadows v)) (frameWord (setWord (a.incomingShadows v))
    (frameWord (ratWord (a.homeBackupPrice v)) (vectorWord (a.homeShadowPrice v)))))

@[expose] def edgeRecord (a : ThinInput) (e : E a.G) : Word :=
  frameWord (natWord e.val)
    (frameWord (natWord (a.G.rootEnds a.T a.r e).1.val) (frameWord (natWord (a.G.rootEnds a.T a.r e).2.val)
      (frameWord (setWord (a.crossingShadows e)) [decide (a.repeatedBackup e)])))

@[expose] def stateRecord (a : ThinInput) (b : ℕ) (i : Fin (a.stateCount b)) : Word :=
  frameWord (natWord i.val) (bagWord (a.stateOrder b i))

private def vertexEntry : WordQuery coverVertexWord (fun x => x.1.vertexRecord x.2) :=
  let i := (WordQuery.id coverVertexWord).left.natValue
  i.pair (allowedShadowMask.pair (incomingShadowMask.pair (backupPriceAtVertex.pair shadowPricesAtVertex)))

private def edgeEntry : WordQuery coverEdgeWord (fun x => x.1.edgeRecord x.2) :=
  let parts := WordQuery.id coverEdgeWord
  let ix := parts.left
  let endpoints := tableRootedEdge (A := CoverEdge) (a := Sigma.fst) (e := Sigma.snd) parts.right ix
  ix.natValue.pair (endpoints.left.natValue.pair (endpoints.right.natValue.pair (crossingShadowMask.pair repeatedBackupFlag)))

private lemma treeOrder_eq (a : ThinInput) :
    (List.ofFn fun i : Fin a.T.card => (a.edgeOrder i).val) = a.T.sort (· ≤ ·) := by
  apply List.ext_getElem
  · simp
  · intro j hA hB
    rw [List.getElem_ofFn]
    exact a.T.orderEmbOfFin_apply rfl ⟨j,by simpa only [List.length_ofFn] using hA⟩

private lemma treeEdges_eq (a : ThinInput) :
    (List.finRange a.G.m).filter (fun e => decide (e ∈ a.T)) = a.T.sort (· ≤ ·) := by
  have hsort : (a.T.sort (· ≤ ·)).Pairwise (· ≤ ·) := a.T.pairwise_sort _
  have hs' : ((List.finRange a.G.m).filter (fun e => decide (e ∈ a.T))).Pairwise (· ≤ ·) :=
    ((List.pairwise_lt_finRange a.G.m).imp le_of_lt).sublist List.filter_sublist
  apply List.Perm.eq_of_pairwise' hs' hsort
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange a.G.m).sublist List.filter_sublist) (a.T.sort_nodup _)).mpr
  intro e
  simp

def vertexRecords : WordQuery word (fun a => wordBatch (List.ofFn a.vertexRecord)) :=
  WordQuery.indexedFramed (n := fun a : ThinInput => a.G.n) (dataWord := coverTableWord)
    (entry := vertexRecord) (inputSize.pair coverTables) vertexEntry

private def onlyTreeEntry : WordQuery coverEdgeWord
    (fun x => if x.2 ∈ x.1.T then batchEntryWord (x.1.edgeRecord x.2) else []) :=
  let fields := WordQuery.id coverEdgeWord
  let mask := tableTree (A := CoverEdge) (a := Sigma.fst) fields.right
  let flag := WordQuery.maskBit (A := CoverEdge) (n := fun x => x.1.G.m) (i := Sigma.snd)
    (mask := fun x => x.1.T) fields.left mask
  (flag.choose edgeEntry.frame (WordQuery.const coverEdgeWord [])).castOutput fun _ => by simp only [decide_eq_true_eq]

def edgeRecords : WordQuery word (fun a => wordBatch (List.ofFn fun i : Fin a.T.card => a.edgeRecord (a.edgeOrder i).val)) :=
  (WordQuery.indexed (n := fun a : ThinInput => a.G.m) (dataWord := coverTableWord)
    (entry := fun a e => if e ∈ a.T then batchEntryWord (a.edgeRecord e) else []) (edgeSize.pair coverTables) onlyTreeEntry).castOutput
    fun a => by
      have h (l : List (E a.G)) :
          l.flatMap (fun e => if e ∈ a.T then batchEntryWord (a.edgeRecord e) else []) =
            wordBatch ((l.filter (fun e => decide (e ∈ a.T))).map a.edgeRecord) := by
        induction l with
        | nil => rfl
        | cons e l ih =>
          by_cases he : e ∈ a.T <;>
            simp only [List.flatMap_cons,he,ite_true,ite_false,List.filter_cons,decide_true,decide_false,
              Bool.false_eq_true,List.nil_append,List.map_cons,wordBatch,ih]
      have h' := h (List.finRange a.G.m)
      rw [a.treeEdges_eq,← a.treeOrder_eq] at h'
      simpa only [List.flatMap_def,← List.ofFn_id,List.map_ofFn,Function.comp_def,id_eq] using h'

private def bareStates (b : ℕ) : WordQuery word (fun a => wordBatch (List.ofFn (bagWord ∘ a.stateOrder b))) :=
  shadowSize.mapOutput (Machine.bagStates b) (fun a => Machine.runs_bagStates (a.G.n*a.G.n) b)

private def stateEntry (b : ℕ) : WordQuery (fun x : (a : ThinInput) × Fin (a.stateCount b) =>
    frameWord (List.replicate x.2.val true) (wordBatch (List.ofFn (bagWord ∘ x.1.stateOrder b))))
    (fun x => x.1.stateRecord b x.2) :=
  let fields := WordQuery.id (fun x : (a : ThinInput) × Fin (a.stateCount b) =>
    frameWord (List.replicate x.2.val true) (wordBatch (List.ofFn (bagWord ∘ x.1.stateOrder b))))
  fields.left.natValue.pair (WordQuery.batchLookup (n := fun a : (a : ThinInput) × Fin (a.stateCount b) => a.1.stateCount b)
    (i := Sigma.snd) (record := fun a => bagWord ∘ a.1.stateOrder b) fields.left fields.right)

def stateRecords (b : ℕ) : WordQuery word (fun a => wordBatch (List.ofFn (a.stateRecord b))) :=
  let bare := bareStates b
  let width := bare.mapOutput Machine.batchUnaryLength (fun a => by
    simpa only [List.length_ofFn] using Machine.runs_batchUnaryLength (List.ofFn (bagWord ∘ a.stateOrder b)))
  WordQuery.indexedFramed (n := fun a : ThinInput => a.stateCount b) (dataWord := fun a => wordBatch (List.ofFn (bagWord ∘ a.stateOrder b)))
    (entry := fun a i => a.stateRecord b i) (width.pair bare) (stateEntry b)

end BoundedWeights.ThinInput
