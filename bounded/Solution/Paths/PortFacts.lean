module

public import Solution.Graph.FreeDegreeEncoding
public import Solution.Machines.MaskMinimum
public import Solution.Paths.CappedArcs
import Solution.Graph.ComponentEncoding
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskRanks
import Solution.Machines.MaskOperations
import Solution.Machines.SmallCounts
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Read terminal, isolated-vertex, and first-terminal flags from the free graph. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

@[expose] def portFactsWord (G : Graph) (v : V G) : Word :=
  [decide (G.terminal v),decide (G.degree G.free v = 0),
    decide (firstSelected (G.terminals (G.component G.free v)) v)]

private noncomputable def terminalBit : Machine := Machine.freeIncidentMask.compose Machine.fewerThanTwo

private lemma runs_terminalBit (G : Graph) (v : V G) :
    terminalBit.runs (frameWord (List.replicate v.val true) G.freeDegreeData) [decide (G.terminal v)] := by
  have h := Machine.runs_fewerThanTwo (setWord (G.cut G.free {v}))
  rw [setWord_countP] at h
  have hTerm : ((G.cut G.free {v}).card < 2) ↔ G.terminal v := by
    unfold Graph.terminal Graph.demand Graph.degree
    omega
  have he : decide ((G.cut G.free {v}).card < 2) = decide (G.terminal v) := decide_eq_decide.mpr hTerm
  rw [he] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_freeIncidentMask G v) h

private noncomputable def allTerminals : Machine := Machine.indexedBatch terminalBit

private lemma runs_allTerminals (G : Graph) :
    allTerminals.runs (frameWord (List.replicate G.n true) G.freeDegreeData) (setWord (G.terminals univ)) := by
  have h := Machine.runs_indexedBatch terminalBit G.n G.freeDegreeData (fun v => [decide (G.terminal v)]) (runs_terminalBit G)
  rw [flatten_ofFn_singleton] at h
  simpa only [allTerminals,setWord,Graph.terminals,mem_filter,mem_univ,true_and] using h

private noncomputable def vertexPortFacts : Machine :=
  let i := Machine.keepFrameContext
  let dataWord := Machine.takeFramePayload
  let degreeInputs := dataWord.compose Machine.keepFrameContext
  let rest := dataWord.compose Machine.takeFramePayload
  let allTerms := rest.compose Machine.keepFrameContext
  let comps := rest.compose Machine.takeFramePayload
  let terminal := (i.pairOutput allTerms).compose Machine.bitAt
  let mask := (i.pairOutput degreeInputs).compose Machine.freeIncidentMask
  let isolated := (mask.compose Machine.anyBit).negateBit
  let component := (i.pairOutput comps).compose Machine.batchAt
  let componentTerms := (component.pairOutput allTerms).compose (Machine.zipMasks (· && ·))
  let first := (i.pairOutput componentTerms).compose Machine.firstSelectedBit
  (terminal.concatOutput (isolated.concatOutput first)).compose Machine.frameEntry

private lemma runs_vertexPortFacts (G : Graph) (v : V G) :
    vertexPortFacts.runs (frameWord (List.replicate v.val true)
      (frameWord G.freeDegreeData (frameWord (setWord (G.terminals univ))
        (wordBatch (List.ofFn fun u : V G => setWord (G.component G.free u))))))
      (batchEntryWord (portFactsWord G v)) := by
  let index := List.replicate v.val true
  let t := setWord (G.terminals univ)
  let rows := List.ofFn fun u : V G => setWord (G.component G.free u)
  let table := wordBatch rows
  let rest := frameWord t table
  let args := frameWord G.freeDegreeData rest
  let input := frameWord index args
  have hi := Machine.runs_keepFrameContext index args
  have ha := Machine.runs_takeFramePayload index args
  have hD := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext G.freeDegreeData rest)
  have hRest := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload G.freeDegreeData rest)
  have hT := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_keepFrameContext t table)
  have hTable := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_takeFramePayload t table)
  have hAt := Machine.runs_bitAt t v.val (by simp [t,setWord])
  have hBit : t[v.val]'(by simp [t,setWord]) = decide (G.terminal v) := by
    simp only [t,setWord,List.getElem_ofFn,Fin.eta,
      Graph.terminals,mem_filter,mem_univ,true_and]
  have hAt' : Machine.bitAt.runs (frameWord index t) [decide (G.terminal v)] := by
    exact hBit ▸ hAt
  have hTerm := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hT) hAt'
  have hMask := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hD)
    (Machine.runs_freeIncidentMask G v)
  have haCut : (setWord (G.cut G.free {v})).any id = decide (0 < G.degree G.free v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,decide_eq_true_eq,Graph.degree,card_pos,setWord,List.mem_ofFn]
    constructor
    · rintro ⟨b,⟨e,rfl⟩,hb⟩
      exact ⟨e,of_decide_eq_true hb⟩
    · rintro ⟨e,he⟩
      exact ⟨true,⟨e,decide_eq_true he⟩,rfl⟩
  have hIso := Machine.runs_negateBit _ (Machine.runs_compose _ _ _ _ _ hMask
    (Machine.runs_anyBit (setWord (G.cut G.free {v}))))
  have hEq : (!(setWord (G.cut G.free {v})).any id) = decide (G.degree G.free v = 0) := by
    rw [haCut]
    by_cases h : G.degree G.free v = 0
    · simp [h]
    · simp [h,Nat.pos_of_ne_zero h]
  rw [hEq] at hIso
  have hcAt := Machine.runs_batchAt rows v.val (by simp [rows])
  simp only [rows,List.getElem_ofFn,Fin.eta] at hcAt
  have hComp := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hTable) hcAt
  have hZip := Machine.runs_zipMasks (· && ·) (setWord (G.component G.free v)) t (by simp [t,setWord])
  have hz : List.zipWith (· && ·) (setWord (G.component G.free v)) t = setWord (G.terminals (G.component G.free v)) := by
    apply zipMasks_setWord
    intro e
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Graph.terminals,mem_filter,mem_univ,true_and]
  rw [hz] at hZip
  have ht := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hComp hT) hZip
  have hFirst := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi ht)
    (Machine.runs_firstSelectedBit (G.terminals (G.component G.free v)) v)
  have hData := Machine.runs_concatOutput _ _ input _ _ hTerm (Machine.runs_concatOutput _ _ input _ _ hIso hFirst)
  have hEntry := Machine.runs_frameEntry (portFactsWord G v)
  rw [show frameWord (portFactsWord G v) [] = batchEntryWord (portFactsWord G v) by simp only [frameWord,batchEntryWord,List.append_nil]] at hEntry
  exact Machine.runs_compose _ _ _ _ _ hData hEntry

noncomputable def Machine.graphPortFacts : Machine :=
  let n := Machine.takeUnaryPrefix
  let degree := Machine.readFreeDegreeData
  let terms := (n.pairOutput degree).compose allTerminals
  let args := degree.pairOutput (terms.pairOutput Machine.freeComponentMasks)
  (n.pairOutput args).compose (Machine.indexedBatch vertexPortFacts)

theorem Machine.runs_graphPortFacts (G : Graph) (suffix : Word) :
    Machine.graphPortFacts.runs (graphWord G ++ suffix) (wordBatch (List.ofFn (portFactsWord G))) := by
  let input := graphWord G ++ suffix
  let n := List.replicate G.n true
  have hn : Machine.takeUnaryPrefix.runs input n := by
    simp only [input,graphWord,List.append_assoc,List.singleton_append,n]
    exact Machine.runs_takeUnaryPrefix _ _
  have hD := Machine.runs_readFreeDegreeData G suffix
  have ht := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hn hD) (runs_allTerminals G)
  have hc := Machine.runs_freeComponentMasks G suffix
  have hp := Machine.runs_pairOutput _ _ input _ _ hD (Machine.runs_pairOutput _ _ input _ _ ht hc)
  have h := Machine.runs_indexedBatch vertexPortFacts G.n _ _ (runs_vertexPortFacts G)
  simpa only [Machine.graphPortFacts,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def] using
    Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hn hp) h

end BoundedWeights
