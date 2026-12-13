module

public import Solution.Frontier.CatalogueFacts
public import Solution.Frontier.CanonicalMasks
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.Conditional
import Solution.Machines.RecordProducts
import Mathlib.Tactic

/-! Address catalogue records by unary indices and pair two such
addresses to describe an exposure guess. The last address is empty. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput
open Graph

variable (a : FrontierInput)

abbrev CatalogueIndex := Fin a.catalogue.length
abbrev GuessIndex := Fin (a.catalogue.length+1)

@[reducible, expose] def catalogueData : Word :=
  frameWord (List.replicate a.catalogue.length true) (frameWord a.catalogueInput (wordBatch (a.catalogue.map Candidate.word)))

def catalogueDataQuery : WordQuery catalogueInput catalogueData :=
  let raw := WordQuery.id catalogueInput
  let size : WordQuery catalogueInput (fun a => List.replicate a.catalogue.length true) :=
    (hierarchyTicks.append (raw.left.left.left.edgeTicks (G := fun a : FrontierInput => a.G))).castOutput fun a => by
      simp only [catalogue,List.length_append,List.length_map,List.length_ofFn,List.replicate_append_replicate]
  size.pair (raw.pair catalogueQuery)

abbrev ReadCandidate := (a : FrontierInput) × a.CatalogueIndex

@[reducible, expose] def readCandidate (x : ReadCandidate) : Word :=
  frameWord (List.replicate x.2.val true) x.1.catalogueData

def catalogueAt : WordQuery readCandidate (fun x => (x.1.catalogue.get x.2).word) :=
  let raw := WordQuery.id readCandidate
  let rows : WordQuery readCandidate (fun x => wordBatch
      (List.ofFn fun i : x.1.CatalogueIndex => (x.1.catalogue.get i).word)) :=
    raw.right.right.right.castOutput fun x => by rw [← List.ofFn_getElem_eq_map]; rfl
  raw.left.batchLookup (i := fun x : ReadCandidate => x.2) rows

@[expose] def guessAt : a.GuessIndex → Option (Shore a.Expanded) :=
  Fin.lastCases none (fun i => some (a.catalogue.get i).shore)

@[expose] def marker (i : a.GuessIndex) : Word :=
  (a.guessAt i).elim (frameWord [false] (setWord (∅ : Shore a.Expanded)))
    (fun S => frameWord [true] (setWord S))

abbrev ReadGuess := (a : FrontierInput) × a.GuessIndex

@[reducible, expose] def readGuess (x : ReadGuess) : Word :=
  frameWord (List.replicate x.2.val true) x.1.catalogueData

private def atGuess : WordQuery readGuess (fun x => x.1.marker x.2) := by
  let raw := WordQuery.id readGuess
  let old := raw.left.natValue.compareNat raw.right.left.natValue
  let root : WordQuery readGuess (fun x => setWord x.1.expandedRoot) := raw.right.right.left.right
  let no : WordQuery readGuess (fun x => frameWord [false] (setWord (∅ : Shore x.1.Expanded))) :=
    (WordQuery.const readGuess [false]).pair ((root.diffMask root).castOutput fun x => by rw [sdiff_self,bot_eq_empty])
  let yes := (WordQuery.const readCandidate [true]).pair catalogueAt.left
  refine ⟨old.machine.chooseQuery yes.machine no.machine,fun x => ?_⟩
  apply Machine.runs_chooseQuery _ _ _ (old.runs x)
  · intro hm
    have hi : x.2.val < x.1.catalogue.length := of_decide_eq_true hm
    let j := x.2.castLT hi
    have hj : j.castSucc = x.2 := Fin.ext rfl
    have h := yes.runs ⟨x.1,j⟩
    change yes.machine.runs (readGuess x) (frameWord [true] (setWord (x.1.catalogue.get j).shore)) at h
    simpa only [marker,guessAt,← hj,Fin.lastCases_castSucc,Option.elim_some] using h
  · intro hm
    have hi : ¬ x.2.val < x.1.catalogue.length := of_decide_eq_false hm
    have hj : x.2 = Fin.last x.1.catalogue.length := Fin.ext (by simp only [Fin.val_last]; have := x.2.isLt; omega)
    simpa only [marker,guessAt,hj,Fin.lastCases_last,Option.elim_none] using no.runs x

structure GuessJob where
  a : FrontierInput
  first : a.GuessIndex
  second : a.GuessIndex

namespace GuessJob
variable (x : GuessJob)

@[reducible, expose] def word : Word :=
  frameWord (indexPairWord (x.first,x.second)) x.a.catalogueData

@[expose] def guess : Finset (Shore x.a.Expanded) :=
  ((x.a.guessAt x.first).elim ∅ singleton) ∪ ((x.a.guessAt x.second).elim ∅ singleton)

@[reducible, expose] def context : Word :=
  frameWord x.a.catalogueData (frameWord (x.a.marker x.first) (x.a.marker x.second))

def contextQuery : WordQuery word context :=
  let raw := WordQuery.id word
  let first := (raw.left.left.pair raw.right).pipe (atGuess.reindex (fun x : GuessJob => ⟨x.a,x.first⟩))
  let second := (raw.left.right.pair raw.right).pipe (atGuess.reindex (fun x : GuessJob => ⟨x.a,x.second⟩))
  raw.right.pair (first.pair second)

end GuessJob

end WeightedECSS.Frontier.FrontierInput
