module

public import Solution.Frontier.GuessAnswer
import Solution.Machines.QueryFields
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.IndexedMinimum
import Solution.Machines.Composition
import Mathlib.Tactic

/-! Minimize over both addresses of the exposure guess. The selected
successful route pays no more than a comparison from any valid guess. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput
open Graph

variable (a : FrontierInput)

abbrev GuessPrefix := (a : FrontierInput) × a.GuessIndex

@[reducible, expose] def prefixWord (x : GuessPrefix) : Word :=
  frameWord (List.replicate x.2.val true) x.1.catalogueData

variable (p : GuessPrefix)

@[reducible, expose] def extendGuess (j : p.1.GuessIndex) : GuessJob := ⟨p.1,p.2,j⟩

@[expose] def secondIndex : p.1.GuessIndex :=
  Classical.choose (firstMinimum_exists (Nat.succ_pos _) (fun j => (extendGuess p j).quality))

lemma second_index_spec :
    (List.finRange (p.1.catalogue.length+1)).find? (fun i => decide (∀ j, (extendGuess p i).quality ≤ (extendGuess p j).quality)) =
      some (secondIndex p) :=
  Classical.choose_spec (firstMinimum_exists (Nat.succ_pos _) (fun j => (extendGuess p j).quality))

lemma second_min (j : p.1.GuessIndex) : (extendGuess p (secondIndex p)).quality ≤ (extendGuess p j).quality := by
  have hh := List.find?_some (second_index_spec p)
  exact (of_decide_eq_true hh : ∀ j, (extendGuess p (secondIndex p)).quality ≤ (extendGuess p j).quality) j

@[reducible, expose] def bestExtension : GuessJob := extendGuess p (secondIndex p)

private abbrev Extension := (p : GuessPrefix) × p.1.GuessIndex

@[reducible] private def extensionWord (e : Extension) : Word :=
  frameWord (List.replicate e.2.val true) (prefixWord e.1)

private def extensionQuery : WordQuery extensionWord (fun e => (extendGuess e.1 e.2).answerRecord) :=
  let raw := WordQuery.id extensionWord
  let args : WordQuery extensionWord (fun e => (extendGuess e.1 e.2).word) :=
    (raw.right.left.pair raw.left).pair raw.right.right
  args.pipe (GuessJob.answerQuery.reindex (fun e : Extension => extendGuess e.1 e.2))

private def extensionScore : WordQuery extensionWord (fun e => ratWord (extendGuess e.1 e.2).quality) :=
  extensionQuery.right.left

def prefixQuery : WordQuery prefixWord (fun p => (bestExtension p).answerRecord) :=
  let raw := WordQuery.id prefixWord
  let args : WordQuery prefixWord (fun p => frameWord (List.replicate (p.1.catalogue.length+1) true) (prefixWord p)) :=
    raw.right.left.nextTicks.pair raw
  args.mapOutput (Machine.indexedMinimum extensionScore.machine extensionQuery.machine) fun p =>
    Machine.runs_indexedMinimum_at extensionScore.machine extensionQuery.machine (prefixWord p)
      (fun j => (extendGuess p j).quality) (fun j => (extendGuess p j).answerRecord)
      (fun j => extensionScore.runs ⟨p,j⟩) (fun j => extensionQuery.runs ⟨p,j⟩) (second_index_spec p)

@[expose] def firstIndex : a.GuessIndex :=
  Classical.choose (firstMinimum_exists (Nat.succ_pos _) (fun i => (bestExtension ⟨a,i⟩).quality))

lemma first_index_spec :
    (List.finRange (a.catalogue.length+1)).find? (fun i => decide
      (∀ j, (bestExtension ⟨a,i⟩).quality ≤ (bestExtension ⟨a,j⟩).quality)) =
      some a.firstIndex :=
  Classical.choose_spec (firstMinimum_exists (Nat.succ_pos _) (fun i => (bestExtension ⟨a,i⟩).quality))

lemma first_min (i : a.GuessIndex) :
    (bestExtension ⟨a,a.firstIndex⟩).quality ≤ (bestExtension ⟨a,i⟩).quality := by
  have hh := List.find?_some a.first_index_spec
  exact (of_decide_eq_true hh : ∀ j, (bestExtension ⟨a,a.firstIndex⟩).quality ≤
    (bestExtension ⟨a,j⟩).quality) i

@[reducible, expose] def bestGuess : GuessJob := (bestExtension ⟨a,a.firstIndex⟩)

lemma best_guess_min (i j : a.GuessIndex) : a.bestGuess.quality ≤ (⟨a,i,j⟩ : GuessJob).quality :=
  (a.first_min i).trans (second_min ⟨a,i⟩ j)

lemma best_guess_budget {F : Finset (Shore a.G)} (hF : a.G.frontier a.d a.C a.X a.table F)
    {B : Edges a.G} (hB : a.G.joinsFrontier a.C a.X F B) :
    ¬ a.bestGuess.fallback ∧ a.bestGuess.charge ≤ (⟨a,F,hF,B⟩ : ChosenFrontier).budget := by
  obtain ⟨i,j,hA⟩ := a.comparison_guess hF B
  obtain ⟨h,hC⟩ := (⟨a,i,j⟩ : GuessJob).comparison_charge hF B hB hA
  obtain ⟨hN,hLe⟩ := a.bestGuess.quality_order h (a.best_guess_min i j)
  exact ⟨hN,hLe.trans hC⟩

def guessSearch : WordQuery catalogueData (fun a => a.bestGuess.answerRecord) :=
  let raw := WordQuery.id catalogueData
  let args : WordQuery catalogueData (fun a => frameWord (List.replicate (a.catalogue.length+1) true) a.catalogueData) :=
    raw.left.nextTicks.pair raw
  let scores : WordQuery prefixWord (fun p => ratWord (bestExtension p).quality) := prefixQuery.right.left
  args.mapOutput (Machine.indexedMinimum scores.machine prefixQuery.machine) fun a =>
    Machine.runs_indexedMinimum_at scores.machine prefixQuery.machine a.catalogueData
      (fun i => (bestExtension ⟨a,i⟩).quality) (fun i => (bestExtension ⟨a,i⟩).answerRecord)
      (fun i => scores.runs ⟨a,i⟩) (fun i => prefixQuery.runs ⟨a,i⟩) a.first_index_spec

@[reducible, expose] def searchData : Word := frameWord a.bestGuess.answerRecord a.parsed

def searchQuery : WordQuery word searchData :=
  let data := parse.pipe catalogueArgs |>.pipe catalogueDataQuery
  (data.pipe guessSearch).pair parse

end WeightedECSS.Frontier.FrontierInput
