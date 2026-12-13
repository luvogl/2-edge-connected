module

public import Solution.Frontier.GuessColumns
import Solution.Terminal.Records
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.Composition
import Solution.Machines.IndexedChoice
import Solution.Machines.SelectionQueries
import Mathlib.Tactic

/-! Address the candidate records in the order of the surviving column
masks. This order resolves ties consistently for all later searches. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput.GuessJob
open Graph

variable (x : GuessJob)

abbrev Column := Fin (x.a.columns x.guess).card

@[expose] def column (i : x.Column) : Shore x.a.Expanded := familyMember (x.a.columns x.guess) i

@[expose] def findColumn (i : x.Column) : Option x.a.CatalogueIndex :=
  (List.finRange x.a.catalogue.length).find? fun j => decide ((x.a.catalogue.get j).shore = x.column i)

lemma find_exists (i : x.Column) : ∃ j, x.findColumn i = some j := by
  have hc : x.column i ∈ x.columnCatalogue.family := x.column_family.symm ▸ familyMember_mem _ _
  obtain ⟨j,_,hj⟩ := mem_image.mp hc
  change (x.a.catalogue.get j).shore = x.column i at hj
  cases h : x.findColumn i with
  | none => exact (List.find?_eq_none.mp h j (List.mem_finRange j) (decide_eq_true hj)).elim
  | some k => exact ⟨k,rfl⟩

@[expose] def source (i : x.Column) : x.a.CatalogueIndex := Classical.choose (x.find_exists i)

lemma source_spec (i : x.Column) : x.findColumn i = some (x.source i) := Classical.choose_spec (x.find_exists i)

@[expose] def columnRecord (i : x.Column) : Candidate x.a := x.a.catalogue.get (x.source i)

lemma columnRecord_shore (i : x.Column) : (x.columnRecord i).shore = x.column i := by
  have h := x.source_spec i
  unfold findColumn at h
  have hb := List.find?_some h
  exact of_decide_eq_true hb

@[reducible, expose] def sortedInput : Word :=
  frameWord (List.replicate (x.a.columns x.guess).card true)
    (frameWord x.context (wordBatch (familyMasks (x.a.columns x.guess))))

private lemma mask_family_count (F : Finset (Shore x.a.Expanded)) :
    F.card ≤ (familyMasks F).flatten.length := by
  have h (s : Word) (hs : s ∈ familyMasks F) : 1 ≤ s.length := by
    have hh := familyMasks_width F s hs
    have hn : 0 < x.a.Expanded.n := by have := x.a.hN; change 0 < x.a.G.n + x.a.heavyLabels.card; omega
    omega
  have f (L : List Word) (h : ∀ s ∈ L, 1 ≤ s.length) : L.length ≤ L.flatten.length := by
    induction L with
    | nil => simp
    | cons s L ih =>
      have h' := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
      have hs := h s List.mem_cons_self
      simp only [List.length_cons,List.flatten_cons,List.length_append]
      omega
  simpa only [familyMasks_length] using f (familyMasks F) h

def sortedQuery : WordQuery context sortedInput :=
  let raw := WordQuery.id context
  let root : WordQuery context (fun x => setWord x.a.expandedRoot) := raw.left.right.left.right
  let size : WordQuery context (fun x => List.replicate (x.a.columns x.guess).card true) :=
    columnsQuery.mapOutput Machine.listCount (fun x => by
      rw [familyWord_eq]
      exact Machine.runs_listCount _ _ (x.mask_family_count _))
  let rows : WordQuery context (fun x => wordBatch (familyMasks (x.a.columns x.guess))) :=
    (root.maskWidth.pair columnsQuery).mapOutput Machine.frameFamily (fun x => by
      apply Machine.runs_frameMaskFamily
      have := x.a.hN
      change 0 < x.a.G.n + x.a.heavyLabels.card
      omega)
  size.pair (raw.pair rows)

abbrev ColumnJob := (x : GuessJob) × x.Column

@[reducible, expose] def columnJob (r : ColumnJob) : Word :=
  frameWord (List.replicate r.2.val true) r.1.sortedInput

private abbrev SourceJob := (r : ColumnJob) × r.1.a.CatalogueIndex

@[reducible] private def sourceJob (s : SourceJob) : Word :=
  frameWord (List.replicate s.2.val true) (frameWord (setWord (s.1.1.column s.1.2)) s.1.1.context)

private def scanSource : WordQuery sourceJob (fun s => (s.1.1.a.catalogue.get s.2).word) :=
  let raw := WordQuery.id sourceJob
  (raw.left.pair raw.right.right.left).pipe (catalogueAt.reindex (fun s : SourceJob => ⟨s.1.1.a,s.2⟩))

private def sourceMatches : WordQuery sourceJob (fun s => [decide ((s.1.1.a.catalogue.get s.2).shore = s.1.1.column s.1.2)]) :=
  scanSource.left.equalMaskBit (WordQuery.id sourceJob).right.left

@[expose] def recordWithFlag (r : ColumnJob) : Word :=
  frameWord [r.1.keep (r.1.source r.2)] (r.1.columnRecord r.2).word

private def scanWithFlag : WordQuery sourceJob (fun s =>
    frameWord [s.1.1.keep s.2] (s.1.1.a.catalogue.get s.2).word) :=
  let raw := WordQuery.id sourceJob
  let flag := (raw.left.pair raw.right.right).pipe (keepQuery.reindex (fun s : SourceJob => ⟨s.1.1,s.2⟩))
  flag.pair scanSource

def normalizedColumn : WordQuery columnJob recordWithFlag :=
  let raw := WordQuery.id columnJob
  let count : WordQuery columnJob (fun r => List.replicate r.1.a.catalogue.length true) := raw.right.right.left.left.left
  let rows : WordQuery columnJob (fun r => wordBatch (List.ofFn fun i : r.1.Column => setWord (r.1.column i))) :=
    raw.right.right.right.castOutput fun r => by rw [← familyRows_word]; rfl
  let mark := raw.left.batchLookup (i := fun r : ColumnJob => r.2) rows
  let data : WordQuery columnJob (fun r => frameWord (setWord (r.1.column r.2)) r.1.context) :=
    mark.pair raw.right.right.left
  let args := count.pair data
  ⟨args.machine.compose (Machine.indexedFirst sourceMatches.machine scanWithFlag.machine),fun r => by
    refine Machine.runs_compose _ _ _ _ _ (args.runs r) ?_
    exact Machine.runs_indexedFirst sourceMatches.machine scanWithFlag.machine _ _ _
      (fun j => frameWord [r.1.keep j] (r.1.a.catalogue.get j).word) (r.1.source r.2)
      (fun j => sourceMatches.runs ⟨r,j⟩) (fun j _ => scanWithFlag.runs ⟨r,j⟩) (r.1.source_spec r.2)⟩

@[reducible, expose] def columnData : Word :=
  frameWord (List.replicate (x.a.columns x.guess).card true)
    (frameWord x.context (wordBatch (List.ofFn fun i => recordWithFlag ⟨x,i⟩)))

def columnDataQuery : WordQuery context columnData :=
  let prep := sortedQuery
  let rows := (prep.left.pair prep).indexedFramed (dataWord := sortedInput) (entry := fun x i => recordWithFlag ⟨x,i⟩) normalizedColumn
  prep.left.pair ((WordQuery.id context).pair rows)

end WeightedECSS.Frontier.FrontierInput.GuessJob
