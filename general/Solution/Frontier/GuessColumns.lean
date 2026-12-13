module

public import Solution.Frontier.CatalogueWire
import Solution.Machines.RecordProducts
import Solution.Machines.FrameOperations
import Solution.Ascending.EligibilityEncoding
import Mathlib.Tactic

/-! Apply an exposure guess to the catalogue and retain every singleton
column needed by the leaf order. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput.GuessJob
open Graph

variable (x : GuessJob)

private structure MarkerInput where
  n : ℕ
  stop : Finset (Fin n)
  marked : Option (Finset (Fin n))

@[reducible] private def MarkerInput.word (x : MarkerInput) : Word :=
  frameWord (setWord x.stop) (frameWord [x.marked.isSome] (setWord (x.marked.getD ∅)))

private def MarkerInput.fits (x : MarkerInput) : Prop :=
  ∀ C ∈ x.marked, ¬ C ⊂ x.stop ∧ ¬ x.stop ⊂ C

private def markFits : WordQuery MarkerInput.word (fun x => [decide x.fits]) :=
  let raw := WordQuery.id MarkerInput.word
  let stop := raw.left
  let mark := raw.right.right
  let active := raw.right.left
  let same := stop.equalMaskBit mark
  let forward := stop.subsetBit mark
  let back := mark.subsetBit stop
  (active.notBit.orBit (same.orBit (forward.notBit.andBit back.notBit))).castOutput fun a => by
    cases h : a.marked with
    | none => simp [h,MarkerInput.fits]
    | some C =>
      simp only [h,Option.isSome_some,Option.getD_some,Bool.not_true,Bool.false_or,← decide_not,← Bool.decide_or,
        ← Bool.decide_and,List.cons.injEq,and_true]
      apply decide_eq_decide.mpr
      simp only [MarkerInput.fits,h,Option.mem_some,forall_eq',Finset.ssubset_iff_subset_ne]
      by_cases he : a.stop = C
      · simp [he]
      · have he' := Ne.symm he
        simp [he,he',and_comm]

private def markIs : WordQuery MarkerInput.word (fun x => [decide (x.stop ∈ x.marked)]) :=
  let raw := WordQuery.id MarkerInput.word
  (raw.right.left.andBit (raw.left.equalMaskBit raw.right.right)).castOutput fun a => by
    cases h : a.marked <;> simp [eq_comm]

private lemma marker_eq (a : FrontierInput) (i : a.GuessIndex) :
    a.marker i = frameWord [(a.guessAt i).isSome] (setWord ((a.guessAt i).getD ∅)) := by
  cases h : a.guessAt i <;> simp [marker,h]

abbrev Job := (x : GuessJob) × x.a.CatalogueIndex

@[reducible, expose] def job (r : Job) : Word :=
  frameWord (List.replicate r.2.val true) r.1.context

private def candidate (r : Job) : Candidate r.1.a := r.1.a.catalogue.get r.2

private def row : WordQuery job (fun r => (candidate r).word) :=
  let raw := WordQuery.id job
  (raw.left.pair raw.right.left).pipe (catalogueAt.reindex (fun r : Job => ⟨r.1.a,r.2⟩))

private def given₁ (r : Job) : MarkerInput := ⟨r.1.a.Expanded.n,(candidate r).shore,r.1.a.guessAt r.1.first⟩
private def given₂ (r : Job) : MarkerInput := ⟨r.1.a.Expanded.n,(candidate r).shore,r.1.a.guessAt r.1.second⟩

private def readFirst : WordQuery job (MarkerInput.word ∘ given₁) :=
  let raw := WordQuery.id job
  (row.left.pair raw.right.right.left).castOutput fun r => by rw [marker_eq]; rfl

private def readSecond : WordQuery job (MarkerInput.word ∘ given₂) :=
  let raw := WordQuery.id job
  (row.left.pair raw.right.right.right).castOutput fun r => by rw [marker_eq]; rfl

@[expose] def keep (i : x.a.CatalogueIndex) : Bool :=
  let r := x.a.catalogue.get i
  r.allowed && decide ((∀ H ∈ x.guess, ¬ H ⊂ r.shore ∧ ¬ r.shore ⊂ H) ∧ (r.exposed = true → r.shore ∈ x.guess))

private lemma guess_mem (F : Shore x.a.Expanded) :
    F ∈ x.guess ↔ F ∈ x.a.guessAt x.first ∨ F ∈ x.a.guessAt x.second := by
  have h (q : Option (Shore x.a.Expanded)) :
      F ∈ q.elim (∅ : Finset (Shore x.a.Expanded)) singleton ↔ F ∈ q := by
    cases q <;> simp [eq_comm]
  simp only [guess,mem_union,h]

def keepQuery : WordQuery job (fun r => [r.1.keep r.2]) :=
  let existing := row.right.right.left
  let exposed := row.right.right.right.left
  let ok₁ := readFirst.pipe (markFits.reindex given₁)
  let ok₂ := readSecond.pipe (markFits.reindex given₂)
  let is₁ := readFirst.pipe (markIs.reindex given₁)
  let is₂ := readSecond.pipe (markIs.reindex given₂)
  (existing.andBit ((ok₁.andBit ok₂).andBit (exposed.notBit.orBit (is₁.orBit is₂)))).castOutput fun r => by
    simp only [List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [keep,Bool.and_eq_true_iff,Bool.or_eq_true_iff,decide_eq_true_eq]
    change (r.1.a.catalogue.get r.2).allowed = true ∧
        (((given₁ r).fits ∧ (given₂ r).fits) ∧
          ((!(r.1.a.catalogue.get r.2).exposed) = true ∨
            ((given₁ r).stop ∈ (given₁ r).marked ∨ (given₂ r).stop ∈ (given₂ r).marked))) ↔ _
    have h : (!(r.1.a.catalogue.get r.2).exposed) = true ↔ ¬ (r.1.a.catalogue.get r.2).exposed = true := by
      cases (r.1.a.catalogue.get r.2).exposed <;> decide
    simp only [h,MarkerInput.fits,given₁,given₂,guess_mem,candidate]
    refine ⟨?_,?_⟩
    · rintro ⟨ha,⟨h₁,h₂⟩,he⟩
      exact ⟨ha,fun H hH => hH.elim (h₁ H) (h₂ H),fun hh => he.resolve_left (fun hn => hn hh)⟩
    · rintro ⟨ha,hc,he⟩
      exact ⟨ha,⟨fun H hm => hc H (Or.inl hm),fun H hm => hc H (Or.inr hm)⟩,
        by by_cases hh : (r.1.a.catalogue.get r.2).exposed = true
           · exact Or.inr (he hh)
           · exact Or.inl hh⟩

@[expose] def columnBit (i : x.a.CatalogueIndex) : Bool :=
  let r := x.a.catalogue.get i
  x.keep i || decide (r.shore.card = 1 ∧ r.shore ⊆ x.a.expandedRoot)

private def columnFlag : WordQuery job (fun r => [r.1.columnBit r.2]) :=
  let raw := WordQuery.id job
  let root : WordQuery job (fun r => setWord r.1.a.expandedRoot) := raw.right.left.right.left.right
  let n1 := row.left.maskTicks.natValue.eqNat (WordQuery.const job (natWord 1))
  let inside := row.left.subsetBit root
  (keepQuery.orBit (n1.andBit inside)).castOutput fun r => by
    simp only [columnBit,candidate,List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true_iff,Bool.or_eq_true_iff,decide_eq_true_eq]
    exact or_congr Iff.rfl (and_congr (Iff.of_eq decide_eq_true_eq) (Iff.of_eq decide_eq_true_eq))

private lemma available_exposed {i : x.a.CatalogueIndex}
    (h : (x.a.catalogue.get i).allowed = true) :
    (x.a.catalogue.get i).exposed = true ↔ x.a.exposed (x.a.catalogue.get i).shore := by
  have hm := List.get_mem x.a.catalogue i
  change _ ∈ (x.a.G.hierarchyRows x.a.d).map x.a.physicalCandidate ++ List.ofFn x.a.artificialCandidate at hm
  rw [List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨F,_,hF⟩ := List.mem_map.mp hm
    rw [← hF] at h ⊢
    have hh : F ⊂ x.a.C ∧ (F.card = 1 ∨ ∃ s ∈ x.a.table, x.a.G.canStop x.a.C x.a.X F s) := of_decide_eq_true h
    exact x.a.physical_exposed hh.1.le
  · obtain ⟨e,he⟩ := List.mem_ofFn.mp hm
    rw [← he] at h ⊢
    by_cases hj : e ∈ x.a.heavyLabels
    · exact iff_of_false (by simp [artificialCandidate,hj]) (x.a.artificial_unexposed hj)
    · simp [artificialCandidate,hj] at h

lemma keep_iff {i : x.a.CatalogueIndex} :
    x.keep i = true ↔ (x.a.catalogue.get i).allowed = true ∧ (x.a.catalogue.get i).shore ∈ x.a.allowed x.guess := by
  unfold keep allowed
  rw [Bool.and_eq_true_iff,decide_eq_true_eq,mem_filter]
  constructor
  · rintro ⟨h,hc,hE⟩
    exact ⟨h,(x.a.possible_from_catalogue).mpr ⟨_,List.get_mem _ _,h,rfl⟩,hc,fun z =>
      hE ((x.available_exposed h).mpr z)⟩
  · rintro ⟨h,_,hc,hE⟩
    exact ⟨h,hc,fun z => hE ((x.available_exposed h).mp z)⟩

@[reducible, expose] def columnCatalogue : MaskCatalogue where
  width := x.a.Expanded.n
  size := x.a.catalogue.length
  rows i := (x.a.catalogue.get i).shore
  selected := x.columnBit

lemma column_family : x.columnCatalogue.family = x.a.columns x.guess := by
  ext S
  refine ⟨?_,?_⟩
  · intro hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have h : x.columnBit i = true := (mem_filter.mp hi).2
    simp only [columnBit,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h | ⟨hc,hs⟩
    · exact mem_union_left _ (x.keep_iff.mp h).2
    · obtain ⟨v,hv⟩ := card_eq_one.mp hc
      exact mem_union_right _ (mem_image.mpr ⟨v,hs (hv.symm ▸ mem_singleton_self v),hv.symm⟩)
  · intro hm
    rw [columns,mem_union] at hm
    rcases hm with hm | hm
    · have hP := (mem_filter.mp hm).1
      obtain ⟨c,hc,ha,hEq⟩ := x.a.possible_from_catalogue.mp hP
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hc
      have he : (x.a.catalogue.get i).shore = S := (congrArg Candidate.shore hi).trans hEq
      have hh : x.keep i = true := x.keep_iff.mpr ⟨hi.symm ▸ ha,he.symm ▸ hm⟩
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simp only [columnBit,hh,Bool.true_or]⟩,he⟩
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
      obtain ⟨c,hc,hShape⟩ : ∃ c ∈ x.a.catalogue, c.shore = {v} := by
        rcases expanded_vertex_cases x.a.G x.a.heavyLabels v with ⟨w,rfl⟩ | ⟨e,he,rfl⟩
        · exact ⟨x.a.physicalCandidate {w},x.a.physical_in_catalogue (x.a.G.singleton_cluster _ _),x.a.extended_singleton w⟩
        · exact ⟨x.a.artificialCandidate e,x.a.artificial_in_catalogue e,by simp [artificialCandidate,he]⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hc
      have hCard : (x.a.catalogue.get i).shore.card = 1 := by rw [hi,hShape]; simp
      have hInside : (x.a.catalogue.get i).shore ⊆ x.a.expandedRoot := by rw [hi,hShape]; exact singleton_subset_iff.mpr hv
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,(congrArg Candidate.shore hi).trans hShape⟩
      exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true ⟨hCard,hInside⟩))

private def columnMask : WordQuery context (fun x => setWord x.columnCatalogue.selectedSet) :=
  let raw := WordQuery.id context
  ((raw.left.left.pair raw).indexed (dataWord := context) (entry := fun x i => [x.columnBit i]) columnFlag).castOutput fun x => by
    rw [flatten_ofFn_singleton]
    congr 1
    funext i
    by_cases h : x.columnBit i = true <;> simp [MaskCatalogue.selectedSet,setWord,h]

private def rowMasks : WordQuery context (fun x => x.columnCatalogue.rowsWord) :=
  let raw := WordQuery.id context
  ((raw.left.left.pair raw).indexedFramed (dataWord := context)
    (entry := fun x i => setWord (x.a.catalogue.get i).shore) row.left).castOutput (fun x => rfl)

def columnsQuery : WordQuery context (fun x => familyWord (x.a.columns x.guess)) :=
  let raw := WordQuery.id context
  let n := raw.left.right.left.right.maskWidth
  let cat := raw.left.left.pair (n.pair (columnMask.pair rowMasks))
  (cat.pipe (MaskCatalogue.encodeFamily.reindex columnCatalogue)).castOutput (fun x => by
    change familyWord x.columnCatalogue.family = _
    rw [x.column_family])

end WeightedECSS.Frontier.FrontierInput.GuessJob
