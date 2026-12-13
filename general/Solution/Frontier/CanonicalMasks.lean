module

public import Solution.Graph.ShoreMaskEncoding
import Solution.Machines.SelectionQueries
import Mathlib.Tactic

/-! Read a family from a table that may contain repeated masks. The
first eligible occurrence of each mask supplies its representative. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier

structure MaskCatalogue where
  width : ℕ
  size : ℕ
  rows : Fin size → Finset (Fin width)
  selected : Fin size → Bool

namespace MaskCatalogue
variable (a : MaskCatalogue)

@[expose] def selectedSet : Finset (Fin a.size) := univ.filter (fun i => a.selected i)

@[expose] def family : Finset (Finset (Fin a.width)) := a.selectedSet.image a.rows

@[expose] def canonical (i : Fin a.size) : Prop :=
  a.selected i = true ∧ ∀ j < i, a.rows j = a.rows i → a.selected j = false

@[reducible, expose] def rowsWord : Word := wordBatch (List.ofFn fun i => setWord (a.rows i))

@[reducible, expose] def word : Word :=
  frameWord (List.replicate a.size true) (frameWord (List.replicate a.width true)
    (frameWord (setWord a.selectedSet) a.rowsWord))

lemma canon_injective : Set.InjOn a.rows {i | a.canonical i} := by
  intro i hi j hj h
  rcases lt_trichotomy i j with hl | he | hl
  · have hf := hj.2 i hl h
    rw [hi.1] at hf
    contradiction
  · exact he
  · have hf := hi.2 j hl h.symm
    rw [hj.1] at hf
    contradiction

lemma mem_family (S : Finset (Fin a.width)) :
    S ∈ a.family ↔ ∃ i, a.canonical i ∧ a.rows i = S := by
  constructor
  · intro hm
    let B := a.selectedSet.filter (fun j => a.rows j = S)
    have hN : B.Nonempty := by
      obtain ⟨i,hi,he⟩ := mem_image.mp hm
      exact ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
    let i := B.min' hN
    have hi := mem_filter.mp (min'_mem B hN)
    refine ⟨i,⟨(mem_filter.mp hi.1).2,?_⟩,hi.2⟩
    intro j hji h
    by_contra hn
    have hj : j ∈ B := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Bool.eq_true_of_not_eq_false hn⟩,h.trans hi.2⟩
    exact hji.not_ge (min'_le B j hj)
  · rintro ⟨i,hi,rfl⟩
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi.1⟩)

private abbrev Job := (a : MaskCatalogue) × Fin a.size
private abbrev Earlier := (x : Job) × Fin x.1.size

@[reducible] private def job (x : Job) : Word := frameWord (List.replicate x.2.val true) x.1.word
@[reducible] private def earlier (x : Earlier) : Word := frameWord (List.replicate x.2.val true) (job x.1)

private def atRows : WordQuery job (fun x => setWord (x.1.rows x.2)) :=
  let raw := WordQuery.id job
  raw.left.batchLookup (i := fun x : Job => x.2) (record := fun x i => setWord (x.1.rows i))
    raw.right.right.right.right

private def noEarlier : WordQuery earlier (fun x =>
    [decide (x.2 < x.1.2 → x.1.1.rows x.2 = x.1.1.rows x.1.2 → x.1.1.selected x.2 = false)]) :=
  let raw := WordQuery.id earlier
  let before := raw.left.natValue.compareNat raw.right.left.natValue
  let new := raw.left.batchLookup (i := fun x : Earlier => x.2) (record := fun x i => setWord (x.1.1.rows i))
    raw.right.right.right.right.right
  let old := raw.right.pipe (atRows.reindex (fun x : Earlier => x.1))
  let same := new.equalMaskBit old
  let flag := raw.left.maskBit (mask := fun x : Earlier => x.1.1.selectedSet) (i := fun x => x.2)
    raw.right.right.right.right.left
  (before.notBit.orBit (same.notBit.orBit flag.notBit)).castOutput fun x => by
    simp only [← decide_not,← Bool.decide_or,List.cons.injEq,and_true]
    exact decide_eq_decide.mpr (by simp only [selectedSet,mem_filter,mem_univ,true_and,Bool.not_eq_true]; tauto)

private def readCanonical : WordQuery job (fun x => [decide (x.1.canonical x.2)]) :=
  let raw := WordQuery.id job
  let flag := raw.left.maskBit (mask := fun x : Job => x.1.selectedSet) (i := fun x => x.2) raw.right.right.right.left
  let scan := (raw.right.left.pair raw).checkAll (dataWord := job) (p := fun x j =>
    j < x.2 → x.1.rows j = x.1.rows x.2 → x.1.selected j = false) noEarlier
  (flag.andBit scan).castOutput fun x => by
    simp only [← Bool.decide_and,List.cons.injEq,and_true]
    exact decide_eq_decide.mpr (by simp only [canonical,selectedSet,mem_filter,mem_univ,true_and])

private def emitCanonical : WordQuery job (fun x => if x.1.canonical x.2 then batchEntryWord (setWord (x.1.rows x.2)) else []) :=
  (readCanonical.choose atRows.frame (WordQuery.const job [])).castOutput (fun x => by simp)

def encodeFamily : WordQuery word (fun a => familyWord a.family) :=
  let raw := WordQuery.id word
  (raw.left.pair raw).representedFamily (dataWord := word) (p := canonical) (s := rows)
    raw.right.left emitCanonical mem_family (fun a => a.canon_injective)

end MaskCatalogue
end WeightedECSS.Frontier
