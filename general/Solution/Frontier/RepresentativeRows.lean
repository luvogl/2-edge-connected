module

public import Solution.Frontier.ColumnFacts
import Solution.Machines.QueryFields
import Mathlib.Tactic

/-! A batched comparison marks the inclusion-minimal deficient columns.
The same records supply their two shores to the pivot search. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput.GuessJob
open Graph

variable (x : GuessJob)

abbrev Demands := x.a.demandFamily x.guess
abbrev Rep := x.Demands.Rep

@[expose] def isRep (i : x.Column) : Bool :=
  x.test i && decide (∀ j : x.Column, ¬ (x.test j = true ∧ x.column j ⊂ x.column i))

lemma isRep_iff (i : x.Column) : x.isRep i = true ↔ x.column i ∈ x.Demands.minima := by
  refine ⟨?_,?_⟩
  · intro hm
    obtain ⟨ht,h⟩ := Bool.and_eq_true_iff.mp hm
    refine mem_filter.mpr ⟨(x.test_iff i).mp ht,?_⟩
    rintro ⟨F,hF,hS⟩
    obtain ⟨j,hj⟩ := familyMember_exists x.Demands.columns (x.Demands.tested_columns hF)
    have hC : x.column j = F := hj
    exact (of_decide_eq_true h : ∀ j : x.Column, ¬ (x.test j = true ∧ x.column j ⊂ x.column i)) j
      ⟨(x.test_iff j).mpr (hC.symm ▸ hF),hC.symm ▸ hS⟩
  · intro hm
    obtain ⟨ht,h⟩ := mem_filter.mp hm
    refine Bool.and_eq_true_iff.mpr ⟨(x.test_iff i).mpr ht,decide_eq_true ?_⟩
    exact fun j ⟨hj,hS⟩ => h ⟨x.column j,(x.test_iff j).mp hj,hS⟩

@[expose] def representative (i : x.Column) (h : x.isRep i = true) : x.Rep :=
  ⟨x.column i,(x.isRep_iff i).mp h⟩

lemma index_of_rep (r : x.Rep) : ∃ i : x.Column, ∃ h : x.isRep i = true, x.representative i h = r := by
  obtain ⟨i,hi⟩ := familyMember_exists x.Demands.columns
    (x.Demands.tested_columns (x.Demands.tested_of_minimal r))
  have he : x.column i = r.val := hi
  exact ⟨i,(x.isRep_iff i).mpr (he.symm ▸ r.property),Subtype.ext he⟩

@[reducible, expose] def cutRead (r : ReadColumn) : Word :=
  frameWord (List.replicate r.2.val true) r.1.cutData

def cutAt : WordQuery cutRead (fun r => r.1.cutRecord r.2) :=
  let raw := WordQuery.id cutRead
  raw.left.batchLookup (i := fun x : ReadColumn => x.2)
    (record := fun x i => x.1.cutRecord i) raw.right.right.right

def cutScope : WordQuery cutRead (fun r => setWord (r.1.column r.2)) :=
  cutAt.right.right.left.castOutput fun r => r.1.columnRecord_shore r.2 ▸ rfl

private abbrev Compare := (r : ReadColumn) × r.1.Column

@[reducible] private def compareWord (z : Compare) : Word :=
  frameWord (List.replicate z.2.val true) (cutRead z.1)

private def noProperTest : WordQuery compareWord
    (fun z => [decide (¬ (z.1.1.test z.2 = true ∧ z.1.1.column z.2 ⊂ z.1.1.column z.1.2))]) :=
  let raw := WordQuery.id compareWord
  let old := raw.right.pipe (cutAt.reindex (fun z : Compare => z.1))
  let new := (raw.left.pair raw.right.right).pipe (cutAt.reindex (fun z : Compare => ⟨z.1.1,z.2⟩))
  let p := old.right.right.left
  let q := new.right.right.left
  let lt := (q.subsetBit p).andBit (q.equalMaskBit p).notBit
  ((new.right.left.andBit lt).notBit).castOutput fun z => by
    have hh (t : Bool) (P Q : Prop) [hP : Decidable P] [hQ : Decidable Q]
        [hR : Decidable (¬ (t = true ∧ P ∧ ¬ Q))] :
        (!(t && (@decide P hP && !(@decide Q hQ)))) = @decide (¬ (t = true ∧ P ∧ ¬ Q)) hR := by
      cases t <;> by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]
    simp only [z.1.1.columnRecord_shore,Finset.ssubset_iff_subset_ne]
    exact congrArg (fun b => [b]) (hh _ _ _)


def repFlag : WordQuery cutRead (fun r => [r.1.isRep r.2]) :=
  let raw := WordQuery.id cutRead
  cutAt.right.left.andBit
    ((raw.right.left.pair raw).checkAll (dataWord := cutRead)
      (p := fun r j => ¬ (r.1.test j = true ∧ r.1.column j ⊂ r.1.column r.2)) noProperTest)

@[expose] def repRecord (i : x.Column) : Word := frameWord [x.isRep i] (x.cutRecord i)

@[reducible, expose] def repData : Word :=
  frameWord (List.replicate (x.a.columns x.guess).card true)
    (frameWord x.context (wordBatch (List.ofFn x.repRecord)))

def repDataQuery : WordQuery cutData repData :=
  let raw := WordQuery.id cutData
  let rows := (raw.left.pair raw).indexedFramed (dataWord := cutData)
    (entry := fun x i => x.repRecord i) (repFlag.pair cutAt)
  raw.left.pair (raw.right.left.pair rows)

@[reducible, expose] def repRead (r : ReadColumn) : Word :=
  frameWord (List.replicate r.2.val true) r.1.repData

def repAt : WordQuery repRead (fun r => r.1.repRecord r.2) :=
  let raw := WordQuery.id repRead
  raw.left.batchLookup (i := fun x : ReadColumn => x.2)
    (record := fun x i => x.1.repRecord i) raw.right.right.right

end WeightedECSS.Frontier.FrontierInput.GuessJob
