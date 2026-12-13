module

public import Solution.ThinSets.SelectedCover
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.MaskTests
import Solution.Machines.RationalComparison
import Mathlib.Algebra.BigOperators.Fin

/-! Evaluate the cost and exact ratio of the selected shadow family. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace WeightedECSS.ThinInput

private abbrev CoverUnionEdge := (p : SelectedCover) × E p.input.G
private abbrev CoverUnionTest := (u : CoverUnionEdge) × u.1.input.G.ShadowIndex

private def unionEdgeInput (x : CoverUnionEdge) : Word := frameWord (List.replicate x.2.val true) x.1.table

private def unionTestInput (x : CoverUnionTest) : Word :=
  frameWord (List.replicate x.2.val true) (unionEdgeInput x.1)

private def unionTest : WordQuery unionTestInput (fun x =>
    [decide (x.2 ∈ x.1.1.chosen ∧ x.1.2 ∈ x.1.1.input.G.shadowPath x.1.1.input.T x.2)]) :=
  let fields := WordQuery.id unionTestInput
  let shared := fields.right.right
  let record := tableShadow (A := CoverUnionTest) (a := fun x => x.1.1.input) (i := Sigma.snd) shared.right fields.left
  let selected := WordQuery.maskBit (A := CoverUnionTest) (n := fun x => x.1.1.input.G.n*x.1.1.input.G.n)
    (i := Sigma.snd) (mask := fun x => x.1.1.chosen) fields.left shared.left
  let covered := WordQuery.maskBit (A := CoverUnionTest) (n := fun x => x.1.1.input.G.m) (i := fun x => x.1.2)
    (mask := fun x => x.1.1.input.G.shadowPath x.1.1.input.T x.2) fields.right.left record.left
  (selected.andBit covered).castOutput fun _ => by simp only [Bool.decide_and]

private def coveredEdge : WordQuery unionEdgeInput (fun x => [decide (x.2 ∈ x.1.family.biUnion id)]) :=
  let fields := WordQuery.id unionEdgeInput
  let width := tableShadowSize (A := CoverUnionEdge) (a := fun x => x.1.input) fields.right.right
  (WordQuery.checkExists (n := fun x : CoverUnionEdge => x.1.input.G.n*x.1.input.G.n) (dataWord := unionEdgeInput)
    (p := fun x i => i ∈ x.1.chosen ∧ x.2 ∈ x.1.input.G.shadowPath x.1.input.T i) (width.pair fields) unionTest).castOutput
      fun x => by
        apply congrArg (fun z : Bool => [z])
        apply decide_eq_decide.mpr
        simp only [SelectedCover.family,mem_biUnion,mem_image,id_eq]
        constructor
        · rintro ⟨i,hi,h⟩
          exact ⟨_,⟨i,hi,rfl⟩,h⟩
        · rintro ⟨P,⟨i,hi,rfl⟩,h⟩
          exact ⟨i,hi,h⟩

private def coverUnion : WordQuery SelectedCover.word (fun p => setWord (p.family.biUnion id)) :=
  let shared := SelectedCover.tables
  let width := tableEdgeSize (A := SelectedCover) (a := SelectedCover.input) shared.right
  (WordQuery.writeMask (n := fun p : SelectedCover => p.input.G.m) (dataWord := SelectedCover.table)
    (p := fun p e => e ∈ p.family.biUnion id) (width.pair shared) coveredEdge).castOutput fun p => by
      rw [show (univ : Edges p.input.G).filter (fun e => e ∈ p.family.biUnion id) = p.family.biUnion id by
        ext e
        exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩]

private abbrev DropRequest := (p : SelectedCover) × Fin p.input.U.card

private def dropContext (p : SelectedCover) : Word := frameWord (setWord (p.family.biUnion id)) p.input.coverTableWord

private def dropInput (x : DropRequest) : Word := frameWord (List.replicate x.2.val true) (dropContext x.1)

private def dropPriceTerm : WordQuery dropInput (fun x => ratWord
    (if (x.1.input.referenceAt x.2).val ⊆ x.1.family.biUnion id then x.1.input.G.shadowPrice x.1.input.T (x.1.input.referenceAt x.2).val else 0)) :=
  let fields := WordQuery.id dropInput
  let record := tableBackup (A := DropRequest) (a := fun x => x.1.input) (j := Sigma.snd) fields.right.right fields.left
  let covered := (record.left.pair fields.right.left).mapOutput Machine.subsetMask fun x =>
    Machine.runs_subsetMask (x.1.input.referenceAt x.2).val (x.1.family.biUnion id)
  (covered.choose record.right (WordQuery.const dropInput (ratWord 0))).castOutput fun x => by
    simp only [decide_eq_true_eq]
    split <;> rfl

private def dropPrice : WordQuery SelectedCover.word (fun p =>
    ratWord (p.input.G.familyPrice p.input.T (p.input.G.drop p.input.U p.family))) :=
  let table := SelectedCover.tables.right
  let width := tableBackupSize (A := SelectedCover) (a := SelectedCover.input) table
  let values := WordQuery.indexedFramed (n := fun p : SelectedCover => p.input.U.card) (dataWord := dropContext)
    (entry := fun p j => ratWord (if (p.input.referenceAt j).val ⊆ p.family.biUnion id then
      p.input.G.shadowPrice p.input.T (p.input.referenceAt j).val else 0))
    (width.pair (coverUnion.pair table)) dropPriceTerm
  values.mapOutput Machine.sumRat fun p => by
    let f (P : p.input.U) := if P.val ⊆ p.family.biUnion id then p.input.G.shadowPrice p.input.T P.val else 0
    have h := Machine.runs_sumRat (List.ofFn (f ∘ p.input.referenceAt))
    have he : (List.ofFn (f ∘ p.input.referenceAt)).sum =
        p.input.G.familyPrice p.input.T (p.input.G.drop p.input.U p.family) := by
      rw [List.sum_ofFn]
      calc
        _ = ∑ P : p.input.U, f P := Fintype.sum_equiv p.input.referenceOrder _ f (fun _ => rfl)
        _ = _ := by rw [Graph.familyPrice,Graph.drop,sum_filter,← sum_attach p.input.U]; rfl
    rw [he] at h
    simpa only [List.map_ofFn,Function.comp_def,f] using h

def selectedResult : WordQuery SelectedCover.word (fun p =>
    p.input.costWord p.q p.family (p.input.G.preferredDrop p.input.U p.family p.q)) :=
  let fields := WordQuery.id SelectedCover.word
  let q := fields.right.left
  let zero := WordQuery.const SelectedCover.word (ratWord 0)
  let pos := (zero.append dropPrice).mapOutput Machine.lessRat (fun p =>
    Machine.runs_lessRat 0 (p.input.G.familyPrice p.input.T (p.input.G.drop p.input.U p.family)))
  let args := chosenPrice.pair dropPrice
  let div : WordQuery SelectedCover.word (fun p => ratWord (p.input.G.ratio p.input.T p.input.U p.family)) :=
    ⟨pos.machine.chooseQuery (args.machine.compose Machine.divideRat) zero.machine,fun p => by
      let u := p.input.G.familyPrice p.input.T p.family
      let v := p.input.G.familyPrice p.input.T (p.input.G.drop p.input.U p.family)
      refine Machine.runs_chooseQuery _ _ _ (pos.runs p) ?_ ?_
      · intro hp
        exact Machine.runs_compose _ _ _ _ _ (args.runs p) (Machine.runs_divideRat u v (of_decide_eq_true hp).ne')
      · intro hp
        have hz : v = 0 := le_antisymm (le_of_not_gt (of_decide_eq_false hp)) (Graph.familyPrice_nonneg _ _ _)
        have he : p.input.G.ratio p.input.T p.input.U p.family = 0 := by
          change u / v = 0
          rw [hz,div_zero]
        simpa only [he] using zero.runs p⟩
  let negative := (q.append zero).mapOutput Machine.lessRat (fun p => Machine.runs_lessRat p.q 0)
  let product := (q.pair dropPrice).mapOutput Machine.multiplyRat fun p =>
    Machine.runs_multiplyRat p.q (p.input.G.familyPrice p.input.T (p.input.G.drop p.input.U p.family))
  let subt := (chosenPrice.pair product).mapOutput Machine.subtractRat fun p =>
    Machine.runs_subtractRat (p.input.G.familyPrice p.input.T p.family)
      (p.q*(p.input.G.familyPrice p.input.T (p.input.G.drop p.input.U p.family)))
  let cost : WordQuery SelectedCover.word (fun p => ratWord
      (p.input.G.coverValue p.input.T p.q p.family (p.input.G.preferredDrop p.input.U p.family p.q))) :=
    (negative.choose chosenPrice subt).castOutput (fun p => by
    by_cases hq : 0 ≤ p.q
    · simp [Graph.coverValue,Graph.preferredDrop,hq,not_lt_of_ge hq]
    · simp [Graph.coverValue,Graph.preferredDrop,hq,lt_of_not_ge hq,Graph.familyPrice])
  cost.pair (div.append encodeSelectedFamily)

end WeightedECSS.ThinInput
