module

public import Solution.Graph.ShoreGraph
public import Solution.Graph.QueryOperations
import Solution.Machines.BitFolds
import Solution.Machines.Determinism
import Solution.Machines.FamilyEncoding
import Solution.Machines.MaskRadixSort
import Solution.Machines.MaskSortMachine
import Solution.Machines.UnaryBounds
import Mathlib.Tactic

/-! Project masks through a sorted shore and serialize families built from canonical representatives. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

theorem sorted_filter_range {n : ℕ} (C : Finset (Fin n)) :
    (List.finRange n).filter (fun v => decide (v ∈ C)) = C.sort (· ≤ ·) := by
  have hN := (List.nodup_finRange n).filter (fun v => decide (v ∈ C))
  have hCo : (↑((List.finRange n).filter (fun v => decide (v ∈ C))) : Multiset (Fin n)) = C.val := by
    apply (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hN) C.nodup).mpr
    simp
  have hS : (List.finRange n).Pairwise (· ≤ ·) := by
    rw [← Fin.sort_univ]
    exact Finset.pairwise_sort _ _
  calc
    _ = (↑((List.finRange n).filter (fun v => decide (v ∈ C))) : Multiset (Fin n)).sort (· ≤ ·) := by
      rw [Multiset.coe_sort,List.mergeSort_eq_self _ (hS.filter _)]
    _ = C.sort (· ≤ ·) := congrArg (fun s : Multiset (Fin n) => s.sort (· ≤ ·)) hCo

theorem flatten_selected_finRange {n : ℕ} {β : Type} (C : Finset (Fin n)) (f : Fin n → β) :
    (List.ofFn fun i : Fin n => if i ∈ C then [f i] else []).flatten = (C.sort (· ≤ ·)).map f := by
  rw [← sorted_filter_range,List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map]
  simp only [Function.comp_def,id_eq]
  generalize List.finRange n = xs
  induction xs with
  | nil => rfl
  | cons i xs ih => by_cases hi : i ∈ C <;> simp [hi,ih]

private structure Projection where
  G : Graph
  C : Shore G
  S : Shore G

private def Projection.bits (x : Projection) : Word := frameWord (setWord x.C) (setWord x.S)

private abbrev ProjectionJob := (x : Projection) × V x.G

private def projectionJob (x : ProjectionJob) : Word := frameWord (List.replicate x.2.val true) x.1.bits

private def selectedBit : WordQuery projectionJob (fun x => if x.2 ∈ x.1.C then [decide (x.2 ∈ x.1.S)] else []) :=
  let raw := WordQuery.id projectionJob
  ((raw.left.maskBit (i := fun x => x.2) raw.right.left).choose
    (raw.left.maskBit (i := fun x => x.2) raw.right.right) (WordQuery.const projectionJob [])).castOutput
      (fun x => by simp only [decide_eq_true_eq])

private def projectQuery : WordQuery Projection.bits (fun x => setWord (x.G.projectShore x.C x.S)) :=
  let raw := WordQuery.id Projection.bits
  let width : WordQuery Projection.bits (fun x => List.replicate x.G.n true) :=
    raw.left.mapOutput Machine.wordLength fun x => by simpa only [setWord,List.length_ofFn] using Machine.runs_wordLength (setWord x.C)
  ((width.pair raw).indexed (dataWord := Projection.bits) (entry := fun x i => if i ∈ x.C then [decide (i ∈ x.S)] else [])
      selectedBit).castOutput fun x => by
    rw [flatten_selected_finRange]
    apply List.ext_getElem
    · simp [setWord]
    · intro i hi hj
      simp only [setWord,List.getElem_map,List.getElem_ofFn,projectShore,mem_filter,mem_univ,true_and]
      congr 2

def Machine.projectShoreMask : Machine := projectQuery.machine

theorem Machine.runs_projectShoreMask (G : Graph) (C S : Shore G) :
    Machine.projectShoreMask.runs (frameWord (setWord C) (setWord S)) (setWord (G.projectShore C S)) := projectQuery.runs ⟨G,C,S⟩

namespace WordQuery

variable {T : Type} {input dataWord : T → Word} {n m : T → ℕ} {G : T → Graph}

private def selectedMasks (n m : ℕ) (p : Fin n → Prop) (s : Fin n → Finset (Fin m)) : List Word :=
  (((List.finRange n).filter (fun v => decide (p v))).map fun v => setWord (s v))

private theorem selectedMasks_multiset (n m : ℕ) (p : Fin n → Prop) (s : Fin n → Finset (Fin m))
    (F : Finset (Finset (Fin m))) (h : ∀ S, S ∈ F ↔ ∃ v, p v ∧ s v = S) (hinj : Set.InjOn s {v | p v}) :
    (↑(selectedMasks n m p s) : Multiset Word) = F.val.map setWord := by
  have hN : (((List.finRange n).filter fun v => decide (p v)).map s).Nodup := by
    apply (List.nodup_finRange n |>.filter _).map_on
    intro a ha b hb he
    exact hinj (by simpa using ha) (by simpa using hb) he
  have hMapped := hN.map setWord_injective
  rw [List.map_map] at hMapped
  apply (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hMapped) (F.nodup.map setWord_injective)).mpr
  intro w
  simp only [selectedMasks,Multiset.mem_coe,List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
    Multiset.mem_map,Finset.mem_val,h]
  exact ⟨fun ⟨v,hv,he⟩ => ⟨s v,⟨v,hv,rfl⟩,he⟩,fun ⟨S,⟨v,hv,he⟩,hw⟩ => ⟨v,hv,(congrArg setWord he).trans hw⟩⟩

/-- Read a family by visiting each of its representatives once and sorting the emitted masks. -/
def representedFamily {p : (x : T) → Fin (n x) → Prop} {s : (x : T) → Fin (n x) → Finset (Fin (m x))}
    {F : (x : T) → Finset (Finset (Fin (m x)))}
    (q : WordQuery input (fun x => frameWord (List.replicate (n x) true) (dataWord x)))
    (width : WordQuery input (fun x => List.replicate (m x) true))
    (r : WordQuery (fun x : (a : T) × Fin (n a) => frameWord (List.replicate x.2.val true) (dataWord x.1))
      (fun x => if p x.1 x.2 then batchEntryWord (setWord (s x.1 x.2)) else []))
    (h : ∀ x S, S ∈ F x ↔ ∃ v, p x v ∧ s x v = S) (hinj : ∀ x, Set.InjOn (s x) {v | p x v}) :
    WordQuery input (fun x => familyWord (F x)) :=
  let batch : WordQuery input (fun x => wordBatch (selectedMasks (n x) (m x) (p x) (s x))) :=
    (q.indexed (entry := fun x i => if p x i then batchEntryWord (setWord (s x i)) else []) r).castOutput fun x => by
      simp only [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,Function.comp_def,id_eq,selectedMasks,wordBatch]
      generalize List.finRange (n x) = xs
      induction xs with
      | nil => rfl
      | cons v xs ih => by_cases hv : p x v <;> simp [hv,ih]
  let sorted : WordQuery input (fun x => wordBatch (familyMasks (F x))) :=
    (width.pair batch).mapOutput Machine.sortMasks fun x => by
      have hw : ∀ w ∈ selectedMasks (n x) (m x) (p x) (s x), w.length = m x := by
        intro w hW
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hW
        exact List.length_ofFn
      have run := Machine.runs_sortMasks (m x) (selectedMasks (n x) (m x) (p x) (s x)) hw
      rwa [maskSort_eq_sort _ _ hw,selectedMasks_multiset _ _ _ _ _ (h x) (hinj x)] at run
  sorted.mapOutput Machine.unframeFamily fun x => Machine.runs_unframeMaskFamily (F x)

end WordQuery
end WeightedECSS
