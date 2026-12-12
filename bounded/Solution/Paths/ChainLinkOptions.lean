module

public import Solution.Paths.ChainLocalEncoding
import Solution.Graph.ExteriorEncoding
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FamilyEncoding
import Solution.Machines.MaskOperations
import Solution.Machines.RecordProducts
import Solution.Machines.WordTransforms

/-! List absent and single-link choices, then combine them into pairs. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.ChainInput

@[expose] def routeUnion (a : ChainInput) (X : Edges a.G) : Edges a.G := X.biUnion (a.G.route a.P)

@[expose] def nonlocalLinks (a : ChainInput) : Edges a.G := a.G.sameNonlocal a.P a.chains.toFinset

@[expose] def optionWord (a : ChainInput) (X : Edges a.G) : Word := frameWord (setWord X) (setWord (routeUnion a X))

def linkOptions (a : ChainInput) : List (Edges a.G) :=
  ∅ :: ((List.finRange a.G.m).filter fun e => decide (e ∈ nonlocalLinks a)).map (fun e => {e})

private lemma mem_linkOptions (a : ChainInput) (X : Edges a.G) :
    X ∈ linkOptions a ↔ X = ∅ ∨ ∃ e ∈ nonlocalLinks a, X = {e} := by
  simp only [linkOptions,List.mem_cons,List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  exact or_congr Iff.rfl (exists_congr fun e => and_congr_right fun _ => eq_comm)

private def optionContext (a : ChainInput) : Word := frameWord (List.replicate a.G.m true)
  (frameWord (setWord (nonlocalLinks a)) (wordBatch (List.ofFn fun e : E a.G => setWord (a.G.route a.P e))))

private def optionInput (x : (a : ChainInput) × E a.G) : Word :=
  frameWord (List.replicate x.2.val true) (optionContext x.1)

private def emptyMask {A : Type} {input : A → Word} {n : A → ℕ}
    (width : WordQuery input (fun x => List.replicate (n x) true)) : WordQuery input (fun x => setWord (∅ : Finset (Fin (n x)))) :=
  width.mapOutput (Machine.mapWord (fun _ => [false]) []) fun x => by
    simpa only [← List.map_eq_flatMap,List.map_replicate,List.append_nil,setWord,notMem_empty,decide_false,List.ofFn_const] using
      Machine.runs_mapWord (fun _ => [false]) [] (List.replicate (n x) true)

private def optionEntry : WordQuery optionInput (fun x =>
    if x.2 ∈ nonlocalLinks x.1 then batchEntryWord (optionWord x.1 {x.2}) else []) :=
  let fields := WordQuery.id optionInput
  let edge := fields.left
  let available := fields.right.right.left
  let route := edge.batchLookup fields.right.right.right
  let single := (edge.pair (emptyMask fields.right.left)).mapOutput Machine.insertMaskBit fun x => by
    simpa only [insert_empty_eq] using Machine.runs_insertMaskBit (∅ : Edges x.1.G) x.2
  let out := (single.pair route).frame
  ((edge.maskBit available).choose out (WordQuery.const optionInput [])).castOutput fun x => by
    by_cases h : x.2 ∈ nonlocalLinks x.1 <;>
      simp only [h,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,optionWord,routeUnion,singleton_biUnion]

private def listedOptions : WordQuery word (fun a => wordBatch ((linkOptions a).map (optionWord a))) :=
  let ctx := edgeWidth.pair (sameNonlocalMask.pair routeTable)
  let options := WordQuery.indexed (n := fun a : ChainInput => a.G.m) (dataWord := optionContext)
    (entry := fun a e => if e ∈ nonlocalLinks a then batchEntryWord (optionWord a {e}) else [])
    (edgeWidth.pair ctx) optionEntry
  let empty := emptyMask edgeWidth
  ((empty.pair empty).frame.append options).castOutput fun a => by
    simp only [linkOptions,List.map_cons,wordBatch,List.flatMap_cons,optionWord,routeUnion,biUnion_empty]
    congr 1
    rw [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,List.flatMap_map]
    simp only [id_eq,optionWord,routeUnion,singleton_biUnion]
    induction List.finRange a.G.m with
    | nil => rfl
    | cons e es ih => by_cases h : e ∈ nonlocalLinks a <;> simp [h,ih]

def pairOptions (a : ChainInput) : List (Edges a.G) :=
  (linkOptions a).flatMap fun X => (linkOptions a).map (X ∪ ·)

lemma pairOptions_spec (a : ChainInput) {X : Edges a.G} (hX : X ∈ pairOptions a) :
    X ⊆ nonlocalLinks a ∧ X.card ≤ 2 := by
  obtain ⟨J,hJ,hL⟩ := List.mem_flatMap.mp hX
  obtain ⟨L,hL,hEq⟩ := List.mem_map.mp hL
  have h (A : Edges a.G) (hA : A ∈ linkOptions a) : A ⊆ nonlocalLinks a ∧ A.card ≤ 1 := by
    rcases (mem_linkOptions a A).mp hA with rfl | ⟨e,he,rfl⟩
    · simp
    · simp [he]
  rw [← hEq]
  exact ⟨union_subset (h J hJ).1 (h L hL).1,
    (card_union_le J L).trans (by have := (h J hJ).2; have := (h L hL).2; omega)⟩

lemma mem_pairOptions_of_small (a : ChainInput) {B : Edges a.G} (hB : B ⊆ nonlocalLinks a) (hc : B.card ≤ 2) :
    B ∈ pairOptions a := by
  have h (e : E a.G) (he : e ∈ B) : ({e} : Edges a.G) ∈ linkOptions a :=
    (mem_linkOptions a _).mpr (Or.inr ⟨e,hB he,rfl⟩)
  have hn : (∅ : Edges a.G) ∈ linkOptions a := (mem_linkOptions a _).mpr (Or.inl rfl)
  have join (X Y : Edges a.G) (hX : X ∈ linkOptions a) (hY : Y ∈ linkOptions a) : X ∪ Y ∈ pairOptions a :=
    List.mem_flatMap.mpr ⟨X,hX,List.mem_map.mpr ⟨Y,hY,rfl⟩⟩
  rcases (by omega : B.card = 0 ∨ B.card = 1 ∨ B.card = 2) with hcard | hcard | hcard
  · rw [card_eq_zero.mp hcard]
    simpa only [empty_union] using join ∅ ∅ hn hn
  · obtain ⟨e,rfl⟩ := card_eq_one.mp hcard
    simpa only [empty_union] using join ∅ {e} hn (h e (mem_singleton_self _))
  · obtain ⟨e,f,_,rfl⟩ := card_eq_two.mp hcard
    simpa only [singleton_union] using join {e} {f} (h e (mem_insert_self _ _)) (h f (mem_insert_of_mem (mem_singleton_self _)))

private abbrev OptionPair := (a : ChainInput) × (Edges a.G × Edges a.G)

private def optionPairWord (x : OptionPair) : Word := frameWord (optionWord x.1 x.2.2) (optionWord x.1 x.2.1)

private def combineOptions : WordQuery optionPairWord (fun x => optionWord x.1 (x.2.1 ∪ x.2.2)) :=
  let f := WordQuery.id optionPairWord
  ((f.right.left.unionMask f.left.left).pair (f.right.right.unionMask f.left.right)).castOutput fun x => by
    have h : routeUnion x.1 x.2.1 ∪ routeUnion x.1 x.2.2 = routeUnion x.1 (x.2.1 ∪ x.2.2) := by
      ext e
      simp only [routeUnion,mem_union,mem_biUnion]
      constructor
      · rintro (⟨j,hj,he⟩ | ⟨j,hj,he⟩)
        · exact ⟨j,Or.inl hj,he⟩
        · exact ⟨j,Or.inr hj,he⟩
      · rintro ⟨j,hj,he⟩
        exact hj.elim (fun h => Or.inl ⟨j,h,he⟩) (fun h => Or.inr ⟨j,h,he⟩)
    simp only [optionWord,h]

def optionPairs : WordQuery word (fun a => wordBatch ((pairOptions a).map (optionWord a))) :=
  (listedOptions.pair listedOptions).mapOutput (Machine.productRecords combineOptions.machine) fun a => by
    simpa only [pairOptions,List.map_flatMap,List.map_map,Function.comp_def] using
      Machine.runs_productRecords_map combineOptions.machine (linkOptions a) (linkOptions a) (optionWord a) (optionWord a)
        (fun X Y => optionWord a (X ∪ Y)) (fun X _ Y _ => combineOptions.runs ⟨a,X,Y⟩)

private def allRoutes : Machine :=
  let width := Machine.keepFrameContext
  let options := Machine.takeFramePayload
  let masks := options.compose (Machine.mapRecords Machine.takeFramePayload)
  (width.pairOutput masks).compose Machine.unionMasks

def coveredEdges : WordQuery word (fun a => setWord (routeUnion a (nonlocalLinks a))) :=
  (edgeWidth.pair listedOptions).mapOutput allRoutes fun a => by
    let xs := linkOptions a
    let first := List.replicate a.G.m true
    let second := wordBatch (xs.map (optionWord a))
    have hRows := Machine.runs_mapRecords Machine.takeFramePayload xs (optionWord a)
      (setWord ∘ routeUnion a) (fun X _ => Machine.runs_takeFramePayload (setWord X) (setWord (routeUnion a X)))
    have hm := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload first second) hRows
    have he : xs.toFinset.biUnion (routeUnion a) = routeUnion a (nonlocalLinks a) := by
      ext e
      simp only [mem_biUnion,List.mem_toFinset,routeUnion]
      constructor
      · rintro ⟨X,hX,j,hj,he⟩
        rcases (mem_linkOptions a X).mp hX with rfl | ⟨f,hf,rfl⟩
        · exact (notMem_empty _ hj).elim
        · exact ⟨f,hf,(mem_singleton.mp hj) ▸ he⟩
      · rintro ⟨j,hj,he⟩
        exact ⟨{j},(mem_linkOptions a _).mpr (Or.inr ⟨j,hj,rfl⟩),j,mem_singleton_self _,he⟩
    have hSets : (xs.map (routeUnion a)).toFinset.biUnion id = xs.toFinset.biUnion (routeUnion a) := by
      ext e
      simp only [mem_biUnion,List.mem_toFinset,List.mem_map,id_eq]
      constructor
      · rintro ⟨R,⟨X,hX,rfl⟩,he⟩
        exact ⟨X,hX,he⟩
      · rintro ⟨X,hX,he⟩
        exact ⟨routeUnion a X,⟨X,hX,rfl⟩,he⟩
    have hUnion := Machine.runs_unionMasks (xs.map (routeUnion a))
    rw [hSets,he] at hUnion
    simp only [List.map_map,Function.comp_def] at hm hUnion
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _
      (Machine.runs_keepFrameContext first second) hm) hUnion

end BoundedWeights.ChainInput
