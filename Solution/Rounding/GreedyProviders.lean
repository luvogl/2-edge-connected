module

public import Solution.ThinSets.ShadowPriceEncoding
public import Solution.Optimization.RationalQueries
public import Solution.Machines.FamilyEncoding
import Solution.Machines.Composition
import Solution.Machines.IndexedChoice
import Solution.Machines.MaskOperations
import Solution.Machines.RecordProducts
import Solution.Machines.WordTransforms
import Solution.ThinSets.Ratio

/-! Read the price of a shadow and choose the first cheapest provider. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights.ThinInput

open Graph

private def isCheapest (x : (p : PriceRequest) × E p.1.G) : Bool :=
  decide (0 < x.1.1.providerAmount x.1.2 x.2) &&
    !decide (x.1.1.G.shadowPrice x.1.1.T x.1.2 < x.1.1.providerAmount x.1.2 x.2)

private lemma isCheapest_iff (x : (p : PriceRequest) × E p.1.G) :
    isCheapest x = true ↔ x.2 ∈ x.1.1.G.providers x.1.1.T x.1.2 ∧ x.1.1.G.c x.2 = x.1.1.G.shadowPrice x.1.1.T x.1.2 := by
  obtain ⟨⟨a,P⟩,e⟩ := x
  simp only [isCheapest,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,providerAmount_pos,not_lt]
  constructor
  · rintro ⟨he,hm⟩
    have hne : (a.G.providers a.T P).Nonempty := ⟨e,he⟩
    have hc : a.G.shadowPrice a.T P ≤ a.G.c e := by
      rw [Graph.shadowPrice,dite_eq_left hne]
      exact min'_le _ _ (mem_image_of_mem _ he)
    exact ⟨he,le_antisymm (by simpa only [providerAmount,ite_eq_left he] using hm) hc⟩
  · rintro ⟨he,hp⟩
    exact ⟨he,by simp only [providerAmount,ite_eq_left he,hp,le_refl]⟩

private def cheapestQuery : WordQuery priceEntryInput (fun x => [isCheapest x]) :=
  let p := priceEntry
  let m := (WordQuery.id priceEntryInput).right.pipe (priceByMask.reindex Sigma.fst)
  ((WordQuery.const priceEntryInput (ratWord 0)).lessRat p).andBit (m.lessRat p).notBit

private def singletonQuery : WordQuery priceEntryInput (fun x => setWord ({x.2} : Edges x.1.1.G)) :=
  let fields := WordQuery.id priceEntryInput
  let width := fields.right.right.left
  let empty : WordQuery priceEntryInput (fun x => setWord (∅ : Edges x.1.1.G)) :=
    width.mapOutput (Machine.mapWord (fun _ => [false]) []) fun x => by
    simpa only [← List.map_eq_flatMap,List.map_replicate,List.append_nil,setWord,notMem_empty,decide_false,List.ofFn_const]
      using Machine.runs_mapWord (fun _ => [false]) [] (List.replicate x.1.1.G.m true)
  (fields.left.pair empty).mapOutput Machine.insertMaskBit fun x => by
    simpa only [insert_empty_eq] using Machine.runs_insertMaskBit (∅ : Edges x.1.1.G) x.2

/-- Given a mask and a provider table, return a singleton mask for a cheapest link. -/
def chooseProvider : Machine :=
  let size := Machine.takeFramePayload.compose Machine.keepFrameContext
  (size.pairOutput Machine.identityWord).compose (Machine.indexedFirst cheapestQuery.machine singletonQuery.machine)

theorem runs_chooseProvider (a : ThinInput) (P : Edges a.G) (hP : (a.G.providers a.T P).Nonempty) :
    ∃ e ∈ a.G.providers a.T P, a.G.c e = a.G.shadowPrice a.T P ∧
      chooseProvider.runs (priceRequestWord ⟨a,P⟩) (setWord ({e} : Edges a.G)) := by
  let x : PriceRequest := ⟨a,P⟩
  let pred (e : E a.G) := isCheapest ⟨x,e⟩
  obtain ⟨e,he,hprice⟩ := shadowPrice_attained a.G hP
  have he' : pred e = true := (isCheapest_iff _).mpr ⟨he,hprice⟩
  have hn : ((List.finRange a.G.m).find? pred).isSome := by
    rw [List.find?_isSome]
    exact ⟨e,List.mem_finRange _,he'⟩
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hn
  have hpj : pred j = true := List.find?_some hj
  have hj' := (isCheapest_iff ⟨x,j⟩).mp hpj
  have hn := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (setWord P) (providerData a))
    (Machine.runs_keepFrameContext (List.replicate a.G.m true) _)
  have hArgs := Machine.runs_pairOutput _ _ (priceRequestWord x) _ _ hn (Machine.runs_identityWord (priceRequestWord x))
  have hRun := Machine.runs_indexedFirst cheapestQuery.machine singletonQuery.machine a.G.m (priceRequestWord x)
    pred (fun e => setWord ({e} : Edges a.G)) j (fun e => cheapestQuery.runs ⟨x,e⟩)
    (fun e _ => singletonQuery.runs ⟨x,e⟩) hj
  exact ⟨j,hj'.1,hj'.2,Machine.runs_compose _ _ _ _ _ hArgs hRun⟩

private def shadowPriceRecord : Machine := priceByMask.machine.compose Machine.frameEntry

/-- Sum the prices attached to the reference paths in a framed family. -/
def priceFamily : Machine := (Machine.mapSharedRecords shadowPriceRecord).compose Machine.sumRat

theorem runs_priceFamily (a : ThinInput) (xs : List (Edges a.G)) :
    priceFamily.runs (frameWord (providerData a) (wordBatch (xs.map setWord)))
      (ratWord (xs.map (a.G.shadowPrice a.T)).sum) := by
  let price := a.G.shadowPrice a.T
  have h := Machine.runs_mapSharedRecords shadowPriceRecord (providerData a) xs setWord
    (fun P => batchEntryWord (ratWord (price P))) (fun P _ => by
      exact Machine.runs_compose _ _ _ _ _ (priceByMask.runs ⟨a,P⟩) (by
        simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (ratWord (price P))))
  have he : xs.flatMap (fun P => batchEntryWord (ratWord (price P))) = wordBatch ((xs.map price).map ratWord) := by
    simp only [wordBatch,List.map_map,List.flatMap_map,Function.comp_def]
  rw [he] at h
  exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_sumRat (xs.map price))

private def chooseProviderRecord : Machine := chooseProvider.compose Machine.frameEntry

/-- Buy one cheapest provider per mask and merge repeated links. -/
def buyFamily : Machine :=
  let dataWord := Machine.keepFrameContext
  let size := dataWord.compose Machine.keepFrameContext
  (size.pairOutput (Machine.mapSharedRecords chooseProviderRecord)).compose Machine.unionMasks

theorem runs_buyFamily (a : ThinInput) (xs : List (Edges a.G))
    (hProvider : ∀ P ∈ xs, (a.G.providers a.T P).Nonempty) (hEdge : Nonempty (E a.G)) :
    ∃ buy : Edges a.G → E a.G,
      (∀ P ∈ xs, buy P ∈ a.G.providers a.T P ∧ a.G.c (buy P) = a.G.shadowPrice a.T P) ∧
      buyFamily.runs (frameWord (providerData a) (wordBatch (xs.map setWord))) (setWord (xs.toFinset.image buy)) := by
  classical
  let buy (P : Edges a.G) := if h : P ∈ xs then (runs_chooseProvider a P (hProvider P h)).choose else Classical.choice hEdge
  have hBuy (P : Edges a.G) (hP : P ∈ xs) :
      buy P ∈ a.G.providers a.T P ∧ a.G.c (buy P) = a.G.shadowPrice a.T P ∧
        chooseProvider.runs (priceRequestWord ⟨a,P⟩) (setWord ({buy P} : Edges a.G)) := by
    simpa only [buy,dite_eq_left hP] using (runs_chooseProvider a P (hProvider P hP)).choose_spec
  refine ⟨buy,fun P hP => ⟨(hBuy P hP).1,(hBuy P hP).2.1⟩,?_⟩
  let purchased := xs.map (fun P => ({buy P} : Edges a.G))
  have hTable := Machine.runs_mapSharedRecords chooseProviderRecord (providerData a) xs setWord
    (fun P => batchEntryWord (setWord ({buy P} : Edges a.G))) (fun P hP => by
      have h := (hBuy P hP).2.2
      exact Machine.runs_compose _ _ _ _ _ h (by
        simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (setWord ({buy P} : Edges a.G))))
  have he : xs.flatMap (fun P => batchEntryWord (setWord ({buy P} : Edges a.G))) = wordBatch (purchased.map setWord) := by
    simp only [purchased,wordBatch,List.map_map,List.flatMap_map,Function.comp_def]
  rw [he] at hTable
  have hSet : purchased.toFinset.biUnion id = xs.toFinset.image buy := by
    ext e
    simp only [purchased,mem_biUnion,List.mem_toFinset,List.mem_map,mem_image]
    constructor
    · rintro ⟨S,⟨P,hP,rfl⟩,he⟩
      exact ⟨P,hP,(mem_singleton.mp he).symm⟩
    · rintro ⟨P,hP,rfl⟩
      exact ⟨{buy P},⟨P,hP,rfl⟩,mem_singleton_self _⟩
  have hSize : (Machine.keepFrameContext.compose Machine.keepFrameContext).runs
      (frameWord (providerData a) (wordBatch (xs.map setWord))) (List.replicate a.G.m true) :=
    Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext _ _) (Machine.runs_keepFrameContext _ _)
  have hUnion := Machine.runs_unionMasks purchased
  rw [hSet] at hUnion
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hSize hTable) hUnion

end BoundedWeights.ThinInput
