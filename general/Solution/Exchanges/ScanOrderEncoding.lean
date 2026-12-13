module

public import Solution.Exchanges.ScanOrder
import Solution.Machines.Composition
import Solution.Machines.FlagCounts
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.GraphValues
import Solution.Machines.IndexedChoice
import Solution.Machines.IndexedQueries
import Solution.Machines.MaskRanks
import Solution.Machines.NaturalComparison
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Compute every label's price rank and enumerate the labels by that rank. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private abbrev RankInput := (G : Graph) × E G

private def rankWord (a : RankInput) : Word := frameWord (List.replicate a.2.val true) (graphWord a.1)

private abbrev PriceCompareSlot := (a : RankInput) × E a.1

private def compareSlotWord (a : PriceCompareSlot) : Word :=
  frameWord (List.replicate a.2.val true) (rankWord a.1)

private def compareSlot : WordQuery compareSlotWord (fun a => [decide (a.1.1.pricePrecedes a.2 a.1.2)]) :=
  let raw := WordQuery.id compareSlotWord
  let dataWord := raw.right
  let prices : WordQuery compareSlotWord (fun a => (List.ofFn a.1.1.c).flatMap ratWord) :=
    dataWord.right.mapOutput Machine.graphPriceVector (fun a => by
      simpa only [List.append_nil,vectorWord] using Machine.runs_graphPriceVector a.1.1 [])
  let first := raw.left.ratAt prices
  let second := dataWord.left.ratAt prices
  let lt := first.lessRat second
  let same := lt.notBit.andBit (second.lessRat first).notBit
  let index := raw.left.natValue.compareNat dataWord.left.natValue
  (lt.orBit (same.andBit index)).castOutput fun a => by
    simp only [List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,
      Graph.pricePrecedes,Fin.lt_def,not_lt]
    rw [← le_antisymm_iff]
    constructor <;> rintro (h | ⟨he,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨he.symm,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨he.symm,h⟩

private def rankQuery : WordQuery rankWord (fun a => natWord (a.1.priceRank a.2).val) :=
  let raw := WordQuery.id rankWord
  let m : WordQuery rankWord (fun a => List.replicate a.1.m true) :=
    raw.right.mapOutput Machine.edgeCount (fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.1 [])
  let mask : WordQuery rankWord (fun a => setWord (a.1.priceEarlier a.2)) :=
    ((m.pair raw).indexed (dataWord := rankWord)
      (entry := fun a k => [decide (a.1.pricePrecedes k a.2)]) compareSlot).castOutput fun a => by
        rw [flatten_ofFn_singleton]
        congr 1
        funext k
        exact decide_eq_decide.mpr (by simp [Graph.priceEarlier])
  mask.mapOutput Machine.countFlags fun a => by
    simpa only [setWord_countP,Graph.priceRank] using Machine.runs_countFlags (setWord (a.1.priceEarlier a.2))

private def placeLookup (G : Graph) (j : E G) (f : E G) : Word :=
  frameWord (List.replicate f.val true) (frameWord (List.replicate j.val true) (graphWord G))

private def atRank : WordQuery (fun x : PriceCompareSlot => placeLookup x.1.1 x.1.2 x.2)
    (fun x => [decide ((x.1.1.priceRank x.2).val = x.1.2.val)]) :=
  let raw := WordQuery.id (fun x : PriceCompareSlot => placeLookup x.1.1 x.1.2 x.2)
  let rank := (raw.left.pair raw.right.right).pipe (rankQuery.reindex fun (a : PriceCompareSlot) => (⟨a.1.1,a.2⟩ : RankInput))
  rank.eqNat raw.right.left.natValue

private theorem priceOrder_rank (G : Graph) (j : E G) : G.priceRank (G.priceOrderEquiv j) = j :=
  G.priceOrderEquiv.symm_apply_apply j

private theorem priceOrder_lookup (G : Graph) (j : E G) :
    (List.finRange G.m).find? (fun f => decide ((G.priceRank f).val = j.val)) = some (G.priceOrderEquiv j) := by
  let p (f : E G) := decide ((G.priceRank f).val = j.val)
  have he : p (G.priceOrderEquiv j) = true := by simp [p,priceOrder_rank G j]
  have h : ((List.finRange G.m).find? p).isSome := List.find?_isSome.mpr ⟨_,List.mem_finRange _,he⟩
  cases hFind : (List.finRange G.m).find? p with
  | none => simp [hFind] at h
  | some a =>
    have hp : p a = true := List.find?_some hFind
    have hRank : (G.priceRank a).val = j.val := of_decide_eq_true hp
    have hEq : G.priceRank a = G.priceRank (G.priceOrderEquiv j) := by
      apply Fin.ext
      rw [priceOrder_rank G j]
      exact hRank
    apply congrArg some
    exact G.priceOrderEquiv.symm.injective hEq

private def unaryLabel (e : ℕ) : Word := List.replicate e true

private def priceAtRank : Machine :=
  let graph := Machine.takeFramePayload
  let size := graph.compose Machine.edgeCount
  let inside := size.pairOutput Machine.identityWord
  (inside.compose (Machine.indexedFirst atRank.machine Machine.keepFrameContext)).compose Machine.frameEntry

private theorem runs_priceAtRank (G : Graph) (j : E G) :
    priceAtRank.runs (rankWord ⟨G,j⟩) (batchEntryWord (unaryLabel (G.priceOrderEquiv j).val)) := by
  let w := rankWord ⟨G,j⟩
  have hd := Machine.runs_edgeCount G []
  rw [List.append_nil] at hd
  have hm := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (unaryLabel j.val) (graphWord G)) hd
  have hi := Machine.runs_indexedFirst atRank.machine Machine.keepFrameContext G.m w
    (fun f => decide ((G.priceRank f).val = j.val)) (fun f => unaryLabel f.val)
    (G.priceOrderEquiv j) (fun f => atRank.runs ⟨⟨G,j⟩,f⟩)
    (fun f _ => Machine.runs_keepFrameContext (unaryLabel f.val) w) (priceOrder_lookup G j)
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hm (Machine.runs_identityWord w)) hi
  have hFrame : Machine.frameEntry.runs (unaryLabel (G.priceOrderEquiv j).val)
      (batchEntryWord (unaryLabel (G.priceOrderEquiv j).val)) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (unaryLabel (G.priceOrderEquiv j).val)
  exact Machine.runs_compose _ _ _ _ _ h hFrame

def Machine.scanOrder : Machine := (Machine.edgeCount.pairOutput Machine.identityWord).compose (Machine.indexedBatch priceAtRank)

theorem Machine.runs_scanOrder (G : Graph) :
    Machine.scanOrder.runs (graphWord G) (wordBatch (G.priceOrder.map fun j => List.replicate j.val true)) := by
  have hm := Machine.runs_edgeCount G []
  rw [List.append_nil] at hm
  have hb := Machine.runs_indexedBatch priceAtRank G.m (graphWord G)
    (fun j => batchEntryWord (List.replicate (G.priceOrderEquiv j).val true)) (runs_priceAtRank G)
  have he : (List.ofFn fun j => batchEntryWord (List.replicate (G.priceOrderEquiv j).val true)).flatten =
      wordBatch (G.priceOrder.map fun j => List.replicate j.val true) := by
    simp only [wordBatch,Graph.priceOrder,List.flatMap_def,List.map_ofFn,Function.comp_def]
  rw [he] at hb
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hm (Machine.runs_identityWord _)) hb

private def noEarlierEqual : WordQuery compareSlotWord
    (fun a => [decide (a.2 < a.1.2 → a.1.1.c a.2 ≠ a.1.1.c a.1.2)]) :=
  let raw := WordQuery.id compareSlotWord
  let dataWord := raw.right
  let prices : WordQuery compareSlotWord (fun a => (List.ofFn a.1.1.c).flatMap ratWord) :=
    dataWord.right.mapOutput Machine.graphPriceVector (fun a => by
      simpa only [List.append_nil,vectorWord] using Machine.runs_graphPriceVector a.1.1 [])
  let a := raw.left.ratAt prices
  let b := dataWord.left.ratAt prices
  let different := (a.lessRat b).orBit (b.lessRat a)
  let earlier := raw.left.natValue.compareNat dataWord.left.natValue
  (earlier.notBit.orBit different).castOutput fun a => by
    simp only [List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,Fin.lt_def]
    have he : a.1.1.c a.2 < a.1.1.c a.1.2 ∨ a.1.1.c a.1.2 < a.1.1.c a.2 ↔ a.1.1.c a.2 ≠ a.1.1.c a.1.2 :=
      ⟨fun h => h.elim ne_of_lt ne_of_gt,lt_or_gt_of_ne⟩
    rw [he]
    tauto

private def firstPriceQuery : WordQuery rankWord (fun a => [decide (a.1.firstAtPrice a.2)]) :=
  let raw := WordQuery.id rankWord
  let m : WordQuery rankWord (fun a => List.replicate a.1.m true) :=
    raw.right.mapOutput Machine.edgeCount (fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.1 [])
  (m.pair raw).mapOutput (Machine.indexedAll noEarlierEqual.machine) fun a => by
    have h := Machine.runs_indexedAll noEarlierEqual.machine a.1.m (rankWord a)
      (fun f => f < a.2 → a.1.c f ≠ a.1.c a.2) (fun f => noEarlierEqual.runs ⟨a,f⟩)
    have he : decide (∀ f : E a.1, f < a.2 → a.1.c f ≠ a.1.c a.2) = decide (a.1.firstAtPrice a.2) :=
      decide_eq_decide.mpr Iff.rfl
    rwa [he] at h

def Machine.firstAtPrice : Machine := firstPriceQuery.machine

theorem Machine.runs_firstAtPrice (G : Graph) (e : E G) :
    Machine.firstAtPrice.runs (frameWord (List.replicate e.val true) (graphWord G)) [decide (G.firstAtPrice e)] :=
  firstPriceQuery.runs ⟨G,e⟩

end WeightedECSS
