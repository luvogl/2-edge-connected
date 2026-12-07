module

public import Solution.Optimization.RootedSpanningMachine
public import Solution.Rounding.OracleRegime
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.MaskOperations
import Solution.Packing.Discounts

/-! Choose a minimum-discount connecting tree from the current packed pair. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.OracleInput

open Graph

abbrev PackedInput := (a : OracleInput) × Pair a.G

@[expose] def packedWord (x : PackedInput) : Word := frameWord (x.1.G.pairWord x.2) x.1.word

private def firstArcs : WordQuery packedWord (fun x => frameWord (x.1.G.arcsWord x.2.1) (x.1.G.arcsWord x.2.2)) :=
  let fields := WordQuery.id packedWord
  let size := fields.right.pipe (edgeSize.reindex Sigma.fst)
  let width : WordQuery packedWord (fun x => List.replicate (x.1.G.m+x.1.G.m) true) :=
    (size.append size).castOutput fun _ => List.replicate_append_replicate
  (width.pair fields.left).mapOutput Machine.frameCountedPrefix fun x => by
    simpa only [Graph.arcsWord,setWord,List.length_append,List.length_ofFn,Graph.pairWord] using
      Machine.runs_frameCountedPrefix (x.1.G.arcsWord x.2.1) (x.1.G.arcsWord x.2.2)

private def eligibleEdges : WordQuery packedWord (fun x => setWord (x.1.G.free ∪ (x.2.1 ∪ x.2.2).image Prod.fst)) :=
  let fields := WordQuery.id packedWord
  let size := fields.right.pipe (edgeSize.reindex Sigma.fst)
  let left := (size.pair firstArcs.left).mapOutput Machine.projectArcs fun x => Machine.runs_projectArcs x.1.G x.2.1
  let right := (size.pair firstArcs.right).mapOutput Machine.projectArcs fun x => Machine.runs_projectArcs x.1.G x.2.2
  let free := fields.right.pipe (freeMask.reindex Sigma.fst)
  (free.unionMask (left.unionMask right)).castOutput fun x => by rw [image_union]

@[expose] def discountedWeight (K : ℚ) (a : OracleInput) (e : E a.G) : ℚ :=
  if e ∈ a.G.free then 0 else if gamma K * a.spend ≤ a.slackNumerator then a.G.c e-1 else a.G.c e*(1-a.guide e)

private def discountContext (K : ℚ) (a : OracleInput) : Word :=
  frameWord [decide (gamma K * a.spend ≤ a.slackNumerator)]
    (frameWord (setWord a.G.free) (frameWord (vectorWord a.G.c) (vectorWord a.guide)))

private def discountEntryInput (K : ℚ) (x : (a : OracleInput) × E a.G) : Word :=
  frameWord (List.replicate x.2.val true) (discountContext K x.1)

private def discountEntry (K : ℚ) : WordQuery (discountEntryInput K) (fun x => ratWord (discountedWeight K x.1 x.2)) :=
  let fields := WordQuery.id (discountEntryInput K)
  let e := fields.left
  let mode := fields.right.left
  let masks := fields.right.right
  let c := e.ratAt masks.right.left
  let g := e.ratAt masks.right.right
  let one := WordQuery.const (discountEntryInput K) (ratWord 1)
  let zero := WordQuery.const (discountEntryInput K) (ratWord 0)
  ((e.maskBit masks.left).choose zero (mode.choose (c.subRat one) (c.mulRat (one.subRat g)))).castOutput fun x => by
    by_cases h : x.2 ∈ x.1.G.free <;> by_cases h' : gamma K * x.1.spend ≤ x.1.slackNumerator <;>
      simp only [discountedWeight,decide_eq_true_eq,h,h',ite_true,ite_false]

private def discountVector (K : ℚ) : WordQuery word (fun a => vectorWord (discountedWeight K a)) :=
  let rows := WordQuery.indexed (n := fun a : OracleInput => a.G.m) (dataWord := discountContext K)
    (entry := fun a e => ratWord (discountedWeight K a e))
    (edgeSize.pair ((slackLarge K).pair (freeMask.pair (prices.pair guideValues)))) (discountEntry K)
  rows.castOutput fun _ => by simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

private def treeArgs (K : ℚ) : WordQuery packedWord (fun x => frameWord (graphWord x.1.G)
    (frameWord (vectorWord (discountedWeight K x.1)) (frameWord (setWord (x.1.G.free ∪ (x.2.1 ∪ x.2.2).image Prod.fst))
      (setWord x.1.G.free)))) :=
  let input := (WordQuery.id packedWord).right
  let wg := input.pipe (graph.reindex Sigma.fst)
  let discount := input.pipe ((discountVector K).reindex Sigma.fst)
  let free := input.pipe (freeMask.reindex Sigma.fst)
  wg.pair (discount.pair (eligibleEdges.pair free))

def discountedTree (K : ℚ) : Machine :=
  let tree := (treeArgs K).machine.compose Machine.minimumSpanning
  let free := ((WordQuery.id packedWord).right.pipe (freeMask.reindex Sigma.fst)).machine
  (tree.pairOutput free).compose (Machine.zipMasks (fun x y => x && !y))

theorem runs_discountedTree (K : ℚ) (a : OracleInput) (hx : a.G.context K (realPoint a.guide))
    (hn : 0 < a.G.n) (D : Pair a.G) (hD : a.G.packedPair ⟨0,hn⟩ D) :
    ∃ Q, a.G.minimumTree D Q (fun e =>
      if (gamma K : ℝ) ≤ a.G.slack (realPoint a.guide)/a.G.z (realPoint a.guide) then a.G.c e-1
      else a.G.c e*(1-realPoint a.guide e)) ∧
      (discountedTree K).runs (packedWord ⟨a,D⟩) (setWord Q) := by
  let S := a.G.free ∪ (D.1 ∪ D.2).image Prod.fst
  let w := discountedWeight K a
  let discount (e : E a.G) : ℝ := if (gamma K : ℝ) ≤ a.G.slack (realPoint a.guide)/a.G.z (realPoint a.guide)
    then a.G.c e-1 else a.G.c e*(1-realPoint a.guide e)
  have hz : 0 < a.G.z (realPoint a.guide) := by
    obtain ⟨_,_,_,_,_,hK,hm,hz,_,_,_⟩ := degree_accounting a.G K _ hx
    exact zero_lt_one.trans_le ((by exact_mod_cast hK : (1 : ℝ) ≤ a.G.k).trans (hm.trans hz))
  have hZero (e : E a.G) (he : e ∈ a.G.free) : w e = 0 := by simp only [w,discountedWeight,ite_eq_left he]
  have hPrice (e : E a.G) (he : e ∉ a.G.free) : (w e : ℝ) = discount e := by
    dsimp only [w,discount]
    rw [discountedWeight,ite_eq_right he]
    by_cases h : gamma K * a.spend ≤ a.slackNumerator
    · rw [ite_eq_left h,ite_eq_left ((a.slackLarge_iff K hz).mp h),Rat.cast_sub,Rat.cast_one]
    · rw [ite_eq_right h,ite_eq_right (fun h' => h ((a.slackLarge_iff K hz).mpr h')),
        Rat.cast_mul,Rat.cast_sub,Rat.cast_one,realPoint]
  have hw (e : E a.G) : 0 ≤ w e := by
    by_cases he : e ∈ a.G.free
    · rw [hZero _ he]
    · have heL : e ∈ a.G.links := mem_sdiff.mpr ⟨mem_univ _,he⟩
      have hc := (hx.2.2.1.2.2.2 e heL).1
      have hg : a.guide e ≤ 1 := by
        have hh := (cut_box a.G hx.2.2.2.2 heL).2
        change (a.guide e : ℝ) ≤ 1 at hh
        exact_mod_cast hh
      dsimp only [w]
      rw [discountedWeight,ite_eq_right he]
      split
      · exact sub_nonneg.mpr hc
      · exact mul_nonneg (a.G.nonneg e) (sub_nonneg.mpr hg)
  obtain ⟨P,hP⟩ := exists_minimum_connecting_tree a.G hD hx.2.2.1.1 discount
  have hTree : ∃ T, a.G.tree T ∧ T ⊆ S :=
    ⟨a.G.free ∪ P,hP.1.2.2,union_subset subset_union_left (hP.1.2.1.trans subset_union_right)⟩
  obtain ⟨T,hRun,hT,hFree,hTS,hMin⟩ :=
    Machine.runs_minimumSpanning a.G hn S a.G.free w hw hx.2.2.1.1 subset_union_left hZero hTree
  let Q := T \ a.G.free
  have hUnion : a.G.free ∪ Q = T := union_sdiff_of_subset hFree
  have hQ : a.G.connects D Q := by
    refine ⟨?_,?_,?_⟩
    · intro e he
      have hE := mem_sdiff.mp he
      apply mem_filter.mpr
      refine ⟨mem_sdiff.mpr ⟨mem_univ _,hE.2⟩,fun hj => (hT.1 e hE.1).2 ?_⟩
      apply joined_mono a.G _ hj
      intro f hf
      refine mem_erase.mpr ⟨?_,hFree hf⟩
      intro heq
      subst f
      exact hE.2 hf
    · intro e he
      exact (mem_union.mp (hTS (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2
    · rw [hUnion]
      exact hT
  have hEq (R : Edges a.G) (hR : a.G.connects D R) : (∑ e ∈ a.G.free ∪ R, (w e : ℝ)) = ∑ e ∈ R, discount e := by
    have hN : ∀ e ∈ R, e ∉ a.G.free := fun _ he => (mem_sdiff.mp (lo_subset_links a.G (hR.1 he))).2
    rw [sum_union (disjoint_left.mpr fun e he hr => hN e hr he),sum_eq_zero (fun e he => by rw [hZero e he,Rat.cast_zero]),zero_add]
    exact sum_congr rfl fun e he => hPrice e (hN e he)
  refine ⟨Q,⟨hQ,?_⟩,?_⟩
  · intro P hP
    have h := hMin (a.G.free ∪ P) hP.2.2 (union_subset subset_union_left (hP.2.1.trans subset_union_right))
    have hr : (∑ e ∈ T, (w e : ℝ)) ≤ ∑ e ∈ a.G.free ∪ P, (w e : ℝ) := by exact_mod_cast h
    rw [← hUnion,hEq Q hQ,hEq P hP] at hr
    exact hr
  · let x : PackedInput := ⟨a,D⟩
    have ht := Machine.runs_compose _ _ _ _ _ ((treeArgs K).runs x) hRun
    have hf := ((WordQuery.id packedWord).right.pipe (freeMask.reindex Sigma.fst)).runs x
    have h := Machine.runs_zipMasks (fun x y => x && !y) (setWord T) (setWord a.G.free)
      (by simp only [setWord,List.length_ofFn])
    rw [zipMasks_setWord (fun x y => x && !y) T a.G.free Q (fun e => by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,Q,mem_sdiff])] at h
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ (packedWord x) _ _ ht hf) h

end BoundedWeights.OracleInput
