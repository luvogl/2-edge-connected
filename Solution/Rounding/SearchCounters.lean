module

public import Solution.Rounding.BoxSearchBounds
public import Solution.Optimization.RationalQueries
import Solution.Machines.BatchLength
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphHeader
import Solution.Machines.NaturalQueries
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordTransforms

/-! Store the coefficients of the current guide as bounded unary counters. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

structure SearchCounters (G : Graph) where
  unitHits : E G → ℕ
  gains : E G → ℕ
  losses : E G → ℕ

namespace SearchCounters

variable {G : Graph}

@[expose] def zero (G : Graph) : SearchCounters G := ⟨fun _ => 0,fun _ => 0,fun _ => 0⟩

@[expose] def row (c : SearchCounters G) (i : E G) : Word :=
  List.replicate (c.unitHits i) true ++ false ::
    (List.replicate (c.gains i) true ++ false :: List.replicate (c.losses i) true)

@[expose] def word (c : SearchCounters G) : Word := wordBatch (List.ofFn c.row)

@[expose] def advance (c : SearchCounters G) (d : Correction G) : SearchCounters G :=
  ⟨fun i => c.unitHits i + (decide (i ∈ d.unitEdges)).toNat,
    fun i => c.gains i + (decide (i ∈ d.pricedEdges)).toNat,
    fun i => c.losses i + (decide (i ∈ d.negativeEdges)).toNat⟩

@[expose] def point (c : SearchCounters G) (step : ℚ) : Guide G :=
  fun e => step * (c.unitHits e+G.c e*((c.gains e:ℚ)-c.losses e))

@[expose] def guide (c : SearchCounters G) (K : ℚ) : Guide G := c.point (searchStep K G.m)

lemma point_zero (G : Graph) (step : ℚ) : realPoint ((zero G).point step) = fun _ => 0 := by
  funext e
  simp only [realPoint,point,zero,Nat.cast_zero,sub_self,mul_zero,add_zero,Rat.cast_zero]

lemma guide_zero (G : Graph) (K : ℚ) : realPoint ((zero G).guide K) = fun _ => 0 := point_zero G _

lemma point_advance (c : SearchCounters G) (d : Correction G) (step : ℚ) (e : E G) :
    realPoint ((c.advance d).point step) e = realPoint (c.point step) e + (step : ℝ)*d.normal e := by
  simp only [realPoint,point,advance,Correction.normal]
  push_cast
  by_cases hu : e ∈ d.unitEdges <;> by_cases hp : e ∈ d.pricedEdges <;> by_cases hn : e ∈ d.negativeEdges <;>
    simp only [hu,hp,hn,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false,Nat.cast_one,Nat.cast_zero,
      ite_true,ite_false] <;> ring

lemma guide_advance (c : SearchCounters G) (d : Correction G) (K : ℚ) (e : E G) :
    realPoint ((c.advance d).guide K) e = realPoint (c.guide K) e + ((searchStep K G.m : ℚ) : ℝ)*d.normal e :=
  point_advance c d _ e

private lemma row_length (c : SearchCounters G) (i : E G) :
    (c.row i).length = c.unitHits i + c.gains i + c.losses i + 2 := by
  simp only [row,List.length_append,List.length_cons,List.length_replicate]
  omega

lemma advance_length (c : SearchCounters G) (d : Correction G) :
    (c.advance d).word.length ≤ c.word.length + 6*G.m := by
  have hLen (x : SearchCounters G) : x.word.length = ∑ i, (2*(x.row i).length+1) := by
    simp only [word,wordBatch,List.flatMap_def,List.length_flatten,List.map_ofFn,
      Function.comp_def,batch_entry_word_length,List.sum_ofFn]
  rw [hLen,hLen]
  calc
    _ ≤ ∑ i : E G, (2*(c.row i).length+1+6) := by
      apply sum_le_sum
      intro i _
      have hb (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
      have hu := hb (decide (i ∈ d.unitEdges))
      have hp := hb (decide (i ∈ d.pricedEdges))
      have hn := hb (decide (i ∈ d.negativeEdges))
      simp only [row_length,advance]
      omega
    _ = _ := by simp [sum_add_distrib,Nat.mul_comm]

def Machine.initSearchCounters : Machine :=
  (Machine.identityWord.pairOutput (Machine.constantWord (batchEntryWord [false,false]))).compose Machine.repeatWord

theorem Machine.runs_initSearchCounters (G : Graph) :
    Machine.initSearchCounters.runs (List.replicate G.m true) (zero G).word := by
  have h := Machine.runs_repeatWord G.m (batchEntryWord [false,false])
  have he : (List.replicate G.m (batchEntryWord [false,false])).flatten = (zero G).word := by
    have hRows : (zero G).row = fun _ : E G => [false,false] := rfl
    simp only [word,hRows,wordBatch,List.ofFn_const,List.flatMap_def,List.map_replicate]
  rw [he] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _
    (Machine.runs_identityWord _) (Machine.runs_constantWord _ _)) h

private structure UpdateInput where
  G : Graph
  c : SearchCounters G
  d : Correction G

private def updateWord (a : UpdateInput) : Word := frameWord a.c.word (a.d.word)

private def updateData (a : UpdateInput) : Word :=
  frameWord a.c.word (frameWord (setWord a.d.unitEdges) (frameWord (setWord a.d.pricedEdges) (setWord a.d.negativeEdges)))

private def updateInput : WordQuery updateWord updateData :=
  let fields := WordQuery.id updateWord
  let size := fields.left.mapOutput Machine.batchUnaryLength fun a => by
    simpa only [word,List.length_ofFn] using Machine.runs_batchUnaryLength (List.ofFn a.c.row)
  let first := (size.pair fields.right).mapOutput Machine.frameCountedPrefix fun a => by
    simpa only [setWord,List.length_ofFn,Correction.word,List.append_assoc] using
      Machine.runs_frameCountedPrefix (setWord a.d.unitEdges) (setWord a.d.pricedEdges ++ setWord a.d.negativeEdges)
  let second := (size.pair first.right).mapOutput Machine.frameCountedPrefix fun a => by
    simpa only [setWord,List.length_ofFn] using
      Machine.runs_frameCountedPrefix (setWord a.d.pricedEdges) (setWord a.d.negativeEdges)
  fields.left.pair (first.left.pair second)

private abbrev CountIndex := (a : UpdateInput) × E a.G

private def updateIndex (x : CountIndex) : Word := frameWord (List.replicate x.2.val true) (updateData x.1)

private def hitWord {A : Type} {input : A → Word} {p : A → Bool} (bit : WordQuery input (fun a => [p a])) :
    WordQuery input (fun a => List.replicate (p a).toNat true) :=
  (bit.choose (WordQuery.const input [true]) (WordQuery.const input [])).castOutput fun a => by
    cases h : p a <;> rfl

private def firstCount {A : Type} {input tail : A → Word} {n : A → ℕ}
    (q : WordQuery input (fun a => List.replicate (n a) true ++ false :: tail a)) :
    WordQuery input (fun a => List.replicate (n a) true) :=
  q.mapOutput Machine.takeUnaryPrefix fun a => Machine.runs_takeUnaryPrefix (n a) (tail a)

private def afterCount {A : Type} {input tail : A → Word} {n : A → ℕ}
    (q : WordQuery input (fun a => List.replicate (n a) true ++ false :: tail a)) :
    WordQuery input tail :=
  q.mapOutput Machine.dropUnaryPrefix fun a => Machine.runs_dropUnaryPrefix (n a) (tail a)

private def updateRow : WordQuery updateIndex (fun x => (x.1.c.advance x.1.d).row x.2) :=
  let fields := WordQuery.id updateIndex
  let i := fields.left
  let masks := fields.right.right
  let counts := i.batchLookup fields.right.left
  let a := firstCount counts
  let after := afterCount counts
  let b := firstCount after
  let c := afterCount after
  let u := hitWord (i.maskBit masks.left)
  let p := hitWord (i.maskBit masks.right.left)
  let n := hitWord (i.maskBit masks.right.right)
  let delim := WordQuery.const updateIndex [false]
  ((a.unaryAdd u).append (delim.append ((b.unaryAdd p).append (delim.append (c.unaryAdd n))))).castOutput fun x => by
    simp only [advance,row,List.singleton_append]

private def updateQuery : WordQuery updateWord (fun a => (a.c.advance a.d).word) :=
  let lengthQuery := (WordQuery.id updateWord).left.mapOutput Machine.batchUnaryLength fun a => by
    simpa only [word,List.length_ofFn] using Machine.runs_batchUnaryLength (List.ofFn a.c.row)
  WordQuery.indexedFramed (n := fun a : UpdateInput => a.G.m) (dataWord := updateData)
    (entry := fun a e => (a.c.advance a.d).row e) (lengthQuery.pair updateInput) updateRow

def Machine.updateSearchCounters : Machine := updateQuery.machine

theorem Machine.runs_updateSearchCounters (c : SearchCounters G) (d : Correction G) :
    Machine.updateSearchCounters.runs (frameWord c.word d.word) (c.advance d).word := updateQuery.runs ⟨G,c,d⟩

private structure GuideInput where
  G : Graph
  c : SearchCounters G
  step : ℚ

private def guideData (x : GuideInput) : Word := frameWord (ratWord x.step) (frameWord (vectorWord x.G.c) x.c.word)

private def guideIndex (x : (a : GuideInput) × E a.G) : Word :=
  frameWord (List.replicate x.2.val true) (guideData x.1)

private def guideEntry : WordQuery guideIndex (fun x => ratWord (x.1.c.point x.1.step x.2)) :=
  let fields := WordQuery.id guideIndex
  let idx := fields.left
  let step := fields.right.left
  let price := idx.ratAt fields.right.right.left
  let counts := idx.batchLookup fields.right.right.right
  let a := (firstCount counts).natValue.ratNaturals
  let after := afterCount counts
  let plus := (firstCount after).natValue.ratNaturals
  let minus := (afterCount after).natValue.ratNaturals
  step.mulRat (a.addRat (price.mulRat (plus.subRat minus)))

private def guideQuery : WordQuery guideData (fun x => vectorWord (x.c.point x.step)) :=
  let fields := WordQuery.id guideData
  let width := fields.right.right.mapOutput Machine.batchUnaryLength fun a => by
    simpa only [word,List.length_ofFn] using Machine.runs_batchUnaryLength (List.ofFn a.c.row)
  (WordQuery.indexed (n := fun a : GuideInput => a.G.m) (dataWord := guideData)
    (entry := fun a e => ratWord (a.c.point a.step e)) (width.pair fields) guideEntry).castOutput fun _ => by
    simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

def Machine.searchGuide : Machine := guideQuery.machine

theorem Machine.runs_searchPoint (c : SearchCounters G) (step : ℚ) :
    Machine.searchGuide.runs (frameWord (ratWord step) (frameWord (vectorWord G.c) c.word))
      (vectorWord (c.point step)) := guideQuery.runs ⟨G,c,step⟩

theorem Machine.runs_searchGuide (c : SearchCounters G) (K : ℚ) :
    Machine.searchGuide.runs (frameWord (ratWord (searchStep K G.m)) (frameWord (vectorWord G.c) c.word))
      (vectorWord (c.guide K)) := Machine.runs_searchPoint c _

end SearchCounters
end BoundedWeights
