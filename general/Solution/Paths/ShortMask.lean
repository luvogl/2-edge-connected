module

public import Solution.Paths.IntervalTables
public import Solution.Paths.PairMask
public import Solution.Paths.ShortPairs
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedQueries
import Solution.Machines.RationalComparison
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryLookups
import Solution.Optimization.ResidueTest

/-! Read the occupied starts of length-three retained intervals. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

noncomputable def Machine.equalRatFrame : Machine :=
  let forward := (Machine.keepFrameContext.concatOutput Machine.takeFramePayload).compose Machine.lessRat
  let backward := (Machine.takeFramePayload.concatOutput Machine.keepFrameContext).compose Machine.lessRat
  (forward.orQuery backward).negateBit

theorem Machine.runs_equalRatFrame (a b : ℚ) :
    Machine.equalRatFrame.runs (frameWord (ratWord a) (ratWord b)) [decide (a = b)] := by
  let w := frameWord (ratWord a) (ratWord b)
  have h₁ := Machine.runs_keepFrameContext (ratWord a) (ratWord b)
  have h₂ := Machine.runs_takeFramePayload (ratWord a) (ratWord b)
  have hf := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ h₁ h₂) (Machine.runs_lessRat a b)
  have hb := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ h₂ h₁) (Machine.runs_lessRat b a)
  have h := Machine.runs_negateBit _ (Machine.runs_orQuery _ _ hf hb)
  have he : (! (decide (a < b) || decide (b < a))) = decide (a = b) := by
    rw [← Bool.decide_or,← decide_not]
    exact decide_eq_decide.mpr (by simp [le_antisymm_iff,not_lt])
  rwa [he] at h

private noncomputable def shortLabelQuery : Machine :=
  let e := Machine.frameField 0
  let k := Machine.frameField 1
  let table := Machine.frameField 2
  let Y := Machine.dropFrameFields 3
  let marked := (e.pairOutput Y).compose Machine.bitAt
  let row := (e.pairOutput table).compose Machine.batchAt
  let lo := row.compose Machine.keepFrameContext
  let hi := row.compose Machine.takeFramePayload
  let start := k.compose ((Machine.unaryLengthAffine 2 1).compose Machine.unaryRat)
  let stop := k.compose ((Machine.unaryLengthAffine 2 4).compose Machine.unaryRat)
  let left := (lo.pairOutput start).compose Machine.equalRatFrame
  let right := (hi.pairOutput stop).compose Machine.equalRatFrame
  marked.andQuery (left.andQuery right)

private theorem runs_shortLabelQuery {m : ℕ} (lo hi : Fin m → ℕ) (Y : Finset (Fin m)) (k : ℕ) (e : Fin m) :
    shortLabelQuery.runs (frameFields [List.replicate e.val true,List.replicate k true,intervalNumbersTable lo hi] (setWord Y))
      [decide (e ∈ Y ∧ lo e = 2*k+1 ∧ hi e = 2*k+4)] := by
  let fields := [List.replicate e.val true,List.replicate k true,intervalNumbersTable lo hi]
  let x := frameFields fields (setWord Y)
  have he := Machine.runs_frameField fields (setWord Y) 0 (by simp [fields])
  have hk := Machine.runs_frameField fields (setWord Y) 1 (by simp [fields])
  have ht := Machine.runs_frameField fields (setWord Y) 2 (by simp [fields])
  have hy := Machine.runs_dropFrameFields fields (setWord Y) 3 (by simp [fields])
  change (Machine.frameField 0).runs x (List.replicate e.val true) at he
  change (Machine.frameField 1).runs x (List.replicate k true) at hk
  change (Machine.frameField 2).runs x (intervalNumbersTable lo hi) at ht
  change (Machine.dropFrameFields 3).runs x (setWord Y) at hy
  have hb := Machine.runs_bitAt (setWord Y) e.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
  have hsel := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ he hy) hb
  have hr := Machine.runs_batchAt (List.ofFn fun e => numbersRow (lo e) (hi e)) e.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hr
  have hrow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ he ht) hr
  have hl := Machine.runs_compose _ _ _ _ _ hrow (Machine.runs_keepFrameContext (ratWord (lo e)) (ratWord (hi e)))
  have hh := Machine.runs_compose _ _ _ _ _ hrow (Machine.runs_takeFramePayload (ratWord (lo e)) (ratWord (hi e)))
  have htarget (c : ℕ) : ((Machine.unaryLengthAffine 2 c).compose Machine.unaryRat).runs
      (List.replicate k true) (ratWord ((2*k+c : ℕ) : ℚ)) := by
    have h := Machine.runs_unaryLengthAffine 2 c (List.replicate k true)
    simp only [List.length_replicate,mul_comm k 2] at h
    exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_unaryRat (2*k+c))
  have hL := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hl
    (Machine.runs_compose _ _ _ _ _ hk (htarget 1))) (Machine.runs_equalRatFrame (lo e) ((2*k+1 : ℕ) : ℚ))
  have hH := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hh
    (Machine.runs_compose _ _ _ _ _ hk (htarget 4))) (Machine.runs_equalRatFrame (hi e) ((2*k+4 : ℕ) : ℚ))
  have heL : decide ((lo e : ℚ) = ((2*k+1 : ℕ) : ℚ)) = decide (lo e = 2*k+1) := decide_eq_decide.mpr (by norm_cast)
  have heH : decide ((hi e : ℚ) = ((2*k+4 : ℕ) : ℚ)) = decide (hi e = 2*k+4) := decide_eq_decide.mpr (by norm_cast)
  rw [heL] at hL
  rw [heH] at hH
  simpa only [shortLabelQuery,← Bool.decide_and] using Machine.runs_andQuery _ _ hsel (Machine.runs_andQuery _ _ hL hH)

private noncomputable def shortStartQuery : Machine :=
  let m := Machine.frameField 1
  let k := Machine.frameField 0
  (m.pairOutput (k.pairOutput (Machine.dropFrameFields 2))).compose (Machine.indexedExists shortLabelQuery)

private theorem runs_shortStartQuery (G : Graph) {F J Y : Edges G} {r : V G} (hT : G.tree (F ∪ J))
    (hO : G.ChainOrder (F ∪ J) r) (hy : ∀ e ∈ Y, 2 ≤ (G.route (F ∪ J) e ∩ J).card) (k : ℕ) :
    shortStartQuery.runs (frameFields [List.replicate k true,List.replicate G.m true,
      intervalNumbersTable (G.longLeft F J r true) (G.longRight F J r true)] (setWord Y))
      [decide (k ∈ G.shortStarts F J Y r)] := by
  let lo := G.longLeft F J r true
  let hi := G.longRight F J r true
  let t := intervalNumbersTable lo hi
  let fields := [List.replicate k true,List.replicate G.m true,t]
  let w := frameFields fields (setWord Y)
  have hk := Machine.runs_frameField fields (setWord Y) 0 (by simp [fields])
  have hm := Machine.runs_frameField fields (setWord Y) 1 (by simp [fields])
  have ht := Machine.runs_dropFrameFields fields (setWord Y) 2 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate k true) at hk
  change (Machine.frameField 1).runs w (List.replicate G.m true) at hm
  change (Machine.dropFrameFields 2).runs w (frameWord t (setWord Y)) at ht
  have hb := Machine.runs_indexedExists shortLabelQuery G.m (frameFields [List.replicate k true,t] (setWord Y))
    (fun e => e ∈ Y ∧ lo e = 2*k+1 ∧ hi e = 2*k+4) (runs_shortLabelQuery lo hi Y k)
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hm
    (Machine.runs_pairOutput _ _ w _ _ hk ht)) hb
  have he : (∃ e ∈ Y, lo e = 2*k+1 ∧ hi e = 2*k+4) ↔ k ∈ G.shortStarts F J Y r := by
    constructor
    · rintro ⟨e,he,hlo,hhi⟩
      have hlen : hi e-lo e = 3 := by omega
      have heq : G.shortStart F J r e = k := by change lo e / 2 = k; omega
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hlen⟩,heq⟩
    · intro hk
      obtain ⟨e,he,heq⟩ := mem_image.mp hk
      have hs := (G.shortStart_bounds hT hO hy he).2
      rw [heq] at hs
      exact ⟨e,(mem_filter.mp he).1,hs.1,hs.2⟩
  simpa only [shortStartQuery,he] using h

noncomputable def Machine.shortStartMask : Machine := Machine.indexedBatch shortStartQuery

theorem Machine.runs_shortStartMask (G : Graph) {F J Y : Edges G} {r : V G} (hT : G.tree (F ∪ J))
    (hO : G.ChainOrder (F ∪ J) r) (hy : ∀ e ∈ Y, 2 ≤ (G.route (F ∪ J) e ∩ J).card) (w : ℕ) :
    Machine.shortStartMask.runs (frameFields [List.replicate w true,List.replicate G.m true,
      intervalNumbersTable (G.longLeft F J r true) (G.longRight F J r true)] (setWord Y))
      (setWord (natMask w (G.shortStarts F J Y r))) := by
  have h := Machine.runs_indexedBatch shortStartQuery w (frameFields [List.replicate G.m true,
    intervalNumbersTable (G.longLeft F J r true) (G.longRight F J r true)] (setWord Y))
    (fun k : Fin w => [decide (k.val ∈ G.shortStarts F J Y r)]) (fun k => runs_shortStartQuery G hT hO hy k.val)
  rw [flatten_ofFn_singleton] at h
  simpa only [Machine.shortStartMask,setWord,natMask,mem_filter,mem_univ,true_and,frameFields,
    List.foldr_cons,List.foldr_nil] using h

end WeightedECSS
