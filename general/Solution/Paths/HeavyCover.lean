module

public import Solution.Paths.HeavyStep
public import Solution.Paths.IntervalRetention
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.MaskCover
import Solution.Machines.UnaryIndices
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms
import Solution.Parameters

/-! Scan every possible interval position and return the heavy interval witnesses. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def heavyCoverInput (G : Graph) (g : Guide G) (F J X : Edges G) (r : V G) : Word :=
  frameFields [chainContextWord G F J r,guideWord g] (setWord X)

private noncomputable def prepareHeavy : Machine :=
  let c := Machine.frameField 0
  let guide := Machine.frameField 1
  let X := Machine.dropFrameFields 2
  let empty := X.compose (Machine.mapWord (fun _ => [false]) [])
  let m := c.compose Machine.longContextCount
  let width := c.compose Machine.longContextWidth
  let numbers := c.compose (Machine.chainNumbersTable false)
  let masks := (m.pairOutput (width.pairOutput numbers)).compose Machine.intervalMaskTable
  let state := m.pairOutput (masks.pairOutput (numbers.pairOutput (guide.pairOutput (X.pairOutput empty))))
  state.pairOutput (width.compose Machine.listUnaryIndices)

private theorem runs_prepareHeavy (G : Graph) (g : Guide G) {F J : Edges G} (X : Edges G) {r : V G}
    (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r) :
    prepareHeavy.runs (heavyCoverInput G g F J X r)
      (frameWord (heavyStateWord G g G.longWidth (G.longLeft F J r false) (G.longRight F J r false) X ∅)
        (wordBatch ((List.finRange G.longWidth).map fun p => unaryIndexWord p.val))) := by
  let fields := [chainContextWord G F J r,guideWord g]
  let c := chainContextWord G F J r
  let x := heavyCoverInput G g F J X r
  let lo := G.longLeft F J r false
  let hi := G.longRight F J r false
  have hc := Machine.runs_frameField fields (setWord X) 0 (by simp [fields])
  have hg := Machine.runs_frameField fields (setWord X) 1 (by simp [fields])
  have hx := Machine.runs_dropFrameFields fields (setWord X) 2 (by simp [fields])
  change (Machine.frameField 0).runs x c at hc
  change (Machine.frameField 1).runs x (guideWord g) at hg
  change (Machine.dropFrameFields 2).runs x (setWord X) at hx
  have he := Machine.runs_mapWord (fun _ => [false]) [] (setWord X)
  have heq : (setWord X).flatMap (fun _ => [false]) ++ [] = setWord (∅ : Edges G) := by
    simp [setWord,← List.map_eq_flatMap,List.map_ofFn,Function.comp_def]
  rw [heq] at he
  have hZ := Machine.runs_compose _ _ _ _ _ hx he
  have hm := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_longContextCount G F J r)
  have hw := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_longContextWidth G F J r)
  have hn := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_chainNumbersTable G hT hO false)
  have hb := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hm
    (Machine.runs_pairOutput _ _ x _ _ hw hn)) (Machine.runs_intervalMaskTable G.longWidth lo hi)
  have hS := Machine.runs_pairOutput _ _ x _ _ hm (Machine.runs_pairOutput _ _ x _ _ hb
    (Machine.runs_pairOutput _ _ x _ _ hn (Machine.runs_pairOutput _ _ x _ _ hg (Machine.runs_pairOutput _ _ x _ _ hx hZ))))
  have hj := Machine.runs_listUnaryIndices G.longWidth
  have hMap : (List.range G.longWidth).map unaryIndexWord = (List.finRange G.longWidth).map (fun p => unaryIndexWord p.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [hMap] at hj
  exact Machine.runs_pairOutput _ _ x _ _ hS (Machine.runs_compose _ _ _ _ _ hw hj)

private theorem coverTrace (G : Graph) (g : Guide G) {w : ℕ} (lo hi : E G → ℕ) (X : Edges G)
    (step : Fin w → Edges G → Edges G)
    (hstep : ∀ p A, Machine.heavyIntervalStep.runs (frameWord (heavyStateWord G g w lo hi X A) (unaryIndexWord p.val))
      (heavyStateWord G g w lo hi X (step p A))) (A : Edges G) (ls : List (Fin w)) :
    WidthPreservingWordFold Machine.heavyIntervalStep (heavyStateWord G g w lo hi X A)
      (ls.map fun p => unaryIndexWord p.val)
      (heavyStateWord G g w lo hi X (ls.foldl (fun A p => step p A) A)) := by
  induction ls generalizing A with
  | nil => exact .nil _
  | cons p ls ih =>
    refine .cons (hstep p A) ?_ (ih _)
    simp [heavyStateWord,frameFields,frameWord_length,setWord]

noncomputable def Machine.heavyCover : Machine :=
  prepareHeavy.compose ((Machine.foldWords Machine.heavyIntervalStep).compose (Machine.dropFrameFields 5))

theorem Machine.runs_heavyCover (G : Graph) (g : Guide G) {F J : Edges G} (X : Edges G) {r : V G}
    (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r) (hy : ∀ e ∈ X, 0 ≤ realPoint g e) :
    let L := G.longLeft F J r false
    let U := G.longRight F J r false
    ∃ B ⊆ X, Machine.heavyCover.runs (heavyCoverInput G g F J X r) (setWord B) ∧
      (∀ p, (tinyT : ℝ) ≤ intervalMass L U X (realPoint g) p → p ∈ intervalUnion L U B) ∧
      (B.card : ℝ) ≤ (∑ e ∈ X, realPoint g e)/tinyT := by
  let w := G.longWidth
  let lo := G.longLeft F J r false
  let hi := G.longRight F J r false
  let ls := List.finRange w
  choose step hstep using fun (p : Fin w) (A : Edges G) => Machine.runs_heavyIntervalStep G g lo hi X A p
  let Y := ls.foldl (fun A p => step p A) ∅
  have hcover := Machine.runs_foldWords _ _ _ _ (coverTrace G g lo hi X step (fun p A => (hstep p A).1) ∅ ls)
  let fields := [List.replicate G.m true,maskFamilyWord (intervalMask w lo hi),intervalNumbersTable lo hi,guideWord g,setWord X]
  have hout := Machine.runs_dropFrameFields fields (setWord Y) 5 (by simp [fields])
  change (Machine.dropFrameFields 5).runs (heavyStateWord G g w lo hi X Y) (setWord Y) at hout
  have hM := Machine.runs_compose _ _ _ _ _ (runs_prepareHeavy G g X hT hO) (Machine.runs_compose _ _ _ _ _ hcover hout)
  let sets (n : ℕ) := (ls.take n).foldl (fun A p => step p A) (∅ : Edges G)
  have h0 : sets 0 = ∅ := rfl
  have hstep' (p : ℕ) (hp : p < w) : IntervalScanStep lo hi X (realPoint g) (tinyT : ℝ) p (sets p) (sets (p+1)) := by
    have hl : p < ls.length := by simpa [ls] using hp
    have heq : ls[p]'hl = (⟨p,hp⟩ : Fin w) := by apply Fin.ext; simp [ls]
    have heq' : sets (p+1) = step ⟨p,hp⟩ (sets p) := by
      simp only [sets,List.take_succ_eq_append_getElem hl,List.foldl_append,List.foldl_cons,List.foldl_nil,heq]
    rw [heq']
    exact (hstep ⟨p,hp⟩ (sets p)).2
  have ht : 0 < (tinyT : ℝ) := by exact_mod_cast tinyT_pos
  have h := interval_scan_bound ht hy (fun e _ => G.longRight_lt_width F J r false e) sets h0 hstep'
  have htake : ls.take w = ls := List.take_of_length_le (by simp [ls])
  have heq : sets w = Y := by simp only [sets,Y,htake]
  rw [heq] at h
  exact ⟨Y,h.1,hM,h.2.1,h.2.2⟩

end WeightedECSS
