module

public import Solution.Paths.CoverChoices
public import Solution.Paths.HeavyIntervals
import Solution.Ascending.GuideMasks
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.MaskOperations
import Solution.Machines.RationalComparison
import Solution.Parameters

/-! At a heavy uncovered position, add a candidate interval reaching farthest right. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def heavyStateWord (G : Graph) (g : Guide G) (w : ℕ) (lo hi : E G → ℕ) (X A : Edges G) : Word :=
  frameFields [List.replicate G.m true,maskFamilyWord (intervalMask w lo hi),intervalNumbersTable lo hi,guideWord g,setWord X] (setWord A)

noncomputable def Machine.heavyIntervalStep : Machine :=
  let state := Machine.keepFrameContext
  let p := Machine.takeFramePayload.compose Machine.takeUnaryPrefix
  let m := state.compose (Machine.frameField 0)
  let masks := state.compose (Machine.frameField 1)
  let table := state.compose (Machine.frameField 2)
  let guide := state.compose (Machine.frameField 3)
  let X := state.compose (Machine.frameField 4)
  let A := state.compose (Machine.dropFrameFields 5)
  let candidates := (m.pairOutput (p.pairOutput (masks.pairOutput X))).compose Machine.coveringRows
  let covered := (m.pairOutput (p.pairOutput (masks.pairOutput A))).compose Machine.maskFamilyCoversPoint
  let mass := (candidates.pairOutput guide).compose Machine.maskedGuideSum
  let heavy := ((mass.concatOutput (Machine.constantOutput (ratWord tinyT))).compose Machine.lessRat).negateBit
  let choose := (m.pairOutput (table.pairOutput candidates)).compose Machine.farthestRightInterval
  let next := (choose.pairOutput A).compose Machine.insertMaskBit
  let selected := (heavy.andQuery covered.negateBit).chooseQuery next A
  m.pairOutput (masks.pairOutput (table.pairOutput (guide.pairOutput (X.pairOutput selected))))

set_option maxHeartbeats 600000 in
theorem Machine.runs_heavyIntervalStep (G : Graph) (g : Guide G) {w : ℕ} (lo hi : E G → ℕ)
    (X A : Edges G) (p : Fin w) :
    ∃ B, Machine.heavyIntervalStep.runs (frameWord (heavyStateWord G g w lo hi X A) (unaryIndexWord p.val))
      (heavyStateWord G g w lo hi X B) ∧ IntervalScanStep lo hi X (realPoint g) (tinyT : ℝ) p.val A B := by
  let R := intervalMask w lo hi
  let fields := [List.replicate G.m true,maskFamilyWord R,intervalNumbersTable lo hi,guideWord g,setWord X]
  let state := heavyStateWord G g w lo hi X A
  let lab := unaryIndexWord p.val
  let input := frameWord state lab
  let C := X.filter fun e => p ∈ R e
  let condition := (tinyT : ℝ) ≤ intervalMass lo hi X (realPoint g) p.val ∧ p.val ∉ intervalUnion lo hi A
  have hS := Machine.runs_keepFrameContext state lab
  have hL := Machine.runs_takeFramePayload state lab
  have hm := Machine.runs_frameField fields (setWord A) 0 (by simp [fields])
  have hR := Machine.runs_frameField fields (setWord A) 1 (by simp [fields])
  have ht := Machine.runs_frameField fields (setWord A) 2 (by simp [fields])
  have hg := Machine.runs_frameField fields (setWord A) 3 (by simp [fields])
  have hx := Machine.runs_frameField fields (setWord A) 4 (by simp [fields])
  have ha := Machine.runs_dropFrameFields fields (setWord A) 5 (by simp [fields])
  change (Machine.frameField 0).runs state (List.replicate G.m true) at hm
  change (Machine.frameField 1).runs state (maskFamilyWord R) at hR
  change (Machine.frameField 2).runs state (intervalNumbersTable lo hi) at ht
  change (Machine.frameField 3).runs state (guideWord g) at hg
  change (Machine.frameField 4).runs state (setWord X) at hx
  change (Machine.dropFrameFields 5).runs state (setWord A) at ha
  have hM := Machine.runs_compose _ _ _ _ _ hS hm
  have hmask := Machine.runs_compose _ _ _ _ _ hS hR
  have htable := Machine.runs_compose _ _ _ _ _ hS ht
  have hG := Machine.runs_compose _ _ _ _ _ hS hg
  have hX := Machine.runs_compose _ _ _ _ _ hS hx
  have hA := Machine.runs_compose _ _ _ _ _ hS ha
  have hprefix : Machine.takeUnaryPrefix.runs lab (List.replicate p.val true) := by
    simpa only [lab,unaryIndexWord] using Machine.runs_takeUnaryPrefix p.val []
  have hp := Machine.runs_compose _ _ _ _ _ hL hprefix
  have hC := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hM
    (Machine.runs_pairOutput _ _ input _ _ hp (Machine.runs_pairOutput _ _ input _ _ hmask hX)))
    (Machine.runs_coveringRows R X p)
  have hcovered := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hM
    (Machine.runs_pairOutput _ _ input _ _ hp (Machine.runs_pairOutput _ _ input _ _ hmask hA)))
    (Machine.runs_maskFamilyCoversPoint R A p)
  have hmass := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hC hG)
    (Machine.runs_maskedGuideSum g C)
  have hcmp := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hmass
    (Machine.runs_constantOutput (ratWord tinyT) input)) (Machine.runs_lessRat (G.cost g C) tinyT)
  have h := Machine.runs_andQuery _ _ (Machine.runs_negateBit _ hcmp) (Machine.runs_negateBit _ hcovered)
  have memR (e : E G) : p ∈ R e ↔ p.val ∈ interval lo hi e := by simp [R,intervalMask]
  have hCeq : C = X.filter (fun e => p.val ∈ interval lo hi e) := by
    ext e
    simp only [C,mem_filter,memR]
  have hme : (G.cost g C : ℝ) = intervalMass lo hi X (realPoint g) p.val := by
    simp only [Graph.cost,Rat.cast_sum,intervalMass,realPoint,hCeq]
  have hcover : p ∈ A.biUnion R ↔ p.val ∈ intervalUnion lo hi A := by simp only [mem_biUnion,memR,intervalUnion]
  have heq : (!decide (G.cost g C < tinyT) && !decide (p ∈ A.biUnion R)) = decide condition := by
    simp only [← decide_not,← Bool.decide_and,not_lt]
    apply decide_eq_decide.mpr
    have hcast : tinyT ≤ G.cost g C ↔ (tinyT : ℝ) ≤ (G.cost g C : ℝ) := by norm_cast
    exact and_congr (hcast.trans (hme ▸ Iff.rfl)) (not_congr hcover)
  rw [heq] at h
  by_cases hcond : condition
  · have hNonempty : C.Nonempty := by
      by_contra hn
      have he : C = ∅ := not_nonempty_iff_eq_empty.mp hn
      have hm : (G.cost g C : ℝ) = 0 := by simp [he,Graph.cost]
      have ht : 0 < (tinyT : ℝ) := by exact_mod_cast tinyT_pos
      have hc : (tinyT : ℝ) ≤ intervalMass lo hi X (realPoint g) p.val := hcond.1
      rw [← hme,hm] at hc
      exact ht.not_ge hc
    obtain ⟨e,he,hmax,hchoose⟩ := Machine.runs_farthestRightInterval lo hi C hNonempty
    have hchoose' := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hM
      (Machine.runs_pairOutput _ _ input _ _ htable hC)) hchoose
    have hins := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hchoose' hA)
      (Machine.runs_insertMaskBit A e)
    refine ⟨insert e A,?_,?_⟩
    · exact Machine.runs_pairOutput _ _ input _ _ hM (Machine.runs_pairOutput _ _ input _ _ hmask
        (Machine.runs_pairOutput _ _ input _ _ htable (Machine.runs_pairOutput _ _ input _ _ hG
        (Machine.runs_pairOutput _ _ input _ _ hX (Machine.runs_chooseQuery _ _ _ h (fun _ => hins)
          (fun hf => (Bool.false_ne_true (hf.symm.trans (decide_eq_true hcond))).elim))))))
    · have hcond' : (tinyT : ℝ) ≤ intervalMass lo hi X (realPoint g) p.val ∧ p.val ∉ intervalUnion lo hi A := hcond
      rw [IntervalScanStep,ite_eq_left hcond']
      obtain ⟨heX,heP⟩ := mem_filter.mp he
      exact ⟨e,heX,(memR e).mp heP,fun f hf hp => hmax f (mem_filter.mpr ⟨hf,(memR f).mpr hp⟩),rfl⟩
  · refine ⟨A,?_,?_⟩
    · exact Machine.runs_pairOutput _ _ input _ _ hM (Machine.runs_pairOutput _ _ input _ _ hmask
        (Machine.runs_pairOutput _ _ input _ _ htable (Machine.runs_pairOutput _ _ input _ _ hG
        (Machine.runs_pairOutput _ _ input _ _ hX (Machine.runs_chooseQuery _ _ _ h
          (fun ht => (hcond (of_decide_eq_true ht)).elim) (fun _ => hA))))))
    · have hn : ¬ ((tinyT : ℝ) ≤ intervalMass lo hi X (realPoint g) p.val ∧ p.val ∉ intervalUnion lo hi A) := hcond
      rw [IntervalScanStep,ite_eq_right hn]

end WeightedECSS
