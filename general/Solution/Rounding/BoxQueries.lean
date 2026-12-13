module

public import Solution.Rounding.GuideProjection
import Solution.Machines.SelectionQueries
import Solution.Machines.ComponentMasks
import Solution.Graph.QueryOperations
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Separate a guide from the unit box before asking for a cut. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Rounding
open Graph

structure GuideProbe where
  G : Graph
  g : Guide G

@[expose] def GuideProbe.word (a : GuideProbe) : Word :=
  frameWord (graphWord a.G) (frameWord (setWord a.G.fixedEdges) (vectorWord a.g))

@[expose] def GuideProbe.inBox (a : GuideProbe) : Prop :=
  ∀ e, (realPoint a.g e) ∈ Set.Icc (0 : ℝ) 1

private abbrev Axis := (a : GuideProbe) × E a.G
private def axisWord (r : Axis) : Word := frameWord (List.replicate r.2.val true) r.1.word

private def coord : WordQuery axisWord (fun a => ratWord (a.1.g a.2)) :=
  let raw := WordQuery.id axisWord
  raw.left.ratAt raw.right.right.right

private def below : WordQuery axisWord (fun a => [decide (a.1.g a.2 < 0)]) :=
  coord.lessRat (WordQuery.const axisWord (ratWord 0))

private def outside : WordQuery axisWord (fun a => [decide (a.1.g a.2 < 0) || decide (1 < a.1.g a.2)]) :=
  below.orBit ((WordQuery.const axisWord (ratWord 1)).lessRat coord)

private def boxNormal (r : Axis) : Guide r.1.G :=
  fun i => if r.1.g r.2 < 0 then -r.1.G.unitMask {r.2} i else r.1.G.unitMask {r.2} i

private def boxRow : WordQuery axisWord (fun a => true :: vectorWord (boxNormal a)) :=
  let raw := WordQuery.id axisWord
  let G := raw.right.left
  let m := G.edgeTicks (G := fun a => a.1.G)
  let singleton := (raw.left.pair (m.pair G)).mapOutput Machine.singletonMask
    (fun r => Machine.runs_singletonMask r.2 (graphWord r.1.G))
  let cost := singleton.maskIndicator
  let neg := negVectorQuery m cost
  let norm : WordQuery axisWord (fun a => vectorWord (boxNormal a)) :=
    (below.choose neg cost).castOutput
      (fun r => by
        by_cases h : r.1.g r.2 < 0
        · simp only [decide_eq_true h,ite_true]
          apply congrArg vectorWord
          funext i
          exact (if_pos h).symm
        · simp only [decide_eq_false h,Bool.false_eq_true,ite_false]
          apply congrArg vectorWord
          funext i
          exact (if_neg h).symm)
  (WordQuery.const axisWord [true]).append norm

private def boxTest : WordQuery GuideProbe.word (fun a =>
    ((List.finRange a.G.m).find? fun e => decide (a.g e < 0) || decide (1 < a.g e)).elim [false]
      (fun e => true :: vectorWord (boxNormal ⟨a,e⟩))) :=
  let raw := WordQuery.id GuideProbe.word
  let m := raw.left.edgeTicks (G := GuideProbe.G)
  (m.pair raw).firstOr (dataWord := GuideProbe.word) (p := fun a e => decide (a.g e < 0) || decide (1 < a.g e))
    (v := fun a e => true :: vectorWord (boxNormal ⟨a,e⟩)) outside boxRow (WordQuery.const GuideProbe.word [false])

def boxTestMachine : Machine := boxTest.machine

theorem box_test_runs (a : GuideProbe) :
    (boxTestMachine.runs a.word [false] ∧ a.inBox) ∨
    ∃ d : Guide a.G, boxTestMachine.runs a.word (true :: vectorWord d) ∧
      ∀ y : Point a.G, (∀ e,y e ∈ Set.Icc (0:ℝ) 1) → a.G.dot d y < a.G.dot d (realPoint a.g) := by
  have hr := boxTest.runs a
  rcases h : (List.finRange a.G.m).find? (fun e => decide (a.g e < 0) || decide (1 < a.g e)) with _ | e
  · rw [h] at hr
    refine Or.inl ⟨hr,fun e => ?_⟩
    have hh := List.find?_eq_none.mp h e (List.mem_finRange e)
    have hLo : ¬ a.g e < 0 := by intro hl; simp [hl] at hh
    have hHi : ¬ 1 < a.g e := by intro hh'; simp [hh'] at hh
    have h1 : (0 : ℝ) ≤ realPoint a.g e := by
      change (0 : ℝ) ≤ (a.g e : ℝ)
      exact_mod_cast (le_of_not_gt hLo)
    have h2 : realPoint a.g e ≤ (1 : ℝ) := by
      change (a.g e : ℝ) ≤ (1 : ℝ)
      exact_mod_cast (le_of_not_gt hHi)
    exact ⟨h1,h2⟩
  · rw [h] at hr
    refine Or.inr ⟨boxNormal ⟨a,e⟩,hr,fun y hy => ?_⟩
    have hPred := List.find?_some h
    by_cases h0 : a.g e < 0
    · have hq : realPoint a.g e < 0 := by change (a.g e : ℝ) < 0; exact_mod_cast h0
      change a.G.dot (boxNormal ⟨a,e⟩) y < a.G.dot (boxNormal ⟨a,e⟩) (realPoint a.g)
      rw [show boxNormal ⟨a,e⟩ = (fun i => -a.G.unitMask {e} i) from funext (fun i => if_pos h0)]
      simp only [dot_neg,unit_single_eq]
      linarith only [hq,(hy e).1]
    · have h1 : 1 < a.g e := by simpa [h0] using hPred
      have hq : 1 < realPoint a.g e := by change (1 : ℝ) < (a.g e : ℝ); exact_mod_cast h1
      change a.G.dot (boxNormal ⟨a,e⟩) y < a.G.dot (boxNormal ⟨a,e⟩) (realPoint a.g)
      rw [show boxNormal ⟨a,e⟩ = a.G.unitMask {e} from funext (fun i => if_neg h0)]
      simp only [unit_single_eq]
      exact (hy e).2.trans_lt hq

end WeightedECSS.Rounding
