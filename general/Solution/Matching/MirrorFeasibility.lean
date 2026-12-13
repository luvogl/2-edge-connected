module

public import Solution.Matching.MirrorGraphEncoding
public import Solution.Matching.GuideDegree
import Solution.Machines.Composition
import Solution.Machines.GraphHeader
import Solution.Optimization.ExactLPBridge
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualFeasibility
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.TerminalCover.MatchingRelabel
import all Solution.Optimization.ExactLP.TerminalCover.PerfectMatching
import all Solution.Optimization.ExactLP.WordEncoding
import Mathlib.Tactic

/-! Decide the ordinary matching rows by testing the mirrored perfect matching. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def indexedMirrorPoint (G : Graph) (p : Guide G) : Fin (G.m+G.m+G.n) → ℚ :=
  Fin.append (Fin.append p p) (G.matchDegreeRoom p)

theorem indexedMirrorPoint_cast (G : Graph) (p : Guide G) (e : Fin (G.m+G.m+G.n)) :
    (indexedMirrorPoint G p e : ℝ) = mirrorWeight G (realPoint p) ((mirrorLabelIndex G).symm e) := by
  refine Fin.addCases ?_ ?_ e
  · intro j
    rw [mirrorLabelIndex_castAdd,indexedMirrorPoint,Fin.append_left]
    refine Fin.addCases ?_ ?_ j
    · intro k
      simp only [Fin.append_left,Graph.bidirectedArc_castAdd,mirrorWeight,realPoint]
    · intro k
      simp only [Fin.append_right,Graph.bidirectedArc_natAdd,mirrorWeight,realPoint]
  · intro v
    rw [mirrorLabelIndex_natAdd,indexedMirrorPoint,Fin.append_right]
    simp only [mirrorWeight,mirrorSlack,Graph.matchDegreeRoom,Rat.cast_sub,Rat.cast_one,Graph.matchMass_cast]

@[expose] def mirroredResidual (G : Graph) (p : Guide G) : Option (Fin (G.m+G.m+G.n)) → ℚ :=
  fun i => i.elim 1 (indexedMirrorPoint G p)

private theorem indexed_mirror_cut (G : Graph) (U : Finset (Fin (G.n+G.n))) :
    ExactLP.matchingCut (indexedMirrorEnds G) U =
      (mirrorCut G (U.map (mirrorVertexIndex G).symm.toEmbedding)).map (mirrorLabelIndex G).toEmbedding := by
  have h := ExactLP.matching_cut_on_fin (mirrorEnds G) (mirrorVertexIndex G) (mirrorLabelIndex G) U
  change ExactLP.matchingCut (indexedMirrorEnds G) U = _ at h
  rw [h]
  congr 1
  ext e
  unfold ExactLP.matchingCut mirrorCut
  rw [mem_filter,mem_filter]
  simp only [mem_univ,true_and,ExactLP.separatesEndpoints]
  tauto

private theorem indexed_mirror_cut_cast (G : Graph) (p : Guide G) (U : Finset (Fin (G.n+G.n))) :
    ((∑ e ∈ ExactLP.matchingCut (indexedMirrorEnds G) U, mirroredResidual G p (some e) : ℚ) : ℝ) =
      ∑ e ∈ mirrorCut G (U.map (mirrorVertexIndex G).symm.toEmbedding), mirrorWeight G (realPoint p) e := by
  rw [Rat.cast_sum,indexed_mirror_cut,sum_map]
  apply sum_congr rfl
  intro e _
  change (indexedMirrorPoint G p ((mirrorLabelIndex G) e) : ℝ) = _
  rw [indexedMirrorPoint_cast,Equiv.symm_apply_apply]

private theorem mirror_degree_eq (G : Graph) (p : Guide G) (v : Fin (G.n+G.n)) :
    ∑ e ∈ ExactLP.matchingCut (indexedMirrorEnds G) {v}, mirroredResidual G p (some e) = mirroredResidual G p none := by
  have h := indexed_mirror_cut_cast G p {v}
  rw [map_singleton] at h
  rw [mirrorDegree] at h
  change (∑ e ∈ ExactLP.matchingCut (indexedMirrorEnds G) {v}, mirroredResidual G p (some e)) = (1:ℚ)
  exact_mod_cast h

private theorem mirror_feasible_iff (G : Graph) (p : Guide G) (hn : ∀ e, (G.ends e).1 ≠ (G.ends e).2) :
    ExactLP.ScaledPerfectMatching (indexedMirrorEnds G) (mirroredResidual G p) ↔ G.matchingPoint (realPoint p) := by
  rw [ExactLP.scaled_perfect_matching_iff_constraints]
  constructor
  · intro h
    have hNonneg (e : MirrorLabel G) : 0 ≤ mirrorWeight G (realPoint p) e := by
      have hh := (Rat.cast_nonneg (K := ℝ)).mpr (h.1.2 (mirrorLabelIndex G e))
      change 0 ≤ (indexedMirrorPoint G p (mirrorLabelIndex G e) : ℝ) at hh
      rwa [indexedMirrorPoint_cast,Equiv.symm_apply_apply] at hh
    have hp : ∀ e, 0 ≤ realPoint p e := fun e => hNonneg (.inl (e,false))
    refine ⟨hp,fun v => sub_nonneg.mp (hNonneg (.inr v)),?_⟩
    apply (mirrorOdd_iff G (realPoint p) hp hn).mpr
    intro U hU
    let V := U.map (mirrorVertexIndex G).toEmbedding
    have hV : Odd V.card := by simpa only [V,card_map] using hU
    have hh := (Rat.cast_le (K := ℝ)).mpr (h.2.2 V hV)
    rw [indexed_mirror_cut_cast] at hh
    have he : V.map (mirrorVertexIndex G).symm.toEmbedding = U := by
      ext v
      simp [V,Finset.mem_map_equiv]
    rw [he] at hh
    simpa only [mirroredResidual,Option.elim_none,Rat.cast_one] using hh
  · intro h
    refine ⟨⟨by norm_num [mirroredResidual],fun e => ?_⟩,mirror_degree_eq G p,?_⟩
    · apply (Rat.cast_nonneg (K := ℝ)).mp
      change (0 : ℝ) ≤ (indexedMirrorPoint G p e : ℝ)
      rw [indexedMirrorPoint_cast]
      cases (mirrorLabelIndex G).symm e with
      | inl a => exact h.1 a.1
      | inr v => exact sub_nonneg.mpr (h.2.1 v)
    · intro U hU
      change (1:ℚ) ≤ _
      rw [← Rat.cast_le (K := ℝ),Rat.cast_one,indexed_mirror_cut_cast]
      exact (mirrorOdd_iff G (realPoint p) h.1 hn).mp h.2.2 (U.map (mirrorVertexIndex G).symm.toEmbedding)
        (by simpa only [card_map] using hU)

private abbrev MirrorInput := (G : Graph) × Guide G

private def mirrorPointWord (a : MirrorInput) : Word := frameWord (graphWord a.1) (vectorWord a.2)

private abbrev SlackSlot := (a : MirrorInput) × V a.1

private def slackSlotWord (a : SlackSlot) : Word := frameWord (List.replicate a.2.val true) (mirrorPointWord a.1)

private def slackSlot : WordQuery slackSlotWord (fun a => ratWord (a.1.1.matchDegreeRoom a.1.2 a.2)) :=
  let raw := WordQuery.id slackSlotWord
  let value : WordQuery slackSlotWord (fun a => ratWord (a.1.1.matchMass a.1.2 (a.1.1.cut univ {a.2}))) :=
    raw.mapOutput Machine.guideDegree fun a => Machine.runs_guideDegree a.1.1 a.1.2 a.2
  (WordQuery.const slackSlotWord (ratWord 1)).subRat value

private def mirrorValues : WordQuery mirrorPointWord (fun a => vectorWord (indexedMirrorPoint a.1 a.2)) :=
  let raw := WordQuery.id mirrorPointWord
  let n : WordQuery mirrorPointWord (fun a => List.replicate a.1.n true) :=
    raw.left.mapOutput Machine.takeUnaryPrefix fun a => by
      simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix a.1.n _
  let internals := raw.right.append raw.right
  let slack := (n.pair raw).indexed (dataWord := mirrorPointWord)
    (entry := fun a v => ratWord (a.1.matchDegreeRoom a.2 v)) slackSlot
  (internals.append slack).castOutput fun a => by
    simp only [vectorWord,indexedMirrorPoint,List.ofFn_fin_append,List.flatMap_def,List.map_append,List.flatten_append,List.map_ofFn,Function.comp_def]

@[expose] def mirroredPointPacket (G : Graph) (p : Guide G) : Word :=
  frameWord (mirrorGraphWord G) (frameWord (ratWord 1) (vectorWord (indexedMirrorPoint G p)))

def Machine.mirrorPoint : Machine :=
  let raw := WordQuery.id mirrorPointWord
  let graph := raw.left.mapOutput Machine.mirrorGraph (fun a => Machine.runs_mirrorGraph a.1)
  (graph.pair ((WordQuery.const mirrorPointWord (ratWord 1)).pair mirrorValues)).machine

theorem Machine.runs_mirrorPoint (G : Graph) (p : Guide G) :
    Machine.mirrorPoint.runs (frameWord (graphWord G) (vectorWord p)) (mirroredPointPacket G p) := by
  let raw := WordQuery.id mirrorPointWord
  let graph := raw.left.mapOutput Machine.mirrorGraph (fun a => Machine.runs_mirrorGraph a.1)
  exact (graph.pair ((WordQuery.const mirrorPointWord (ratWord 1)).pair mirrorValues)).runs ⟨G,p⟩

private def matchingTest : Machine := ExactLP.matchingResidualFeasibilityMachine.toMachine

def Machine.matchesGuide : Machine := Machine.mirrorPoint.compose matchingTest

theorem Machine.runs_matchesGuide (G : Graph) (p : Guide G) (hn : 0 < G.n) (hEnds : ∀ e, (G.ends e).1 ≠ (G.ends e).2) :
    Machine.matchesGuide.runs (frameWord (graphWord G) (vectorWord p)) [decide (G.matchingPoint (realPoint p))] := by
  have hn' : 2 ≤ G.n+G.n := by omega
  have hEven : Even (G.n+G.n) := ⟨G.n,rfl⟩
  have h := ExactLP.matchingResidualFeasibilityMachine.runs_toMachine
    (ExactLP.matching_residual_feasibility_machine_computes hn' hEven (indexedMirrorEnds G) (indexedMirrorEnds_ne G hEnds)
      (mirroredResidual G p) (mirror_degree_eq G p))
  change matchingTest.runs (ExactLP.matchingResidualInputWord (mirrorInstance G hn hEnds) (mirroredResidual G p))
    [decide (ExactLP.ScaledPerfectMatching (indexedMirrorEnds G) (mirroredResidual G p))] at h
  have hIn : ExactLP.matchingResidualInputWord (mirrorInstance G hn hEnds) (mirroredResidual G p) = mirroredPointPacket G p := by
    have hRat : ExactLP.ratWord = ratWord := funext ExactLP.ratWord_eq
    simp only [ExactLP.matchingResidualInputWord,ExactLP.pointWord,mirroredPointPacket,hRat,
      ← mirrorGraphWord_eq G hn hEnds,mirroredResidual,Option.elim_none,Option.elim_some,vectorWord]
    rfl
  have hOut : decide (ExactLP.ScaledPerfectMatching (indexedMirrorEnds G) (mirroredResidual G p)) =
      decide (G.matchingPoint (realPoint p)) := decide_eq_decide.mpr (mirror_feasible_iff G p hEnds)
  rw [hIn,hOut] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_mirrorPoint G p) h

end WeightedECSS
