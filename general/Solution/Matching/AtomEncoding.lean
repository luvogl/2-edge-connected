module

public import Solution.Matching.VertexWalk
import all Solution.Matching.VertexWalk
import all Solution.Optimization.ExactLP.TerminalCover.ConePeeling
import all Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionSearch
import all Solution.Optimization.ExactLP.TerminalCover.MatchingOddCutSearch
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingRelabel
import all Solution.Optimization.ExactLP.WordEncoding
import Solution.Machines.QueryFields
import Solution.Machines.Composition
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Normalize a positive residual, walk its face, and encode the resulting matching. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS
open Finset

namespace WeightedECSS.ExactLP

private abbrev AtomSlot := (G : Instance) × Finset (Fin G.m)

private def atomSlotWord (a : AtomSlot) : Word :=
  matchingResidualInputWord a.1 (matchingResidualAtom a.2)

private def atomMaskQuery : WordQuery atomSlotWord (fun a => WeightedECSS.setWord a.2) :=
  let raw := WordQuery.id atomSlotWord
  let count := raw.left.mapOutput matchingGraphLinkCountMachine.toMachine (fun a =>
    matchingGraphLinkCountMachine.runs_toMachine (matching_graph_link_count_machine_computes a.1))
  let zero := (count.pair raw.right.right).mapOutput matchingDirectionZeroFlagsMachine.toMachine (fun a =>
    matchingDirectionZeroFlagsMachine.runs_toMachine
      (matching_direction_zero_flags_machine_computes a.1 (fun e => matchingResidualAtom a.2 (some e))))
  (zero.mapOutput (WeightedECSS.Machine.mapWord (fun b => [!b]) []) fun a =>
    WeightedECSS.Machine.runs_mapWord (fun b => [!b]) []
      (List.ofFn fun e : Fin a.1.m => decide (matchingResidualAtom a.2 (some e) = 0))).castOutput fun a => by
    simp only [List.append_nil,← List.map_eq_flatMap,List.map_ofFn,Function.comp_def,WeightedECSS.setWord]
    congr 1
    funext e
    by_cases he : e ∈ a.2 <;> simp [matchingResidualAtom,matchingResidual,matchingIncidence,he]

private abbrev PositiveResidual := (G : Instance) × {z : Option (Fin G.m) → ℚ // 0 < z none}

private def positiveWord (a : PositiveResidual) : Word := matchingResidualInputWord a.1 a.2.val

private def unitResidual {m : ℕ} (p : Option (Fin m) → ℚ) : Option (Fin m) → ℚ :=
  matchingResidual 1 (fun e => p (some e) / p none)

private def unitResidualQuery : WordQuery positiveWord
    (fun a => matchingResidualInputWord a.1 (unitResidual a.2.val)) :=
  let raw := WordQuery.id positiveWord
  let normalized := raw.mapOutput matchingResidualNormalizeMachine.toMachine fun a =>
    matchingResidualNormalizeMachine.runs_toMachine
      (matching_residual_normalize_machine_computes a.1 a.2.val a.2.property.ne')
  normalized.left.pair ((WordQuery.const positiveWord (ratWord 1)).pair normalized.right)

private def findAtomMask : WeightedECSS.Machine :=
  unitResidualQuery.machine.compose (faceWalk.compose atomMaskQuery.machine)

private theorem unit_residual_feasible {n m : ℕ} (ends : Fin m → Fin n × Fin n) (p : Option (Fin m) → ℚ)
    (hp : ScaledPerfectMatching ends p) (hMass : 0 < p none) :
    ScaledPerfectMatching ends (unitResidual p) := by
  have he : unitResidual p = (p none)⁻¹ • p := by
    funext i
    cases i
    · simp [unitResidual,matchingResidual,smul_eq_mul,hMass.ne']
    · simp [unitResidual,matchingResidual,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [he]
  refine ⟨fun r => ?_,fun v => ?_⟩
  · rw [map_smul,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hMass.le) (hp.nonneg r)
  · simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hp.degree v]

set_option maxHeartbeats 850000 in
private theorem runs_findAtomMask {n m : ℕ} (hn : 2 ≤ n) (hEven : Even n) (ends : Fin m → Fin n × Fin n)
    (hEnds : ∀ e, (ends e).1 ≠ (ends e).2)
    (p : Option (Fin m) → ℚ) (hp : ScaledPerfectMatching ends p) (hMass : 0 < p none) :
    let G := matchingCutInstance hn ends hEnds
    ∃ J : Finset (Fin m), LabelPerfectMatching ends J ∧
      matchingResidualAtom J ∈ coneTightSpace (matchingConeRows ends) p ∧
      findAtomMask.runs (matchingResidualInputWord G p) (WeightedECSS.setWord J) := by
  let G := matchingCutInstance hn ends hEnds
  obtain ⟨J,hJ,hTight,hRun⟩ := runs_faceWalk hn hEven ends hEnds (unitResidual p)
    (unit_residual_feasible ends p hp hMass) rfl
  have he : unitResidual p = (p none)⁻¹ • p := by
    funext i
    cases i
    · simp [unitResidual,matchingResidual,smul_eq_mul,hMass.ne']
    · simp [unitResidual,matchingResidual,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hFace : matchingResidualAtom J ∈ coneTightSpace (matchingConeRows ends) p :=
    (mem_cone_tight_space _ _ _).mpr fun r hr => (mem_cone_tight_space _ _ _).mp hTight r (by
      simp only [he,map_smul,hr,smul_zero])
  have hNorm := unitResidualQuery.runs ⟨G,⟨p,hMass⟩⟩
  have hOut := atomMaskQuery.runs ⟨G,J⟩
  exact ⟨J,hJ,hFace,WeightedECSS.Machine.runs_compose _ _ _ _ _ hNorm
    (WeightedECSS.Machine.runs_compose _ _ _ _ _ hRun hOut)⟩

end WeightedECSS.ExactLP
