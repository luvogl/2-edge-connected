module

public import Solution.Rounding.FixedCoordinates
public import Solution.Frontier.CutThreshold
public import Solution.Optimization.VectorArithmetic
import Solution.Graph.RepriceEncoding
import Solution.Graph.FreeEncoding
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.ComponentMasks
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Ordinary connectivity and fixed-coordinate detection use the same
cut-threshold routine with either guide capacities or incidence values. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Rounding
open Graph Frontier

structure CapacityInput where
  G : Graph
  g : Guide G
  nonneg : ∀ e,0 ≤ g e

@[expose] def CapacityInput.word (a : CapacityInput) : Word :=
  frameWord (graphWord a.G) (vectorWord a.g)

@[expose] def CapacityInput.check (a : CapacityInput) : Prop :=
  ∀ S,a.G.proper S → 2 ≤ a.G.mass (realPoint a.g) (a.G.cut univ S)

private def capacityRequest : WordQuery CapacityInput.word (fun a =>
    frameWord (graphWord (a.G.reprice a.g a.nonneg)) (ratWord 2)) :=
  ((WordQuery.id CapacityInput.word).mapOutput Machine.repriceGraph
    (fun a => Machine.runs_repriceGraph a.G a.g a.nonneg)).pair
    (WordQuery.const CapacityInput.word (ratWord 2))

def capacityCut : Machine := capacityRequest.machine.compose MachineCutThreshold

theorem capacity_cut_runs (a : CapacityInput) :
    (capacityCut.runs a.word [false] ∧ a.check) ∨
    ∃ S, a.G.proper S ∧ a.G.mass (realPoint a.g) (a.G.cut univ S) < 2 ∧
      capacityCut.runs a.word (true :: setWord S) := by
  let G' := a.G.reprice a.g a.nonneg
  have he (S : Shore a.G) : (G'.price (G'.cut univ S) : ℝ) = a.G.mass (realPoint a.g) (a.G.cut univ S) := by
    change ((∑ e ∈ a.G.cut univ S, a.g e : ℚ) : ℝ) = _
    exact Rat.cast_sum _ _
  rcases cut_threshold G' 2 with ⟨hr,hh⟩ | ⟨S,hS,hBad,hr⟩
  · exact Or.inl ⟨Machine.runs_compose _ _ _ _ _ (capacityRequest.runs a) hr,fun S hS => by
      rw [← he]
      exact_mod_cast hh S hS⟩
  · have hq : (G'.price (G'.cut univ S) : ℝ) < 2 := by exact_mod_cast hBad
    exact Or.inr ⟨S,hS,(he (show Shore a.G from S)) ▸ hq,Machine.runs_compose _ _ _ _ _ (capacityRequest.runs a) hr⟩

lemma guideWord_eq_vectorWord {G : Graph} (d : Guide G) : guideWord d = vectorWord d := by
  simp only [guideWord,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

structure FeasibleInput where
  G : Graph
  A : Edges G

@[expose] def FeasibleInput.word (a : FeasibleInput) : Word :=
  frameWord (graphWord a.G) (setWord a.A)

private def FeasibleInput.cap (a : FeasibleInput) : CapacityInput :=
  ⟨a.G,a.G.unitMask a.A,fun e => by unfold unitMask; split <;> norm_num⟩

private lemma unitMask_real (G : Graph) (A : Edges G) : realPoint (G.unitMask A) = G.incidence A := by
  funext e
  by_cases h : e ∈ A <;> simp [realPoint,unitMask,incidence,h]

private lemma FeasibleInput.iff_check (a : FeasibleInput) : a.cap.check ↔ a.G.feasible a.A := by
  have he (S : Shore a.G) : a.G.mass (realPoint (a.G.unitMask a.A)) (a.G.cut univ S) =
      ((a.G.cut a.A S).card : ℝ) := by
    rw [unitMask_real]
    have hSet : (a.G.cut univ S).filter (· ∈ a.A) = a.G.cut a.A S := by
      ext e
      simp only [a.G.mem_cut_iff,mem_filter,mem_univ,true_and]
      tauto
    unfold mass incidence
    rw [← sum_filter,hSet]
    simp
  constructor
  · intro h S hS
    have hh := h S hS
    change 2 ≤ a.G.mass (realPoint (a.G.unitMask a.A)) (a.G.cut univ S) at hh
    rw [he] at hh
    exact_mod_cast hh
  · intro h S hS
    change 2 ≤ a.G.mass (realPoint (a.G.unitMask a.A)) (a.G.cut univ S)
    have hh : (2 : ℝ) ≤ ((a.G.cut a.A S).card : ℝ) := by exact_mod_cast (h S hS)
    exact (he (show Shore a.G from S)).symm ▸ hh

def _root_.WeightedECSS.WordQuery.maskIndicator {A : Type} {input : A → Word} {n : A → ℕ}
    {S : (a : A) → Finset (Fin (n a))} (q : WordQuery input (fun a => setWord (S a))) :
    WordQuery input (fun a => vectorWord (fun i => if i ∈ S a then 1 else 0)) :=
  q.mapOutput (Machine.mapWord (fun b => if b then ratWord 1 else ratWord 0) []) fun a => by
    have h := Machine.runs_mapWord (fun b => if b then ratWord 1 else ratWord 0) [] (setWord (S a))
    have he (i : Fin (n a)) : (if i ∈ S a then ratWord 1 else ratWord 0) = ratWord (if i ∈ S a then 1 else 0) := by
      split <;> rfl
    simpa only [setWord,List.flatMap_def,List.map_ofFn,Function.comp_def,decide_eq_true_eq,List.append_nil,vectorWord,he] using h

private def feasibilityCapacity : WordQuery FeasibleInput.word (fun a => a.cap.word) :=
  let raw := WordQuery.id FeasibleInput.word
  raw.left.pair raw.right.maskIndicator

def feasibleQuery : WordQuery FeasibleInput.word (fun a => [decide (a.G.feasible a.A)]) := by
  refine ⟨feasibilityCapacity.machine.compose (capacityCut.compose Machine.firstBit.negateBit),fun a => ?_⟩
  rcases capacity_cut_runs a.cap with ⟨hr,hGood⟩ | ⟨S,hS,hBad,hr⟩
  · have hh := (a.iff_check.mp hGood)
    rw [decide_eq_true hh]
    exact Machine.runs_compose _ _ _ _ _ (feasibilityCapacity.runs a) (Machine.runs_compose _ _ _ _ _ hr
      (Machine.runs_negateBit _ (Machine.runs_firstBit false [])))
  · have hh : ¬ a.G.feasible a.A := fun h =>
        hBad.not_ge ((a.iff_check.mpr h) S hS)
    rw [decide_eq_false hh]
    exact Machine.runs_compose _ _ _ _ _ (feasibilityCapacity.runs a) (Machine.runs_compose _ _ _ _ _ hr
      (Machine.runs_negateBit _ (Machine.runs_firstBit true (setWord S))))

def freeMaskQuery : WordQuery graphWord (fun G => setWord G.free) :=
  ⟨Machine.graphFreeMask,fun G => by simpa using Machine.runs_graphFreeMask G []⟩

def freeFeasibleQuery : WordQuery graphWord (fun G => [decide (G.feasible G.free)]) :=
  ((WordQuery.id graphWord).pair freeMaskQuery).pipe (feasibleQuery.reindex (fun G => ⟨G,G.free⟩))

private abbrev Label := (G : Graph) × E G
private def labelWord (a : Label) : Word := frameWord (List.replicate a.2.val true) (graphWord a.1)

private def singletonQuery : WordQuery labelWord (fun a => setWord ({a.2} : Edges a.1)) :=
  let raw := WordQuery.id labelWord
  let m := raw.right.edgeTicks (G := fun a => a.1)
  (raw.left.pair (m.pair raw.right)).mapOutput Machine.singletonMask (fun a => Machine.runs_singletonMask a.2 (graphWord a.1))

private def isIndispensable : WordQuery labelWord (fun a => [decide (¬ a.1.feasible (univ.erase a.2))]) :=
  let raw := WordQuery.id labelWord
  let full := (raw.right.edgeTicks (G := fun a => a.1)).univMask
  let rest := (full.diffMask singletonQuery).castOutput
    (right := fun a : Label => setWord ((univ : Edges a.1).erase a.2)) (fun a => by rw [sdiff_singleton_eq_erase])
  let check := (raw.right.pair rest).pipe (feasibleQuery.reindex (fun a : Label => ⟨a.1,univ.erase a.2⟩))
  check.notBit.castOutput (fun a => by simp)

def fixedMaskQuery : WordQuery graphWord (fun G => setWord G.fixedEdges) :=
  let raw := WordQuery.id graphWord
  let m := raw.edgeTicks (G := id)
  let flags := (m.pair raw).indexed (dataWord := graphWord) (entry := fun G e => [decide (¬ G.feasible (univ.erase e))])
    isIndispensable
  let indispensable := flags.castOutput (right := fun G => setWord (univ.filter fun e => ¬ G.feasible (univ.erase e)))
    (fun G => by rw [flatten_ofFn_singleton]; simp only [setWord,mem_filter,mem_univ,true_and])
  (freeMaskQuery.unionMask indispensable).castOutput (fun _ => rfl)

end WeightedECSS.Rounding
