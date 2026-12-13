module

public import Solution.Frontier.PairMinimum
import Solution.Frontier.PartitionCuts
import Solution.Graph.QueryOperations
import Solution.Machines.BitFolds
import Solution.Machines.Conditional
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.SelectionQueries
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Scan rooted pair minima for a cut below a rational threshold. Only
one endpoint needs to vary because the cut can be complemented. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

private structure ThresholdData where
  G : Graph
  bound : ℚ

private def ThresholdData.word (a : ThresholdData) : Word := frameWord (graphWord a.G) (ratWord a.bound)
private abbrev Target := (a : ThresholdData) × V a.G
private def targetWord (a : Target) : Word := frameWord (List.replicate a.2.val true) a.1.word

private def usable (a : Target) : Prop := 0 < a.2.val

private def targetRoot (a : Target) : V a.1.G := ⟨0,Nat.zero_lt_of_lt a.2.isLt⟩

private theorem targetMinimum (a : Target) (h : usable a) : ∃ S : Shore a.1.G,
    targetRoot a ∈ S ∧ a.2 ∉ S ∧
    MachinePairMinimum.runs (frameWord (graphWord a.1.G) (frameWord (natWord 0) (natWord a.2.val)))
      (frameWord (ratWord (a.1.G.price (a.1.G.cut univ S))) (setWord S)) ∧
      ∀ R : Shore a.1.G, targetRoot a ∈ R → a.2 ∉ R →
        a.1.G.price (a.1.G.cut univ S) ≤ a.1.G.price (a.1.G.cut univ R) := by
  have hn := a.2.isLt
  have hp : 0 < a.2.val := h
  exact pair_minimum a.1.G (by omega) (targetRoot a) a.2 (fun he => hp.ne' (congrArg (fun v : V a.1.G => v.val) he).symm)

private def selectedShore (a : Target) : Shore a.1.G := if h : usable a then (targetMinimum a h).choose else ∅

private def usableQuery : WordQuery targetWord (fun a => [decide (usable a)]) :=
  let raw := WordQuery.id targetWord
  ((WordQuery.const targetWord (natWord 0)).compareNat raw.left.natValue).castOutput fun _ => by
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private def targetRequest : WordQuery targetWord (fun a =>
    frameWord (graphWord a.1.G) (frameWord (natWord 0) (natWord a.2.val))) :=
  let raw := WordQuery.id targetWord
  raw.right.left.pair ((WordQuery.const targetWord (natWord 0)).pair raw.left.natValue)

private def MinimumPacket (a : Target) : Word :=
  frameWord a.1.word (frameWord (ratWord (a.1.G.price (a.1.G.cut univ (selectedShore a)))) (setWord (selectedShore a)))

private def IsBelow (a : Target) : Prop := usable a ∧ a.1.G.price (a.1.G.cut univ (selectedShore a)) < a.1.bound

private def compareMinimum : WordQuery MinimumPacket
    (fun a => [decide (a.1.G.price (a.1.G.cut univ (selectedShore a)) < a.1.bound)]) :=
  let raw := WordQuery.id MinimumPacket
  raw.right.left.lessRat raw.left.right

private def keyedMinimum : Machine :=
  (WordQuery.id targetWord).right.machine.pairOutput (targetRequest.machine.compose MachinePairMinimum)

private lemma keyed_minimum_runs (a : Target) (h : usable a) : keyedMinimum.runs (targetWord a) (MinimumPacket a) := by
  have he := (targetMinimum a h).choose_spec.2.2.1
  have hS : selectedShore a = (targetMinimum a h).choose := by rw [selectedShore,dite_eq_left h]
  unfold MinimumPacket
  rw [hS]
  exact Machine.runs_pairOutput _ _ _ _ _ ((WordQuery.id targetWord).right.runs a)
    (Machine.runs_compose _ _ _ _ _ (targetRequest.runs a) he)

private def testBelow : WordQuery targetWord (fun a => [decide (IsBelow a)]) :=
  ⟨usableQuery.machine.chooseQuery (keyedMinimum.compose compareMinimum.machine) (Machine.constantWord [false]),fun a => by
    have hb := usableQuery.runs a
    apply Machine.runs_chooseQuery _ _ _ hb
    · intro h
      have hp := of_decide_eq_true h
      have he := Machine.runs_compose _ _ _ _ _ (keyed_minimum_runs a hp) (compareMinimum.runs a)
      simpa only [IsBelow,hp,true_and] using he
    · intro h
      have hp := of_decide_eq_false h
      simpa only [IsBelow,hp,false_and,decide_false] using Machine.runs_constantWord (targetWord a) [false]⟩

private def readShore : WordQuery targetWord (fun a => if usable a then true :: setWord (selectedShore a) else [false]) :=
  let raw := WordQuery.id MinimumPacket
  let emit := (WordQuery.const MinimumPacket [true]).append raw.right.right
  ⟨usableQuery.machine.chooseQuery (keyedMinimum.compose emit.machine) (Machine.constantWord [false]),fun a => by
    have hb := usableQuery.runs a
    apply Machine.runs_chooseQuery _ _ _ hb
    · intro h
      have hp := of_decide_eq_true h
      rw [ite_eq_left hp]
      exact Machine.runs_compose _ _ _ _ _ (keyed_minimum_runs a hp) (emit.runs a)
    · intro h
      rw [ite_eq_right (of_decide_eq_false h)]
      exact Machine.runs_constantWord _ _⟩

private def belowCutQuery : WordQuery ThresholdData.word (fun a =>
    ((List.finRange a.G.n).find? fun j => decide (IsBelow ⟨a,j⟩)).elim [false]
      (fun j => if usable ⟨a,j⟩ then true :: setWord (selectedShore ⟨a,j⟩) else [false])) :=
  let raw := WordQuery.id ThresholdData.word
  let args := (raw.left.vertexTicks (G := ThresholdData.G)).pair raw
  args.firstOr (p := fun a j => decide (IsBelow ⟨a,j⟩))
    (v := fun a j => if usable ⟨a,j⟩ then true :: setWord (selectedShore ⟨a,j⟩) else [false])
    testBelow readShore (WordQuery.const ThresholdData.word [false])

def MachineCutThreshold : Machine := belowCutQuery.machine

theorem cut_threshold (G : Graph) (bound : ℚ) :
    (MachineCutThreshold.runs (frameWord (graphWord G) (ratWord bound)) [false] ∧
      ∀ S, G.proper S → bound ≤ G.price (G.cut univ S)) ∨
    ∃ S, G.proper S ∧ G.price (G.cut univ S) < bound ∧
      MachineCutThreshold.runs (frameWord (graphWord G) (ratWord bound)) (true :: setWord S) := by
  let a : ThresholdData := ⟨G,bound⟩
  have hRun := belowCutQuery.runs a
  rcases h : (List.finRange a.G.n).find? (fun v => decide (IsBelow ⟨a,v⟩)) with _ | v
  · rw [h] at hRun
    refine Or.inl ⟨hRun,fun S hS => ?_⟩
    have hC : (univ \ S).Nonempty := by
      by_contra hn
      exact hS.2 (eq_univ_of_forall (fun v => by
        by_contra hV
        exact hn ⟨v,mem_sdiff.mpr ⟨mem_univ _,hV⟩⟩))
    have hAt (U : Shore G) (u : V G) (hu : 0 < u.val) (hr : targetRoot ⟨a,u⟩ ∈ U) (huU : u ∉ U) :
        bound ≤ G.price (G.cut univ U) := by
      have hu' : usable ⟨a,u⟩ := hu
      have hi := List.find?_eq_none.mp h u (List.mem_finRange u)
      have hn : bound ≤ G.price (G.cut univ (selectedShore ⟨a,u⟩)) := by
        apply le_of_not_gt
        intro hLess
        exact hi (decide_eq_true ⟨hu',hLess⟩)
      have hm := (targetMinimum ⟨a,u⟩ hu').choose_spec.2.2.2 U hr huU
      have he : selectedShore ⟨a,u⟩ = (targetMinimum ⟨a,u⟩ hu').choose := by
        rw [selectedShore,dite_eq_left hu']
      exact hn.trans (he.symm ▸ hm)
    have hn : 0 < G.n := by obtain ⟨u,_⟩ := hS.1; exact Nat.zero_lt_of_lt u.isLt
    let r : V G := ⟨0,hn⟩
    by_cases hr : r ∈ S
    · obtain ⟨u,hu⟩ := hC
      have hut := (mem_sdiff.mp hu).2
      have hv : 0 < u.val := by
        by_contra! hV
        exact hut ((Fin.ext (by change u.val = 0; omega) : u = r).symm ▸ hr)
      exact hAt S u hv hr hut
    · obtain ⟨u,hu⟩ := hS.1
      have hv : 0 < u.val := by
        by_contra! hV
        exact hr ((Fin.ext (by change u.val = 0; omega) : u = r) ▸ hu)
      have hB := hAt (univ \ S) u hv (mem_sdiff.mpr ⟨mem_univ _,hr⟩) (fun h => (mem_sdiff.mp h).2 hu)
      rwa [cut_complement] at hB
  · have hs : IsBelow ⟨a,v⟩ := of_decide_eq_true (List.find?_some (p := fun v => decide (IsBelow ⟨a,v⟩)) h)
    have hP := (targetMinimum ⟨a,v⟩ hs.1).choose_spec
    have hEq : selectedShore ⟨a,v⟩ = (targetMinimum ⟨a,v⟩ hs.1).choose := dite_eq_left hs.1
    rw [h,Option.elim_some,ite_eq_left hs.1] at hRun
    exact Or.inr ⟨selectedShore ⟨a,v⟩,⟨⟨_,hEq.symm ▸ hP.1⟩,fun e => hP.2.1 ((hEq.symm.trans e).symm ▸ mem_univ v)⟩,
      hs.2,hRun⟩

end WeightedECSS.Frontier
