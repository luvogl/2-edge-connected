module

public import Solution.Assembly.ExitVertices
import Solution.Machines.MaskSlices
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Determinism
import Solution.Machines.Conditional
import Solution.Machines.Composition
import Solution.Ascending.EligibilityEncoding
import Mathlib.Tactic

/-! Compile the state cut test from the encoded candidate mask. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly.StateCheck
open Graph Frontier

variable (x : StateCheck)

private abbrev EdgeJob := (x : StateCheck) × E x.a.G

@[reducible] private def edgeJob (r : EdgeJob) : Word :=
  frameWord (List.replicate r.2.val true) r.1.input

private def row (e : E x.augmented) : Word :=
  natWord (x.augmented.ends e).1.val ++ natWord (x.augmented.ends e).2.val ++ ratWord (x.augmented.c e)

private def physicalRow : WordQuery edgeJob (fun r => r.1.row r.2.castSucc) :=
  let raw := WordQuery.id edgeJob
  let e := raw.left.endTicks (G := fun r : EdgeJob => r.1.a.G) (e := fun r => r.2) raw.right.left.left
  let h := raw.left.maskBit (mask := fun r : EdgeJob => r.1.H) (i := fun r => r.2) raw.right.right
  let price := h.choose (WordQuery.const edgeJob (ratWord 1)) (WordQuery.const edgeJob (ratWord 0))
  (e.left.natValue.append (e.right.natValue.append price)).castOutput fun r => by
    simp only [row,augmented,Fin.lastCases_castSucc,decide_eq_true_eq,List.append_assoc]
    split <;> rfl

private def virtualRow : WordQuery input (fun x => x.row (Fin.last x.a.G.m)) :=
  (virtualEndsQuery.left.natValue.append (virtualEndsQuery.right.natValue.append
    (WordQuery.const input (ratWord 1)))).castOutput fun x => by
      simp only [row,augmented,Fin.lastCases_last,List.append_assoc]

def augmentedQuery : WordQuery input (fun x => graphWord x.augmented) :=
  let raw := WordQuery.id input
  let n := raw.left.left.vertexTicks (G := fun x : StateCheck => x.a.G)
  let m := raw.left.left.edgeTicks (G := fun x : StateCheck => x.a.G)
  let rows := (m.pair raw).indexed (dataWord := input) (entry := fun x e => x.row e.castSucc) physicalRow
  (n.append ((WordQuery.const input [false]).append
    (m.nextTicks.natValue.append (rows.append virtualRow)))).castOutput fun x => by
      unfold graphWord
      change List.replicate x.a.G.n true ++ _ = List.replicate x.a.G.n true ++ [false] ++
        natWord (x.a.G.m+1) ++ (List.ofFn x.row).flatten
      rw [ofFn_lastCases]
      simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]

private def cutRequest : WordQuery input (fun x =>
    frameWord (graphWord x.augmented) (frameWord (setWord x.a.C) (ratWord 2))) :=
  augmentedQuery.pair ((WordQuery.id input).left.right.right.right.left.pair (WordQuery.const input (ratWord 2)))

private def internalTest : WordQuery input (fun x => [decide (x.H ⊆ x.a.G.internal univ x.a.C)]) :=
  let raw := WordQuery.id input
  let G := raw.left.left
  let m := G.edgeTicks (G := fun x : StateCheck => x.a.G)
  let full := m.univMask
  let C := raw.left.right.right.right.left
  raw.right.subsetBit (G.internalMask full C)

def stateTest : WordQuery input (fun x => [decide x.good]) := by
  let pass := cutRequest.machine.compose (MachineRestrictedCut.compose Machine.firstBit)
  let query := internalTest.machine.andQuery pass.negateBit
  refine ⟨query,fun x => ?_⟩
  rcases restricted_cut_threshold x.augmented x.a.C 2 with ⟨hRun,hOk⟩ | ⟨S,hS,hN,hBad,hRun⟩
  · have hb := Machine.runs_compose _ _ _ _ _ (cutRequest.runs x)
      (Machine.runs_compose _ _ _ _ _ hRun (Machine.runs_firstBit false []))
    have hPass := Machine.runs_negateBit _ hb
    have h := Machine.runs_andQuery _ _ (internalTest.runs x) hPass
    have he : x.good ↔ x.H ⊆ x.a.G.internal univ x.a.C :=
      x.purchase_iff.trans ⟨And.left,fun hh => ⟨hh,hOk⟩⟩
    have heq : decide (x.H ⊆ x.a.G.internal univ x.a.C) = decide x.good := decide_eq_decide.mpr he.symm
    simpa only [Bool.not_false,Bool.and_true,heq] using h
  · have hb := Machine.runs_compose _ _ _ _ _ (cutRequest.runs x)
      (Machine.runs_compose _ _ _ _ _ hRun (Machine.runs_firstBit true (setWord S)))
    have hPass := Machine.runs_negateBit _ hb
    have h := Machine.runs_andQuery _ _ (internalTest.runs x) hPass
    have he : ¬ x.good := fun hh => hBad.not_ge ((x.purchase_iff.mp hh).2 S hS hN)
    simpa only [Bool.not_true,Bool.and_false,decide_eq_false he] using h

end WeightedECSS.Assembly.StateCheck
