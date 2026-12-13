module

public import Solution.Frontier.StopStates
public import Solution.Graph.ClusterEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.CountedWords
import Solution.Machines.GraphPrefix
import Solution.Machines.GuidePrefix
import Solution.Machines.UnaryArithmetic
import Solution.Machines.TrimSuffix
import Solution.Machines.UnaryLookups
import Solution.Graph.QueryOperations
import Solution.Terminal.Records
import Mathlib.Tactic

/-! Parse the frontier request and read its fixed-width stored states. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

structure FrontierInput extends StopData where
  g : Guide G
  hN : 0 < G.n
  hD : ∀ e, 0 ≤ d e
  normal : G.normal
  boxed : G.boxed (realPoint g)
  stateIndex : G.stateIndex d (realPoint g) C X
  stateTable : G.stateTable d (realPoint g) C table

namespace FrontierInput

variable (a : FrontierInput)

@[reducible, expose] def stateList : Word := listWord a.G.stateWord a.table

@[reducible, expose] def trailing : Word := setWord a.C ++ (setWord a.X ++ a.stateList)

@[reducible, expose] def word : Word := graphWord a.G ++ (guideWord a.d ++ (guideWord a.g ++ a.trailing))

@[reducible, expose] def parsed : Word := frameWord (graphWord a.G) (frameWord (vectorWord a.d)
  (frameWord (vectorWord a.g) (frameWord (setWord a.C) (frameWord (setWord a.X) a.stateList))))

private def separateGuide {T : Type} {input tail : T → Word} {n : T → ℕ} {g : (a : T) → Fin (n a) → ℚ}
    (width : WordQuery input (fun a => List.replicate (n a) true))
    (row : WordQuery input (fun a => vectorWord (g a) ++ tail a)) :
    WordQuery input (fun a => frameWord (vectorWord (g a)) (tail a)) := by
  let rest : WordQuery input tail := (width.pair row).mapOutput Machine.dropRatWords fun a => by
    have h := Machine.runs_dropRatWords (List.ofFn (g a)) (tail a) (n a)
      (by simp only [List.length_ofFn,Nat.le_refl])
    simpa only [List.drop_of_length_le (List.length_ofFn.le),List.flatMap_nil,List.nil_append,vectorWord] using h
  let head := (rest.pair row).mapOutput Machine.trimSuffix (fun a => Machine.runs_trimSuffix (tail a) (vectorWord (g a)) _ rfl)
  exact head.pair rest

def separateMask {T : Type} {input tail : T → Word} {n : T → ℕ} {S : (a : T) → Finset (Fin (n a))}
    (width : WordQuery input (fun a => List.replicate (n a) true))
    (row : WordQuery input (fun a => setWord (S a) ++ tail a)) :
    WordQuery input (fun a => frameWord (setWord (S a)) (tail a)) :=
  (width.pair row).mapOutput Machine.frameCountedPrefix fun a => by
    simpa only [setWord,List.length_ofFn] using Machine.runs_frameCountedPrefix (setWord (S a)) (tail a)

def parse : WordQuery word parsed :=
  let raw := WordQuery.id word
  let G : WordQuery word (fun a => graphWord a.G) :=
    raw.mapOutput Machine.graphPrefix fun a => Machine.runs_graphPrefix a.G _
  let M := G.edgeTicks (G := fun a : FrontierInput => a.G)
  let N := G.vertexTicks (G := fun a : FrontierInput => a.G)
  let d : WordQuery word (fun a => vectorWord a.d) := raw.mapOutput Machine.graphGuide fun a => by
    simpa only [FrontierInput.word,guideWord,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def] using
      Machine.runs_graphGuide a.G a.d (guideWord a.g ++ a.trailing)
  let suffix : WordQuery word (fun a => vectorWord a.g ++ a.trailing) := raw.mapOutput Machine.dropGraphGuide fun a => by
    simpa only [FrontierInput.word,guideWord,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def] using
      Machine.runs_dropGraphGuide a.G a.d (guideWord a.g ++ a.trailing)
  let g := separateGuide (g := FrontierInput.g) M suffix
  let c := separateMask (S := fun a : FrontierInput => a.C) N g.right
  let x := separateMask (S := fun a : FrontierInput => a.X) M c.right
  G.pair (d.pair (g.left.pair (c.left.pair x)))

@[reducible, expose] def rowWidth : ℕ := a.G.n + (a.G.m+a.G.m)

lemma stateLength (s : State a.G) : (a.G.stateWord s).length = a.rowWidth := by
  simp only [Graph.stateWord,List.length_append,setWord,List.length_ofFn,rowWidth]
  omega

private lemma flatStatesLength (l : List (State a.G)) : (l.flatMap a.G.stateWord).length = l.length * a.rowWidth := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.flatMap_cons,List.length_append,a.stateLength,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def stateTicks : WordQuery parsed (fun a => List.replicate a.table.length true) :=
  let raw := WordQuery.id parsed
  raw.right.right.right.right.right.mapOutput Machine.listCount fun a => by
    have h : a.table.length ≤ (a.table.flatMap a.G.stateWord).length := by
      rw [a.flatStatesLength]
      exact Nat.le_mul_of_pos_right _ (by have := a.hN; change 0 < a.G.n + (a.G.m + a.G.m); omega)
    exact Machine.runs_listCount a.table.length _ h

abbrev StateJob := (a : FrontierInput) × Fin a.table.length

@[reducible, expose] def stateJob (x : StateJob) : Word := frameWord (List.replicate x.2.val true) x.1.parsed

@[reducible, expose] def stateFrame (a : FrontierInput) (i : Fin a.table.length) : Word :=
  let s := a.table.get i
  frameWord (setWord s.cluster) (frameWord (setWord s.exits) (setWord s.bought))

def stateRow : WordQuery stateJob (fun x => x.1.stateFrame x.2) :=
  let raw := WordQuery.id stateJob
  let g := raw.right.left
  let n := g.vertexTicks (G := fun x => x.1.G)
  let m := g.edgeTicks (G := fun x => x.1.G)
  let row : WordQuery stateJob (fun x => List.replicate x.1.rowWidth true) :=
    (n.append (m.append m)).castOutput fun x => by
      simp only [List.replicate_append_replicate,rowWidth]
  let skipped := (raw.left.pair row).mapOutput Machine.repeatWord fun x =>
    Machine.runs_multiplyUnary x.2.val x.1.rowWidth
  let bits : WordQuery stateJob (fun x => x.1.table.flatMap x.1.G.stateWord) :=
    raw.right.right.right.right.right.right.mapOutput Machine.dropNatWord fun x =>
      Machine.runs_dropNatWord x.1.table.length (x.1.table.flatMap x.1.G.stateWord)
  let data : WordQuery stateJob (fun x => (x.1.table.drop x.2.val).flatMap x.1.G.stateWord) :=
    (skipped.pair bits).mapOutput Machine.dropCountedPrefix fun x => by
      have h := Machine.runs_dropCountedPrefix ((x.1.table.take x.2.val).flatMap x.1.G.stateWord)
        ((x.1.table.drop x.2.val).flatMap x.1.G.stateWord)
      rw [← List.flatMap_append,List.take_append_drop,x.1.flatStatesLength,List.length_take_of_le x.2.isLt.le] at h
      exact h
  let data' : WordQuery stateJob (fun x =>
      setWord (x.1.table.get x.2).cluster ++ (setWord (x.1.table.get x.2).exits ++
        (setWord (x.1.table.get x.2).bought ++ (x.1.table.drop (x.2.val+1)).flatMap x.1.G.stateWord))) :=
    data.castOutput fun x => by
      rw [List.drop_eq_getElem_cons x.2.isLt,List.flatMap_cons]
      simp only [Graph.stateWord,List.get_eq_getElem,List.append_assoc]
  let c := separateMask (S := fun x => (x.1.table.get x.2).cluster) n data'
  let X := separateMask (S := fun x => (x.1.table.get x.2).exits) m c.right
  let buy := separateMask (S := fun x => (x.1.table.get x.2).bought) m X.right
  c.left.pair (X.left.pair buy.left)

end FrontierInput
end WeightedECSS.Frontier
