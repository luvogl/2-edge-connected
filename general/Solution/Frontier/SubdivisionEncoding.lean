module

public import Solution.Frontier.LiftedCutStructure
public import Solution.Graph.RepriceEncoding
import Solution.Ascending.EligibilityEncoding
import Solution.Graph.QueryOperations
import Solution.Machines.CountedWords
import Solution.Machines.GraphHeader
import Solution.Machines.MaskRanks
import all Solution.Machines.MaskRanks
import Solution.Machines.SelectionQueries
import Solution.Machines.WordTransforms
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Serialize the graph used to detect deficient cuts. A row for each
physical slot and each second-half slot keeps the label indices explicit. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

structure SubdivisionInput where
  G : Graph
  J : Edges G
  g : Guide G
  nonneg : ∀ e, 0 ≤ g e

namespace SubdivisionInput

variable (a : SubdivisionInput)

@[reducible, expose] def word : Word :=
  frameWord (graphWord a.G) (frameWord (setWord a.J) (vectorWord a.g))

@[expose] def guide : Guide (subdivided a.G a.J) := fun i =>
  let t := a.G.bidirectedArc i
  if t.1 ∈ a.J ∨ t.2 = false then a.g t.1 else 0

@[reducible, expose] def graph : Graph where
  n := a.G.n + a.J.card
  m := a.G.m + a.G.m
  ends := subdividedEnds a.G a.J ∘ a.G.bidirectedArc
  c := a.guide
  nonneg := fun i => by
    change 0 ≤ (if (a.G.bidirectedArc i).1 ∈ a.J ∨ (a.G.bidirectedArc i).2 = false then a.g (a.G.bidirectedArc i).1 else 0)
    split <;> first | exact a.nonneg _ | exact le_rfl

lemma real_guide : realPoint a.guide = subdividedPoint a.G a.J (realPoint a.g) := by
  funext i
  let t := a.G.bidirectedArc i
  change ((if t.1 ∈ a.J ∨ t.2 = false then a.g t.1 else 0 : ℚ) : ℝ) =
    (if t.1 ∈ a.J ∨ t.2 = false then (a.g t.1 : ℝ) else 0)
  split <;> simp only [Rat.cast_zero]

private abbrev Job := (a : SubdivisionInput) × E a.G

@[reducible] private def input (r : Job) : Word :=
  frameWord (List.replicate r.2.val true) r.1.word

private def row (b : Bool) (x : Job) : Word :=
  let v := subdividedEnds x.1.G x.1.J (x.2,b)
  natWord v.1.val ++ natWord v.2.val ++ ratWord (if x.2 ∈ x.1.J ∨ b = false then x.1.g x.2 else 0)

private def rankPrefix (x : Job) : ℕ := ((setWord x.1.J).take x.2.val).countP id

private def middleTicks : WordQuery input (fun x => List.replicate (x.1.G.n + rankPrefix x) true) :=
  let raw := WordQuery.id input
  let pieces := (raw.left.pair raw.right.right.left).mapOutput Machine.takeCountedPrefix fun x => by
    have h := Machine.runs_takeCountedPrefix ((setWord x.1.J).take x.2.val) ((setWord x.1.J).drop x.2.val)
    rwa [List.take_append_drop,List.length_take_of_le (by simpa only [setWord,List.length_ofFn] using x.2.isLt.le)] at h
  let count := (pieces.mapOutput Machine.unaryMaskCount (fun x => Machine.runs_unaryMaskCount _)).mapOutput
    Machine.takeUnaryPrefix (fun x => by simpa only [List.append_nil,rankPrefix] using Machine.runs_takeUnaryPrefix (rankPrefix x) [])
  ((raw.right.left.vertexTicks (G := fun x => x.1.G)).append count).castOutput
    (fun x => List.replicate_append_replicate)

private lemma middle_value (x : Job) (h : x.2 ∈ x.1.J) :
    (middleVertex x.1.G x.1.J x.2 h).val = x.1.G.n + rankPrefix x := by
  unfold middleVertex rankPrefix
  rw [Fin.val_natAdd,Finset.orderIsoOfFin_symm_apply,sorted_idx_prefix x.1.J x.2 h]

structure MiddleRequest where
  a : SubdivisionInput
  edge : E a.G
  active : edge ∈ a.J

@[reducible, expose] def MiddleRequest.word (x : MiddleRequest) : Word :=
  frameWord (List.replicate x.edge.val true) x.a.word

def middleIndex : WordQuery MiddleRequest.word
    (fun x => List.replicate (middleVertex x.a.G x.a.J x.edge x.active).val true) :=
  (middleTicks.reindex (fun x : MiddleRequest => ⟨x.a,x.edge⟩)).castOutput fun x => by
    rw [middle_value ⟨x.a,x.edge⟩ x.active]
    rfl

private lemma off_ends (a : SubdivisionInput) (e : E a.G) (he : e ∉ a.J) (b : Bool) :
    subdividedEnds a.G a.J (e,b) =
      (originalVertex a.G a.J (a.G.ends e).1,originalVertex a.G a.J (if b then (a.G.ends e).1 else (a.G.ends e).2)) := by
  cases hEnds : a.G.ends e with
  | mk v w =>
    have h : a.G.ends (e,b).1 = (v,w) := hEnds
    cases b <;> simp only [subdividedEnds,h,dite_eq_right he,Bool.false_eq_true,ite_false,ite_true]

private def readRow (b : Bool) : WordQuery input (row b) :=
  let raw := WordQuery.id input
  let endpoints := raw.left.endTicks (G := fun x => x.1.G) (e := fun x => x.2) raw.right.left
  let s := endpoints.left.natValue
  let t := endpoints.right.natValue
  let mid := middleTicks.natValue
  let g := raw.left.ratAt (n := fun x => x.1.G.m) (i := fun x => x.2) (values := fun x => x.1.g) raw.right.right.right
  let installed := raw.left.maskBit (mask := fun x => x.1.J) (i := fun x => x.2) raw.right.right.left
  match b with
  | false => (s.append ((installed.choose mid t).append g)).castOutput fun x => by
    unfold row
    by_cases h : x.2 ∈ x.1.J
    · simp [h,subdividedEnds_left x.2 h,middle_value x h,originalVertex,List.append_assoc]
    · simp [h,off_ends x.1 x.2 h,originalVertex,List.append_assoc]
  | true => (installed.choose (mid.append (t.append g)) (s.append (s.append (WordQuery.const input (ratWord 0))))).castOutput fun x => by
    unfold row
    by_cases h : x.2 ∈ x.1.J
    · simp [h,subdividedEnds_right x.2 h,middle_value x h,originalVertex,List.append_assoc]
    · simp [h,off_ends x.1 x.2 h,originalVertex,List.append_assoc]

def encode : WordQuery word (fun a => graphWord a.graph) :=
  let raw := WordQuery.id word
  let m := raw.left.edgeTicks (G := SubdivisionInput.G)
  let n := raw.left.vertexTicks (G := SubdivisionInput.G)
  let jobs := m.pair raw
  let left := jobs.indexed (dataWord := word) (entry := fun a e => row false ⟨a,e⟩) (readRow false)
  let right := jobs.indexed (dataWord := word) (entry := fun a e => row true ⟨a,e⟩) (readRow true)
  let size := (n.append (raw.right.left.maskTicks (S := SubdivisionInput.J))).append (WordQuery.const word [false])
  let count := ((m.append m).castOutput (right := fun a => List.replicate (a.G.m+a.G.m) true)
    (fun _ => List.replicate_append_replicate)).natValue
  (size.append (count.append (left.append right))).castOutput fun a => by
    rw [graphWord]
    simp only [List.append_assoc, List.replicate_append_replicate]
    have hRows : (fun i : E a.graph => natWord (a.graph.ends i).1.val ++ (natWord (a.graph.ends i).2.val ++ ratWord (a.graph.c i))) =
        (fun e : Arc a.G => row e.2 ⟨a,e.1⟩) ∘ a.G.bidirectedArc := by
      funext i
      unfold row
      simp only [List.append_assoc]
      rfl
    rw [hRows,a.G.ofFn_bidirectedArc,List.flatten_append]

end SubdivisionInput
end WeightedECSS.Frontier
