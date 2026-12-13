module

public import Solution.Rounding.CutNormals
public import Solution.Rounding.CapacityQueries
import Solution.Graph.QueryOperations
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.MaskSlices
import Solution.Machines.ComponentMasks
import Solution.Machines.Composition
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Drop the auxiliary coordinates and install forced graph labels
before calling the guide oracle. Expand its normal back to the search
dimension by filling the omitted coordinates with zero. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Rounding
open Graph

structure ProjectionRequest where
  G : Graph
  c : Fin (Dimension G) → ℚ

namespace ProjectionRequest

@[expose] def word (a : ProjectionRequest) : Word :=
  frameWord (graphWord a.G) (frameWord (setWord a.G.fixedEdges) (vectorWord a.c))

@[expose] def projected (a : ProjectionRequest) : Word :=
  frameWord (graphWord a.G) (frameWord (setWord a.G.fixedEdges) (vectorWord (project a.G a.c)))

private abbrev Axis := (a : ProjectionRequest) × E a.G
private def axisWord (r : Axis) : Word := frameWord (List.replicate r.2.val true) r.1.word

private def projectedCoordinate : WordQuery axisWord (fun a => ratWord (project a.1.G a.1.c a.2)) :=
  let raw := WordQuery.id axisWord
  let fixed := raw.left.maskBit (mask := fun a => a.1.G.fixedEdges) raw.right.right.left
  let coord := raw.left.ratAt (i := fun r => Fin.castAdd 2 r.2) (values := fun a : Axis => a.1.c)
    raw.right.right.right
  (fixed.choose (WordQuery.const axisWord (ratWord 1)) coord).castOutput
    (fun a => by by_cases h : a.2 ∈ a.1.G.fixedEdges <;> simp [h,project])

def vector : WordQuery word (fun a => vectorWord (project a.G a.c)) :=
  let raw := WordQuery.id word
  let m := raw.left.edgeTicks (G := fun a => a.G)
  ((m.pair raw).indexed (dataWord := word) (entry := fun a e => ratWord (project a.G a.c e)) projectedCoordinate).castOutput
    (fun _ => by simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def])

def toProjected : WordQuery word projected :=
  let raw := WordQuery.id word
  raw.left.pair (raw.right.left.pair vector)

end ProjectionRequest

section Normals
variable {A : Type} {word : A → Word} {G : A → Graph} {d : (a : A) → Guide (G a)}

def liftNormalQuery
    (m : WordQuery word (fun a => List.replicate (G a).m true))
    (fixed : WordQuery word (fun a => setWord (G a).fixedEdges))
    (v : WordQuery word (fun a => vectorWord (d a))) :
    WordQuery word (fun a => vectorWord (liftNormal (G a) (d a))) :=
  let allowed := m.univMask.diffMask fixed
  let zeros := WordQuery.const word (ratWord 0 ++ ratWord 0)
  ((WordQuery.maskRatVector m allowed v).append zeros).castOutput fun a => by
    unfold vectorWord
    rw [ofFn_addCases]
    simp only [List.flatMap_append,liftNormal,Fin.addCases_left,Fin.addCases_right,mem_sdiff,mem_univ,true_and]
    congr 1
    · congr 1
      apply congrArg List.ofFn
      funext i
      by_cases h : i ∈ (G a).fixedEdges <;> simp [h]

def negVectorQuery {n : A → ℕ} {a : (x : A) → Fin (n x) → ℚ}
    (m : WordQuery word (fun x => List.replicate (n x) true))
    (v : WordQuery word (fun x => vectorWord (a x))) :
    WordQuery word (fun x => vectorWord (fun i => -a x i)) :=
  let indexed (r : (x : A) × Fin (n x)) : Word := frameWord (List.replicate r.2.val true) (vectorWord (a r.1))
  let raw := WordQuery.id indexed
  let value := raw.left.ratAt (i := fun r => r.2) (values := fun r => a r.1) raw.right
  let negative := (WordQuery.const indexed (ratWord 0)).subRat value
  ((m.pair v).indexed (dataWord := fun x => vectorWord (a x)) (entry := fun x i => ratWord (-a x i))
    (negative.castOutput (fun x => by rw [zero_sub]))).castOutput
      (fun _ => by simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def])

end Normals
end WeightedECSS.Rounding
