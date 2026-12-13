module

public import Solution.Exchanges.ScanEligibility
import Solution.Graph.Connectivity
import Solution.Graph.DegreeEncoding
import Solution.Graph.JoinEncoding
import Solution.Machines.GraphValues
import Solution.Machines.MaskOperations
import Solution.Machines.MaskTests
import Mathlib.Tactic

/-! Retain an eligible label exactly when its endpoints remain disconnected. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def scanJob (G : Graph) (D : Arcs G) (A : Edges G) (e : E G) : Word :=
  frameFields [List.replicate e.val true,graphWord G,G.arcsWord D,setWord A] []

structure ScanTick where
  G : Graph
  D : Arcs G
  A : Edges G
  e : E G
  S : Edges G

namespace ScanTick

@[expose] def word (a : ScanTick) : Word := frameWord (setWord a.S) (scanJob a.G a.D a.A a.e)

@[expose] def cheap (a : ScanTick) (h : ℚ) (j : ℕ) : Edges a.G :=
  a.G.proj (a.G.cheapArcs a.D (a.G.scanUpper h j a.e))

@[expose] def joined (a : ScanTick) (h : ℚ) (j : ℕ) : Prop :=
  a.G.joined (a.cheap h j ∪ a.S) (a.G.ends a.e).1 (a.G.ends a.e).2

@[expose] def outcome (a : ScanTick) (h : ℚ) (j : ℕ) : Edges a.G :=
  if a.e ∈ a.A ∧ ¬ a.joined h j then insert a.e a.S else a.S

private def fields (a : ScanTick) : List Word := [List.replicate a.e.val true,graphWord a.G,a.G.arcsWord a.D,setWord a.A]

private def field (i : ℕ) (hi : i < 4) :
    WordQuery word (fun a => a.fields[i]'(by simpa only [fields,List.length_cons,List.length_nil] using hi)) :=
  let raw := WordQuery.id word
  raw.right.mapOutput (Machine.frameField i) fun a => Machine.runs_frameField a.fields [] i _

private def index : WordQuery word (fun a => List.replicate a.e.val true) := field 0 (by decide)
private def graph : WordQuery word (fun a => graphWord a.G) := field 1 (by decide)
private def Dmask : WordQuery word (fun a => a.G.arcsWord a.D) := field 2 (by decide)
private def allowed : WordQuery word (fun a => setWord a.A) := field 3 (by decide)
private def selected : WordQuery word (fun a => setWord a.S) := (WordQuery.id word).left

private theorem upper_cast (a : ScanTick) (h : ℚ) (j : ℕ) :
    (((1+rationalStep h j)*a.G.c a.e : ℚ) : ℝ) = a.G.scanUpper h j a.e := by
  simp only [Rat.cast_mul,Rat.cast_add,Rat.cast_one,rationalStep_cast,Graph.scanUpper]

private def prefixMask (h : ℚ) (j : ℕ) : WordQuery word (fun a => setWord (a.cheap h j)) :=
  let prices : WordQuery word (fun a => (List.ofFn a.G.c).flatMap ratWord) :=
    graph.mapOutput Machine.graphPriceVector (fun a => by
      simpa only [List.append_nil,vectorWord] using Machine.runs_graphPriceVector a.G [])
  let c := index.ratAt prices
  let upper := (WordQuery.const word (ratWord (1+rationalStep h j))).mulRat c
  (graph.pair (upper.pair Dmask)).mapOutput Machine.cheapProjection fun a => by
    have hh := Machine.runs_cheapProjection a.G a.D ((1+rationalStep h j)*a.G.c a.e)
    rw [upper_cast a h j] at hh
    exact hh

private def connectivityMask (h : ℚ) (j : ℕ) : WordQuery word (fun a => setWord (a.cheap h j ∪ a.S)) :=
  ((prefixMask h j).pair selected).mapOutput (Machine.zipMasks Bool.or) fun a => by
    have hr := Machine.runs_zipMasks Bool.or (setWord (a.cheap h j)) (setWord a.S) (by simp [setWord])
    rw [zipMasks_setWord Bool.or (a.cheap h j) a.S (a.cheap h j ∪ a.S) (by simp [Bool.decide_or])] at hr
    exact hr

private def endpoints : WordQuery word (fun a => frameWord (List.replicate (a.G.ends a.e).1.val true)
    (List.replicate (a.G.ends a.e).2.val true)) :=
  (index.pair graph).mapOutput Machine.edgeEndpointsAt fun a => Machine.runs_edgeEndpointsAt a.G a.e

private def isJoined (h : ℚ) (j : ℕ) : WordQuery word (fun a => [decide (a.joined h j)]) :=
  (endpoints.left.pair (endpoints.right.pair (graph.pair (connectivityMask h j)))).mapOutput
    Machine.graphJoin fun a => by
      have hh := Machine.runs_graphJoin a.G (a.cheap h j ∪ a.S) (a.G.ends a.e).1 (a.G.ends a.e).2
      have he : decide ((a.G.ends a.e).2 ∈ a.G.component (a.cheap h j ∪ a.S) (a.G.ends a.e).1) =
          decide (a.joined h j) := decide_eq_decide.mpr (a.G.mem_component_iff _ _ _)
      rwa [he] at hh

private def insertLabel : WordQuery word (fun a => setWord (insert a.e a.S)) :=
  (index.pair selected).mapOutput Machine.insertMaskBit fun a => Machine.runs_insertMaskBit a.S a.e

private def query (h : ℚ) (j : ℕ) : WordQuery word (fun a => setWord (a.outcome h j)) :=
  let test := (index.maskBit allowed).andBit (isJoined h j).notBit
  (test.choose insertLabel selected).castOutput fun a => by
    by_cases hA : a.e ∈ a.A <;> by_cases hj : a.joined h j <;> simp [outcome,hA,hj]

end ScanTick

def Machine.scanTick (h : ℚ) (j : ℕ) : Machine := (ScanTick.query h j).machine

theorem Machine.runs_scanTick (a : ScanTick) (h : ℚ) (j : ℕ) :
    (Machine.scanTick h j).runs a.word (setWord (a.outcome h j)) :=
  (ScanTick.query h j).runs a

end WeightedECSS
