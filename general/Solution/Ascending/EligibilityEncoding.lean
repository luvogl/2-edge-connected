module

public import Solution.Ascending.BandTables
import Solution.Ascending.GuideMasks
import Solution.Optimization.RationalQueries
import Solution.Machines.FlagCounts
import Solution.Machines.MaskRanks
import Solution.Machines.UnaryBounds
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Read child eligibility directly from the three cut and internal masses in its definition. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

namespace WordQuery

variable {T : Type} {input : T → Word} {n : T → ℕ} {S : (x : T) → Finset (Fin (n x))}

def maskCard (q : WordQuery input (fun x => setWord (S x))) : WordQuery input (fun x => natWord (S x).card) :=
  q.mapOutput Machine.countFlags fun x => by simpa only [setWord_countP] using Machine.runs_countFlags (setWord (S x))

def maskWidth (q : WordQuery input (fun x => setWord (S x))) : WordQuery input (fun x => List.replicate (n x) true) :=
  q.mapOutput Machine.wordLength fun x => by simpa only [setWord,List.length_ofFn] using Machine.runs_wordLength (setWord (S x))

def univMask (q : WordQuery input (fun x => List.replicate (n x) true)) : WordQuery input (fun x => setWord (univ : Finset (Fin (n x)))) :=
  q.castOutput fun x => by simp [setWord,List.ofFn_const]

def nextTicks {k : T → ℕ} (q : WordQuery input (fun x => List.replicate (k x) true)) :
    WordQuery input (fun x => List.replicate (k x+1) true) :=
  (q.append (WordQuery.const input [true])).castOutput fun x => by
    change List.replicate (k x) true ++ List.replicate 1 true = _
    rw [List.replicate_append_replicate]

variable {G : T → Graph} {g : (x : T) → Guide (G x)} {Eset : (x : T) → Edges (G x)}

def guideSum (q : WordQuery input (fun x => setWord (Eset x))) (guide : WordQuery input (fun x => guideWord (g x))) :
    WordQuery input (fun x => ratWord ((G x).cost (g x) (Eset x))) :=
  (q.pair guide).mapOutput Machine.maskedGuideSum (fun x => Machine.runs_maskedGuideSum (g x) (Eset x))

end WordQuery

private structure EligibilityData where
  G : Graph
  a : Climb G
  g : Guide G
  hg : a.x = realPoint g
  i : ℕ
  S : Shore G

private def EligibilityData.input (e : EligibilityData) : Word :=
  frameWord (graphWord e.G) (frameWord (guideWord e.g) (frameWord (setWord e.S)
    (frameWord (setWord (e.a.rest e.i)) (setWord (e.a.rest (e.i+1))))))

private def EligibilityData.halfSlack (e : EligibilityData) : ℚ :=
  if e.S = univ then 0 else e.G.cost e.g (e.G.cut univ e.S)/2-1

private theorem EligibilityData.cost_cast (e : EligibilityData) (A : Edges e.G) :
    (e.G.cost e.g A : ℝ) = e.G.mass e.a.x A := by
  simp [e.hg,Graph.cost,Graph.mass,realPoint,Rat.cast_sum]

private theorem EligibilityData.halfSlack_cast (e : EligibilityData) :
    (e.halfSlack : ℝ) = e.G.halfSlack e.a.x e.S := by
  by_cases h : e.S = univ
  · simp [halfSlack,Graph.halfSlack,h]
  · simp [halfSlack,Graph.halfSlack,h,e.cost_cast]

private def halfSlackQuery : WordQuery EligibilityData.input (fun e => ratWord e.halfSlack) :=
  let raw := WordQuery.id EligibilityData.input
  let graph := raw.left
  let guide := raw.right.left
  let shore := raw.right.right.left
  let allEdges := (graph.edgeTicks (G := EligibilityData.G)).univMask
  let cut := graph.cutMask (G := EligibilityData.G) allEdges shore
  let cost := cut.guideSum (G := EligibilityData.G) guide
  let rawSlack := (cost.mulRat (WordQuery.const EligibilityData.input (ratWord (1/2)))).subRat
    (WordQuery.const EligibilityData.input (ratWord 1))
  ((shore.equalMaskBit (graph.vertexTicks (G := EligibilityData.G)).univMask).choose
    (WordQuery.const EligibilityData.input (ratWord 0)) rawSlack).castOutput fun e => by
      by_cases h : e.S = univ <;> simp [h,EligibilityData.halfSlack,div_eq_mul_inv]

private def eligibleQuery : WordQuery EligibilityData.input (fun e => [decide (e.a.eligibleChild e.i e.S)]) :=
  let raw := WordQuery.id EligibilityData.input
  let graph := raw.left
  let guide := raw.right.left
  let shore := raw.right.right.left
  let pending := raw.right.right.right.left
  let next := raw.right.right.right.right
  let inside := (graph.internalMask (G := EligibilityData.G) pending shore).guideSum (G := EligibilityData.G) guide
  let cut := (graph.cutMask (G := EligibilityData.G) next shore).guideSum (G := EligibilityData.G) guide
  let low := ((WordQuery.const EligibilityData.input (ratWord rho)).lessRat halfSlackQuery).notBit
  let total := ((WordQuery.const EligibilityData.input (ratWord 2)).mulRat inside).addRat cut
  let fits := ((WordQuery.const EligibilityData.input (ratWord (1/20))).lessRat total).notBit
  (low.andBit fits).castOutput fun e => by
    simp only [← Bool.decide_and,← decide_not,not_lt,Climb.eligibleChild,Climb.insideMass]
    congr 1
    apply decide_eq_decide.mpr
    constructor
    · intro h
      constructor
      · rw [← e.halfSlack_cast]; exact_mod_cast h.1
      · simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,e.cost_cast] using
          (Rat.cast_le (K := ℝ)).mpr h.2
    · intro h
      constructor
      · rw [← e.halfSlack_cast] at h; exact_mod_cast h.1
      · apply (Rat.cast_le (K := ℝ)).mp
        simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,e.cost_cast] using h.2

def Machine.childEligible : Machine := eligibleQuery.machine

theorem Machine.runs_childEligible {G : Graph} (a : Climb G) (g : Guide G) (hg : a.x = realPoint g) (i : ℕ) (S : Shore G) :
    Machine.childEligible.runs (frameWord (graphWord G) (frameWord (guideWord g) (frameWord (setWord S)
      (frameWord (setWord (a.rest i)) (setWord (a.rest (i+1))))))) [decide (a.eligibleChild i S)] :=
  eligibleQuery.runs ⟨G,a,g,hg,i,S⟩

end WeightedECSS
