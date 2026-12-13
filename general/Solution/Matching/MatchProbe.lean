module

public import Solution.Matching.MatchAdder
public import Solution.Matching.MirrorFeasibility
import Mathlib.Tactic

/-! Compare a proposed coordinate increase to the exact available room. -/

public section
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

structure MatchSlot where
  G : Graph
  x : Guide G
  p : Guide G
  e : E G

@[expose] def MatchSlot.word (a : MatchSlot) : Word :=
  frameFields [graphWord a.G,vectorWord a.x,vectorWord a.p,List.replicate a.e.val true] []

def MatchSlot.field (i : ℕ) (hi : i < 4) :
    WordQuery MatchSlot.word (fun a => ([graphWord a.G,vectorWord a.x,vectorWord a.p,List.replicate a.e.val true] : List Word)[i]'(by
      simpa only [List.length_cons,List.length_nil] using hi)) where
  machine := Machine.frameField i
  runs a := Machine.runs_frameField [graphWord a.G,vectorWord a.x,vectorWord a.p,List.replicate a.e.val true] [] i _

def MatchSlot.graph : WordQuery MatchSlot.word (fun a => graphWord a.G) := field 0 (by decide)
def MatchSlot.cap : WordQuery MatchSlot.word (fun a => vectorWord a.x) := field 1 (by decide)
def MatchSlot.point : WordQuery MatchSlot.word (fun a => vectorWord a.p) := field 2 (by decide)
def MatchSlot.index : WordQuery MatchSlot.word (fun a => List.replicate a.e.val true) := field 3 (by decide)

structure MatchProbe where
  a : MatchSlot
  t : ℚ
  hn : 0 < a.G.n
  hEnds : ∀ e, (a.G.ends e).1 ≠ (a.G.ends e).2
  hCapped : a.G.matchCapped a.x a.p

private def probeWord (b : MatchProbe) : Word := frameWord (ratWord b.t) b.a.word

private theorem matching_probe_iff (b : MatchProbe) :
    (¬ b.t < 0 ∧
      (b.a.x b.a.e < b.a.p b.a.e+b.t ∨ ¬b.a.G.matchingPoint (realPoint (b.a.G.matchAdd b.a.p b.a.e b.t)))) ↔
      b.a.G.matchLimit b.a.x b.a.p b.a.e < b.t := by
  let a := b.a
  have hc : (∀ e, a.G.matchAdd a.p a.e b.t e ≤ a.x e) ↔ a.p a.e+b.t ≤ a.x a.e := by
    constructor
    · intro h
      simpa only [Graph.matchAdd,ite_true] using h a.e
    · intro h e
      by_cases he : e = a.e
      · simpa only [he,Graph.matchAdd,ite_true] using h
      · simpa only [Graph.matchAdd,he,ite_false,add_zero] using b.hCapped.2 e
  have h0 := a.G.matchLimit_nonneg b.hCapped a.e
  by_cases ht : 0 ≤ b.t
  · have hh := a.G.matchLimit_iff b.hCapped a.e ht
    change (a.G.matchingPoint (realPoint (a.G.matchAdd a.p a.e b.t)) ∧ _) ↔ _ at hh
    rw [hc] at hh
    have hx := not_congr hh
    calc
      _ ↔ ¬ (a.G.matchingPoint (realPoint (a.G.matchAdd a.p a.e b.t)) ∧
          a.p a.e+b.t ≤ a.x a.e) := by
        rw [not_and_or,not_le]
        simp only [a,not_lt.mpr ht,true_and,not_false_eq_true]
        exact or_comm
      _ ↔ _ := hx.trans not_le
  · have hf : ¬ a.G.matchLimit a.x a.p a.e < b.t := fun h => ht (h0.trans h.le)
    exact ⟨fun h => False.elim (h.1 (lt_of_not_ge ht)),fun h => (hf h).elim⟩

set_option maxHeartbeats 650000 in
private def probeQuery : WordQuery probeWord (fun b => [decide (b.a.G.matchLimit b.a.x b.a.p b.a.e < b.t)]) :=
  let raw := WordQuery.id probeWord
  let G := raw.right.pipe (MatchSlot.graph.reindex MatchProbe.a)
  let x := raw.right.pipe (MatchSlot.cap.reindex MatchProbe.a)
  let p := raw.right.pipe (MatchSlot.point.reindex MatchProbe.a)
  let index := raw.right.pipe (MatchSlot.index.reindex MatchProbe.a)
  let ax := index.ratAt x
  let ap := index.ratAt p
  let above := ax.lessRat (ap.addRat raw.left)
  let args : WordQuery probeWord (fun b => MatchAddInput.word ⟨b.a.G,b.a.p,b.a.e,b.t⟩) :=
    G.pair (index.pair (raw.left.pair p))
  let shifted := args.mapOutput Machine.matchAdd fun b => Machine.runs_matchAdd ⟨b.a.G,b.a.p,b.a.e,b.t⟩
  let feasible : WordQuery probeWord (fun b => [decide (b.a.G.matchingPoint (realPoint (b.a.G.matchAdd b.a.p b.a.e b.t)))]) :=
    (G.pair shifted).mapOutput Machine.matchesGuide fun b =>
      Machine.runs_matchesGuide b.a.G (b.a.G.matchAdd b.a.p b.a.e b.t) b.hn b.hEnds
  let test := (raw.left.lessRat (WordQuery.const probeWord (ratWord 0))).notBit.andBit (above.orBit feasible.notBit)
  test.castOutput fun b => by
    simp only [List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    exact matching_probe_iff b

def Machine.matchProbe : Machine := probeQuery.machine

theorem Machine.runs_matchProbe (b : MatchProbe) :
    Machine.matchProbe.runs (frameWord (ratWord b.t) b.a.word) [decide (b.a.G.matchLimit b.a.x b.a.p b.a.e < b.t)] :=
  probeQuery.runs b

end WeightedECSS
