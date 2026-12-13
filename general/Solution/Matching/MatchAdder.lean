module

public import Solution.Matching.MatchRoom
public import Solution.Optimization.RationalQueries
public import Solution.Machines.FrameFields
import Solution.Machines.GraphRows
import Mathlib.Tactic

/-! Add a rational amount at one selected coordinate. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

structure MatchAddInput where
  G : Graph
  p : Guide G
  e : E G
  t : ℚ

@[expose] def MatchAddInput.word (a : MatchAddInput) : Word :=
  frameFields [graphWord a.G,List.replicate a.e.val true,ratWord a.t] (vectorWord a.p)

private abbrev AddSlot := (a : MatchAddInput) × E a.G

private def addSlotWord (a : AddSlot) : Word :=
  frameWord (List.replicate a.2.val true) a.1.word

private def addSlot : WordQuery addSlotWord (fun a => ratWord (a.1.G.matchAdd a.1.p a.1.e a.1.t a.2)) :=
  let raw := WordQuery.id addSlotWord
  let ctx := raw.right
  let p : WordQuery addSlotWord (fun a => (List.ofFn a.1.p).flatMap ratWord) :=
    ctx.mapOutput (Machine.dropFrameFields 3) fun a =>
      Machine.runs_dropFrameFields [graphWord a.1.G,List.replicate a.1.e.val true,ratWord a.1.t] (vectorWord a.1.p) 3 (by simp)
  let t : WordQuery addSlotWord (fun a => ratWord a.1.t) :=
    ctx.mapOutput (Machine.frameField 2) fun a =>
      Machine.runs_frameField [graphWord a.1.G,List.replicate a.1.e.val true,ratWord a.1.t] (vectorWord a.1.p) 2 (by simp)
  let target : WordQuery addSlotWord (fun a => List.replicate a.1.e.val true) :=
    ctx.mapOutput (Machine.frameField 1) fun a =>
      Machine.runs_frameField [graphWord a.1.G,List.replicate a.1.e.val true,ratWord a.1.t] (vectorWord a.1.p) 1 (by simp)
  let current := raw.left.ratAt p
  let test := raw.left.natValue.eqNat target.natValue
  (test.choose (current.addRat t) current).castOutput fun a => by
    classical
    by_cases h : a.2 = a.1.e <;> simp [Graph.matchAdd,h,Fin.val_inj]

private def addQuery : WordQuery MatchAddInput.word (fun a => vectorWord (a.G.matchAdd a.p a.e a.t)) :=
  let graph : WordQuery MatchAddInput.word (fun a => graphWord a.G) :=
    ⟨Machine.frameField 0,fun a => Machine.runs_frameField
      [graphWord a.G,List.replicate a.e.val true,ratWord a.t] (vectorWord a.p) 0 (by simp)⟩
  let n : WordQuery MatchAddInput.word (fun a => List.replicate a.G.m true) :=
    graph.mapOutput Machine.edgeCount fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.G []
  ((n.pair (WordQuery.id MatchAddInput.word)).indexed (dataWord := MatchAddInput.word)
    (entry := fun a k => ratWord (a.G.matchAdd a.p a.e a.t k)) addSlot).castOutput fun a => by
      simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

def Machine.matchAdd : Machine := addQuery.machine

theorem Machine.runs_matchAdd (a : MatchAddInput) :
    Machine.matchAdd.runs a.word (vectorWord (a.G.matchAdd a.p a.e a.t)) := addQuery.runs a

end WeightedECSS
