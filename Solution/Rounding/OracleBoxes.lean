module

public import Solution.Rounding.OracleInput
import Solution.Graph.FreeEncoding
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.IndexedChoice
import Solution.Machines.IndexedQueries
import Solution.Machines.RationalComparison
import Solution.Machines.UnaryLookups

/-! Find a violated box row before running the cut checks. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.OracleInput

@[expose] def boxes (a : OracleInput) : Prop := ∀ e ∈ a.G.links, 0 ≤ a.guide e ∧ a.guide e ≤ 1

@[expose] def boxContext (a : OracleInput) : Word := frameWord (setWord a.G.free) (guideWord a.guide)

def boxContextQuery : WordQuery word boxContext :=
  let free : WordQuery word (fun a => setWord a.G.free) :=
    ⟨Machine.graphFreeMask,fun a => Machine.runs_graphFreeMask a.G _⟩
  free.pair guideVector

abbrev EdgeRequest := (a : OracleInput) × E a.G

@[expose] def boxAtInput (x : EdgeRequest) : Word := frameWord (List.replicate x.2.val true) (boxContext x.1)

def guideAt : WordQuery boxAtInput (fun x => ratWord (x.1.guide x.2)) :=
  let fields := WordQuery.id boxAtInput
  (fields.left.pair fields.right.right).mapOutput Machine.ratWordAt fun x => by
    have h := Machine.runs_ratWordAt (List.ofFn x.1.guide) [] x.2.val (by simp)
    simpa only [List.append_nil,List.getElem_ofFn,Fin.eta,guideWord,List.flatMap_def,List.map_ofFn,Function.comp_def] using h

def belowZero : WordQuery boxAtInput (fun x => [decide (x.1.guide x.2 < 0)]) :=
  (guideAt.append (WordQuery.const _ (ratWord 0))).mapOutput Machine.lessRat (fun x => Machine.runs_lessRat (x.1.guide x.2) 0)

def aboveOne : WordQuery boxAtInput (fun x => [decide (1 < x.1.guide x.2)]) :=
  ((WordQuery.const _ (ratWord 1)).append guideAt).mapOutput Machine.lessRat (fun x => Machine.runs_lessRat 1 (x.1.guide x.2))

private def badBox (a : OracleInput) (e : E a.G) : Bool :=
  decide (e ∈ a.G.links ∧ (a.guide e < 0 ∨ 1 < a.guide e))

private def badBoxQuery : WordQuery boxAtInput (fun x => [x.1.badBox x.2]) :=
  let fields := WordQuery.id boxAtInput
  let inFree := WordQuery.maskBit (A := EdgeRequest) (n := fun x => x.1.G.m) (i := Sigma.snd)
    (mask := fun x => x.1.G.free) fields.left fields.right.left
  (inFree.notBit.andBit (belowZero.orBit aboveOne)).castOutput fun x => by
    apply congrArg (fun z : Bool => [z])
    apply Bool.eq_iff_iff.mpr
    simp only [badBox,Graph.links,mem_sdiff,mem_univ,true_and,Bool.and_eq_true,not_decide_eq_true,Bool.or_eq_true,decide_eq_true_eq]

private def badBoxReply (a : OracleInput) (e : E a.G) : a.G.Reply :=
  if a.guide e < 0 then .base (.lower e) else .base (.upper e)

private def badBoxRecord : WordQuery boxAtInput (fun x => true :: (x.1.badBoxReply x.2).word x.1.G) :=
  let fields := WordQuery.id boxAtInput
  let tag := belowZero.choose (WordQuery.const _ (true :: natWord 1)) (WordQuery.const _ (true :: natWord 2))
  (tag.append fields.left.natValue).castOutput fun x => by
    by_cases hn : x.1.guide x.2 < 0 <;> simp [badBoxReply,hn,Graph.Reply.word]

private lemma badBoxReply_correct (a : OracleInput) (K : ℚ) (e : E a.G) (hBad : a.badBox e = true) :
    (a.badBoxReply e).correct a.G K (realPoint a.guide) a.budget := by
  have h := of_decide_eq_true hBad
  by_cases hn : a.guide e < 0
  · simp only [badBoxReply,hn,ite_true,Graph.Reply.correct,Graph.rowOK]
    refine ⟨h.1,?_⟩
    have hs : (realPoint a.guide e : ℝ) < 0 := by
      change (a.guide e : ℝ) < 0
      exact_mod_cast hn
    simpa [Graph.rowHolds,Graph.rhs,Graph.coeff,h.1,ite_mul] using hs
  · simp only [badBoxReply,hn,ite_false,Graph.Reply.correct,Graph.rowOK]
    refine ⟨h.1,?_⟩
    have hs : (1:ℝ) < realPoint a.guide e := by
      change (1:ℝ) < (a.guide e : ℝ)
      exact_mod_cast (h.2.resolve_left hn)
    simpa [Graph.rowHolds,Graph.rhs,Graph.coeff,h.1,ite_mul,not_le,neg_lt_neg_iff] using hs

noncomputable def boxSearch : Machine :=
  let input := edgeSize.pair boxContextQuery
  let found := Machine.indexedExists badBoxQuery.machine
  input.machine.compose (found.chooseQuery (Machine.indexedFirst badBoxQuery.machine badBoxRecord.machine)
    (Machine.constantWord [false]))

theorem runs_boxSearch (a : OracleInput) (K : ℚ) :
    (a.boxes ∧ boxSearch.runs a.word [false]) ∨
    ∃ reply : a.G.Reply, reply.correct a.G K (realPoint a.guide) a.budget ∧
      boxSearch.runs a.word (true :: reply.word a.G) := by
  let w := frameWord (List.replicate a.G.m true) a.boxContext
  have hStart := (edgeSize.pair boxContextQuery).runs a
  have hFound := Machine.runs_indexedExists badBoxQuery.machine a.G.m a.boxContext
    (fun e => e ∈ a.G.links ∧ (a.guide e < 0 ∨ 1 < a.guide e)) (fun e => badBoxQuery.runs ⟨a,e⟩)
  cases hs : (List.finRange a.G.m).find? a.badBox with
  | none =>
    have hn := List.find?_eq_none.mp hs
    have hNo : ¬ (∃ e, e ∈ a.G.links ∧ (a.guide e < 0 ∨ 1 < a.guide e)) := by
      rintro ⟨e,he,h⟩
      exact hn e (List.mem_finRange _) (decide_eq_true ⟨he,h⟩)
    have hBoxes : a.boxes := by
      intro e he
      exact ⟨le_of_not_gt (fun h => hNo ⟨e,he,Or.inl h⟩),le_of_not_gt (fun h => hNo ⟨e,he,Or.inr h⟩)⟩
    refine Or.inl ⟨hBoxes,Machine.runs_compose _ _ _ _ _ hStart ?_⟩
    exact Machine.runs_chooseQuery _ _ _ hFound (fun h => (hNo (of_decide_eq_true h)).elim)
      (fun _ => Machine.runs_constantWord w _)
  | some e =>
    have he := List.find?_some hs
    have hYes : ∃ e, e ∈ a.G.links ∧ (a.guide e < 0 ∨ 1 < a.guide e) := ⟨e,of_decide_eq_true he⟩
    have hFirst := Machine.runs_indexedFirst badBoxQuery.machine badBoxRecord.machine a.G.m a.boxContext a.badBox
      (fun e => true :: (a.badBoxReply e).word a.G) e (fun e => badBoxQuery.runs ⟨a,e⟩)
      (fun e _ => badBoxRecord.runs ⟨a,e⟩) hs
    refine Or.inr ⟨a.badBoxReply e,a.badBoxReply_correct K e he,Machine.runs_compose _ _ _ _ _ hStart ?_⟩
    exact Machine.runs_chooseQuery _ _ _ hFound (fun _ => hFirst) (fun h => (of_decide_eq_false h hYes).elim)

end BoundedWeights.OracleInput
