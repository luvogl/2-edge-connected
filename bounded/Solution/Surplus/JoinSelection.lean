module

public import Solution.Surplus.JoinBudgetMachine
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.IndexedChoice
import Solution.Machines.MaskOperations
import Solution.Machines.NaturalQueries
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms

/-! Find the minimum feasible integral budget, then prune dispensable edges. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

structure JoinSelection where
  graph : JoinGraph
  terminals : Shore graph.G
  cost : E graph.G → ℕ
  prices : ∀ e, graph.G.c e = cost e
  positive : ∀ e, 0 < cost e
  bounded : ∀ e, cost e ≤ joinCap graph.G.m

namespace JoinSelection

abbrev G (a : JoinSelection) := a.graph.G

@[expose] def word (a : JoinSelection) : Word := frameWord a.graph.word (setWord a.terminals)

abbrev budget (a : JoinSelection) (b : ℕ) (A : Edges a.G) : JoinBudget :=
  ⟨a.graph,A,a.terminals,a.cost,a.prices,a.positive,a.bounded,b⟩

private def width : WordQuery word (fun a => List.replicate a.G.m true) :=
  (WordQuery.id word).left.pipe (JoinGraph.edgeWidth.reindex JoinSelection.graph)

private def budgetWidth : WordQuery word (fun a => List.replicate (joinCap a.G.m+1) true) :=
  let m := width.unaryAdd (n := fun _ => 1) (WordQuery.const word [true])
  let s := m.mapOutput (Machine.unaryLengthAffine 4 0) fun a => by
    simpa only [joinScale,List.length_replicate,Nat.add_zero,Nat.mul_comm] using
      Machine.runs_unaryLengthAffine 4 0 (List.replicate (a.G.m+1) true)
  let cap := (s.pair m).mapOutput Machine.repeatWord fun a => Machine.runs_multiplyUnary (joinScale a.G.m) (a.G.m+1)
  cap.unaryAdd (n := fun _ => 1) (WordQuery.const word [true])

private def allEdges : WordQuery word (fun a => setWord (univ : Edges a.G)) :=
  width.castOutput (fun a => by simp only [setWord,mem_univ,decide_true,List.ofFn_const])

private abbrev Trial := (a : JoinSelection) × Fin (joinCap a.G.m+1)

private def trialWord (t : Trial) : Word := frameWord (List.replicate t.2.val true) t.1.word

private def thresholdQuery : WordQuery trialWord (fun t => ratWord ((t.1.budget t.2.val univ).threshold)) :=
  let f := WordQuery.id trialWord
  f.left.natValue.ratNaturals.addRat (WordQuery.const trialWord (ratWord (1/2)))

private def trialBudget : WordQuery trialWord (fun t => (t.1.budget t.2.val univ).word) :=
  let f := WordQuery.id trialWord
  let mask := f.right.pipe (allEdges.reindex Sigma.fst)
  f.right.left.pair (mask.pair (f.right.right.pair thresholdQuery))

private def trialTest : Machine := trialBudget.machine.compose JoinBudget.solve

private def firstBudget : Machine :=
  ((budgetWidth.pair (WordQuery.id word)).machine).compose (Machine.indexedFirst trialTest thresholdQuery.machine)

private lemma runs_firstBudget (a : JoinSelection) (heven : Even a.terminals.card)
    (W : Edges a.G) (hW : a.G.minJoin univ a.terminals a.cost W) (hb : a.G.joinWeight a.cost W ≤ joinCap a.G.m) :
    firstBudget.runs a.word (ratWord (a.budget (a.G.joinWeight a.cost W) univ).threshold) := by
  let q := a.G.joinWeight a.cost W
  let i : Fin (joinCap a.G.m+1) := ⟨q,by omega⟩
  let p (j : Fin (joinCap a.G.m+1)) := decide (a.budget j.val univ).existsJoin
  have hFind : (List.finRange (joinCap a.G.m+1)).find? p = some i := by
    rw [← List.ofFn_id]
    apply (List.find?_ofFn_eq_some_of_injective (f := id) (i := i) Function.injective_id).mpr
    refine ⟨decide_eq_true (show (a.budget i.val univ).existsJoin from ⟨W,hW.1,hW.2.1,le_rfl⟩),fun j hj => ?_⟩
    simp only [id_eq,p,decide_eq_true_eq]
    rintro ⟨J,hJ,hT,hCost⟩
    exact (not_le_of_gt hj) ((hW.2.2 J hJ hT).trans hCost)
  have hSearch := Machine.runs_indexedFirst trialTest thresholdQuery.machine _ a.word p
    (fun j => ratWord (a.budget j.val univ).threshold) i
    (fun j => Machine.runs_compose _ _ _ _ _ (trialBudget.runs ⟨a,j⟩) (JoinBudget.runs_solve _ heven))
    (fun j _ => thresholdQuery.runs ⟨a,j⟩) hFind
  exact Machine.runs_compose _ _ _ _ _ ((budgetWidth.pair (WordQuery.id word)).runs a) hSearch

private abbrev Search := JoinSelection × ℕ
private def searchWord (x : Search) : Word := frameWord x.1.word (ratWord (x.1.budget x.2 univ).threshold)

private def deletionJob (x : (s : Search) × E s.1.G) : Word :=
  frameWord (List.replicate x.2.val true) (searchWord x.1)

private structure Deletion where
  a : JoinSelection
  b : ℕ
  A : Edges a.G
  e : E a.G

private def deletionWord (x : Deletion) : Word := frameWord (setWord x.A) (deletionJob ⟨(x.a,x.b),x.e⟩)

private def eraseEdge : WordQuery deletionWord (fun x => setWord (x.A.erase x.e)) :=
  let f := WordQuery.id deletionWord
  (f.right.left.pair f.left).mapOutput Machine.eraseMaskBit fun x => Machine.runs_eraseMaskBit x.A x.e

private def deleteQuery : Machine :=
  let f := (WordQuery.id deletionWord).right.right
  let w := f.left.left.pair (eraseEdge.pair (f.left.right.pair f.right))
  let test := w.machine.compose JoinBudget.solve
  test.chooseQuery eraseEdge.machine Machine.keepFrameContext

private lemma runs_deleteQuery (a : JoinSelection) (b : ℕ) (heven : Even a.terminals.card) (A : Edges a.G) (e : E a.G) :
    deleteQuery.runs (deletionWord ⟨a,b,A,e⟩)
      (setWord (if (a.budget b (A.erase e)).existsJoin then A.erase e else A)) := by
  let x : Deletion := ⟨a,b,A,e⟩
  let f := (WordQuery.id deletionWord).right.right
  let w := f.left.left.pair (eraseEdge.pair (f.left.right.pair f.right))
  have ht := Machine.runs_compose _ _ _ _ _ (w.runs x) (JoinBudget.runs_solve (a.budget b (A.erase e)) heven)
  by_cases h : (a.budget b (A.erase e)).existsJoin
  · rw [decide_eq_true h] at ht
    rw [ite_eq_left h]
    exact Machine.runs_chooseQuery _ _ _ ht (fun _ => eraseEdge.runs x) (by simp)
  · rw [decide_eq_false h] at ht
    rw [ite_eq_right h]
    exact Machine.runs_chooseQuery _ _ _ ht (by simp) (fun _ =>
      Machine.runs_keepFrameContext (setWord A) (deletionJob ⟨(a,b),e⟩))

private lemma deletion_trace (a : JoinSelection) (b : ℕ) (heven : Even a.terminals.card)
    (xs : List (E a.G)) (A : Edges a.G) (hA : (a.budget b A).existsJoin) :
    ∃ F ⊆ A, (a.budget b F).existsJoin ∧
      (∀ J ⊆ F, a.G.odd J = a.terminals → a.G.joinWeight a.cost J ≤ b → ∀ e ∈ xs, e ∈ F → e ∈ J) ∧
      InputBoundedWordFold deleteQuery (setWord A) (xs.map (fun e => deletionJob ⟨(a,b),e⟩)) (setWord F) := by
  induction xs generalizing A with
  | nil => exact ⟨A,Subset.rfl,hA,fun _ _ _ _ _ he => (List.not_mem_nil he).elim,.nil _⟩
  | cons e xs ih =>
    let A' := if (a.budget b (A.erase e)).existsJoin then A.erase e else A
    have hSub : A' ⊆ A := by
      by_cases h : (a.budget b (A.erase e)).existsJoin
      · simpa only [A',ite_eq_left h] using erase_subset e A
      · simp only [A',ite_eq_right h,Subset.rfl]
    have hKeep : (a.budget b A').existsJoin := by by_cases h : (a.budget b (A.erase e)).existsJoin <;> simp [A',h,hA]
    obtain ⟨F,hF,hEx,hCore,hTrace⟩ := ih A' hKeep
    refine ⟨F,hF.trans hSub,hEx,?_,?_⟩
    · intro J hJ hOdd hCost i hi hFi
      rcases List.mem_cons.mp hi with rfl | hi
      · by_cases h : (a.budget b (A.erase i)).existsJoin
        · have hmem : i ∈ A.erase i := by simpa only [A',ite_eq_left h] using hF hFi
          exact (notMem_erase _ _ hmem).elim
        · by_contra hMissing
          refine h ⟨J,?_,hOdd,hCost⟩
          intro j hj
          exact mem_erase.mpr ⟨fun he => hMissing (he ▸ hj),(hJ.trans (hF.trans hSub)) hj⟩
      · exact hCore J hJ hOdd hCost i hi hFi
    · rw [List.map_cons]
      exact .cons (runs_deleteQuery a b heven A e) (by simp only [setWord,List.length_ofFn]; omega) hTrace

private def deletionJobs : WordQuery searchWord (fun x => wordBatch ((List.finRange x.1.G.m).map
    (fun e => deletionJob ⟨x,e⟩))) :=
  let f := WordQuery.id searchWord
  let w := f.left.pipe (width.reindex Prod.fst)
  let h := WordQuery.indexedFramed (n := fun x : Search => x.1.G.m) (dataWord := searchWord)
    (entry := fun x e => deletionJob ⟨x,e⟩) (w.pair f) (WordQuery.id deletionJob)
  h.castOutput fun x => by simp only [List.ofFn_eq_map]

private def optimize : Machine :=
  let f := WordQuery.id searchWord
  ((f.left.pipe (allEdges.reindex Prod.fst)).pair deletionJobs).machine.compose (Machine.foldWords deleteQuery)

def findJoin : Machine := (Machine.identityWord.pairOutput firstBudget).compose optimize

theorem runs_findJoin (a : JoinSelection) (heven : Even a.terminals.card) (T : Edges a.G)
    (hT : a.G.odd T = a.terminals) (hCost : a.G.joinWeight a.cost T ≤ joinCap a.G.m) :
    ∃ J, a.G.minJoin univ a.terminals a.cost J ∧ findJoin.runs a.word (setWord J) := by
  obtain ⟨W,hW⟩ := exists_minJoin a.G a.cost (subset_univ T) hT
  let b := a.G.joinWeight a.cost W
  have hb : b ≤ joinCap a.G.m := (hW.2.2 _ (subset_univ T) hT).trans hCost
  have hA : (a.budget b univ).existsJoin := ⟨W,hW.1,hW.2.1,le_rfl⟩
  obtain ⟨F,_,⟨J,hJF,hJ,hJb⟩,hCore,hTrace⟩ := deletion_trace a b heven (List.finRange a.G.m) univ hA
  have hEq : F = J := subset_antisymm (fun e he => hCore J hJF hJ hJb e (List.mem_finRange e) he) hJF
  rw [hEq] at hTrace
  have hRun := Machine.runs_foldWords_inputBounded _ _ _ _ hTrace
  have hPrep := Machine.runs_pairOutput _ _ a.word _ _ (Machine.runs_identityWord a.word) (runs_firstBudget a heven W hW hb)
  have hInit := (((WordQuery.id searchWord).left.pipe (allEdges.reindex Prod.fst)).pair deletionJobs).runs (a,b)
  exact ⟨J,⟨subset_univ _,hJ,fun D hD hOdd => hJb.trans (hW.2.2 D hD hOdd)⟩,
    Machine.runs_compose _ _ _ _ _ hPrep (Machine.runs_compose _ _ _ _ _ hInit hRun)⟩

end JoinSelection
end BoundedWeights
