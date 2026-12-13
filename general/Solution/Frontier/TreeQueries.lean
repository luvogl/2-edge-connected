module

public import Solution.Frontier.AttachmentCuts
public import Solution.Machines.SelectionQueries
import Solution.Graph.PathEncoding
import Solution.Graph.QueryOperations
import Solution.Ascending.EligibilityEncoding
import Mathlib.Tactic

/-! Read parent, ancestor and branch data from the table of root paths. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

structure TreeData where
  G : Graph
  bought : Edges G
  root : V G
  isTree : G.tree bought

abbrev TreeData.order (a : TreeData) : RootOrder (V a.G) := rootedOrder a.G a.bought a.isTree a.root

@[expose] def TreeData.word (a : TreeData) : Word :=
  frameWord (graphWord a.G) (frameWord (List.replicate a.root.val true) (setWord a.bought))

@[expose] def TreeData.table (a : TreeData) : Word :=
  wordBatch (List.ofFn fun v : V a.G => setWord (a.G.path a.bought a.root v))

@[expose] def TreeData.lookup (a : TreeData) : Word :=
  frameWord (graphWord a.G) (frameWord (List.replicate a.root.val true) a.table)

abbrev ticks {n : ℕ} (a : Fin n) : Word := List.replicate a.val true

end WeightedECSS.Frontier

namespace WeightedECSS.WordQuery
open Frontier Graph

variable {A : Type} {input : A → Word} {t : A → TreeData}

def withTreeTable (q : WordQuery input (fun x => (t x).word)) :
    WordQuery input (fun x => (t x).lookup) :=
  let table : WordQuery input (fun x => (t x).table) := q.mapOutput Machine.rootPathMasks
    (fun x => Machine.runs_rootPathMasks (t x).G (t x).isTree (t x).root)
  q.left.pair (q.right.left.pair table)

def treePath {v : (x : A) → V (t x).G} (q : WordQuery input (fun x => (t x).lookup))
    (idx : WordQuery input (fun x => ticks (v x))) :
    WordQuery input (fun x => setWord ((t x).G.path (t x).bought (t x).root (v x))) :=
  idx.batchLookup (n := fun x => (t x).G.n) (record := fun x a => setWord ((t x).G.path (t x).bought (t x).root a))
    q.right.right

def treeBefore {u v : (x : A) → V (t x).G} (q : WordQuery input (fun x => (t x).lookup))
    (uQ : WordQuery input (fun x => ticks (u x))) (vQ : WordQuery input (fun x => ticks (v x))) :
    WordQuery input (fun x => [decide ((t x).order.before (u x) (v x))]) :=
  ((q.treePath uQ).subsetBit (q.treePath vQ)).castOutput fun _ => by
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private lemma find_eq_some_of_unique {n : ℕ} {p : Fin n → Prop} [∀ i, Decidable (p i)]
    {a : Fin n} (ha : p a) (hu : ∀ b, p b → b = a) :
    (List.finRange n).find? (fun j => decide (p j)) = some a := by
  cases h : (List.finRange n).find? (fun j => decide (p j)) with
  | none => exact (List.find?_eq_none.mp h a (List.mem_finRange a) (decide_eq_true ha)).elim
  | some b => exact congrArg some (hu b (of_decide_eq_true (List.find?_some (p := fun j => decide (p j)) h)))

private structure VertexPair where
  t : TreeData
  a : V t.G
  b : V t.G

private def VertexPair.word (d : VertexPair) : Word := frameWord d.t.lookup (frameWord (ticks d.a) (ticks d.b))

private abbrev VertexCandidate := (d : VertexPair) × V d.t.G

private def vertexCandidateWord (x : VertexCandidate) : Word := frameWord (ticks x.2) x.1.word

private def vertexCandidateRaw := WordQuery.id vertexCandidateWord

private def candidateTable : WordQuery vertexCandidateWord (fun x => x.1.t.lookup) := vertexCandidateRaw.right.left

private def vertexCandidateTicks : WordQuery vertexCandidateWord (fun x => ticks x.2) := vertexCandidateRaw.left

private def pairRaw := WordQuery.id VertexPair.word

private def pairCandidates : WordQuery VertexPair.word (fun d => frameWord (List.replicate d.t.G.n true) d.word) :=
  (pairRaw.left.left.vertexTicks (G := fun d : VertexPair => d.t.G)).pair pairRaw

private def meetCandidate (z : VertexCandidate) : Prop :=
  let a := z.1
  a.t.G.path a.t.bought a.t.root z.2 = a.t.G.path a.t.bought a.t.root a.a ∩ a.t.G.path a.t.bought a.t.root a.b

private def meetTest : WordQuery vertexCandidateWord (fun z => [decide (meetCandidate z)]) :=
  let a := candidateTable.treePath (v := fun x => x.1.a) vertexCandidateRaw.right.right.left
  let b := candidateTable.treePath (v := fun x => x.1.b) vertexCandidateRaw.right.right.right
  let w := candidateTable.treePath (v := fun x => x.2) vertexCandidateTicks
  (w.equalMaskBit (a.interMask b)).castOutput fun _ => by
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private def meetVertex : WordQuery VertexPair.word (fun d => ticks (d.t.order.meet d.a d.b)) :=
  (pairCandidates.firstOr (p := fun d i => decide (meetCandidate ⟨d,i⟩)) (v := fun _ i => ticks i)
    meetTest vertexCandidateTicks pairRaw.right.right).castOutput fun d => by
    have he : meetCandidate ⟨d,d.t.order.meet d.a d.b⟩ :=
      Classical.choose_spec (d.t.G.common_root_path d.t.isTree d.t.root d.a d.b)
    have hUnique (j : V d.t.G) (hj : meetCandidate ⟨d,j⟩) : j = d.t.order.meet d.a d.b :=
      d.t.G.root_paths_injective d.t.isTree d.t.root (hj.trans he.symm)
    rw [find_eq_some_of_unique (p := fun j => meetCandidate ⟨d,j⟩) he hUnique]
    rfl

private def branchCandidate (z : VertexCandidate) : Prop :=
  let a := z.1
  a.t.order.before a.a z.2 ∧ a.t.order.before z.2 a.b ∧ a.t.order.depth a.a + 1 = a.t.order.depth z.2

private def branchTest : WordQuery vertexCandidateWord (fun z => [decide (branchCandidate z)]) :=
  let left : WordQuery vertexCandidateWord (fun z => ticks z.1.a) := vertexCandidateRaw.right.right.left
  let right : WordQuery vertexCandidateWord (fun z => ticks z.1.b) := vertexCandidateRaw.right.right.right
  let l := candidateTable.treeBefore left vertexCandidateTicks
  let r := candidateTable.treeBefore vertexCandidateTicks right
  let dl := (candidateTable.treePath left).maskTicks.nextTicks.natValue
  let dw := (candidateTable.treePath vertexCandidateTicks).maskTicks.natValue
  (l.andBit (r.andBit (dl.eqNat dw))).castOutput fun z => by
    by_cases h₁ : z.1.t.order.before z.1.a z.2 <;> by_cases h₂ : z.1.t.order.before z.2 z.1.b <;>
      by_cases h₃ : z.1.t.order.depth z.1.a + 1 = z.1.t.order.depth z.2 <;>
      simp [branchCandidate,h₁,h₂,h₃] <;> exact h₃

private lemma branch_self_or_nonancestor (d : VertexPair) (h : ¬ (d.t.order.before d.a d.b ∧ d.a ≠ d.b)) :
    d.t.order.branch d.a d.b = d.b := by
  rw [RootOrder.branch,dite_eq_right]
  rintro ⟨j,hj⟩
  obtain ⟨hn,ha,hb⟩ := (mem_filter.mp hj).2
  exact h ⟨d.t.order.trans ha hb,fun he => hn (d.t.order.antisymm ha (he ▸ hb))⟩

private def branchVertex : WordQuery VertexPair.word (fun d => ticks (d.t.order.branch d.a d.b)) :=
  (pairCandidates.firstOr (p := fun d i => decide (branchCandidate ⟨d,i⟩)) (v := fun _ i => ticks i)
    branchTest vertexCandidateTicks pairRaw.right.right).castOutput fun d => by
    let T := d.t.order
    by_cases h : T.before d.a d.b ∧ d.a ≠ d.b
    · obtain ⟨ha,hb,_,hd⟩ := T.branch_spec h.1 h.2
      have he : branchCandidate ⟨d,T.branch d.a d.b⟩ := ⟨ha,hb,hd.symm⟩
      have hUnique (j : V d.t.G) (hj : branchCandidate ⟨d,j⟩) : j = T.branch d.a d.b :=
        T.eq_of_depth hj.2.1 hb (hj.2.2.symm.trans hd.symm)
      rw [find_eq_some_of_unique (p := fun j => branchCandidate ⟨d,j⟩) he hUnique]
      rfl
    · have hFalse (j : V d.t.G) (_ : j ∈ List.finRange d.t.G.n) : ¬ decide (branchCandidate ⟨d,j⟩) = true := by
        intro hj
        obtain ⟨ha,hb,hd⟩ := of_decide_eq_true hj
        change T.depth d.a + 1 = T.depth j at hd
        apply h
        refine ⟨T.trans ha hb,fun he => ?_⟩
        have he' := T.antisymm ha (he ▸ hb)
        have hD : T.depth d.a = T.depth j := congrArg T.depth he'
        omega
      rw [List.find?_eq_none.mpr hFalse,branch_self_or_nonancestor d h]
      rfl

def treeMeet {u v : (x : A) → V (t x).G} (q : WordQuery input (fun x => (t x).lookup))
    (uQ : WordQuery input (fun x => ticks (u x))) (vQ : WordQuery input (fun x => ticks (v x))) :
    WordQuery input (fun x => ticks ((t x).order.meet (u x) (v x))) :=
  (q.pair (uQ.pair vQ)).pipe (meetVertex.reindex fun x => ⟨t x,u x,v x⟩)

def treeBranch {u v : (x : A) → V (t x).G} (q : WordQuery input (fun x => (t x).lookup))
    (uQ : WordQuery input (fun x => ticks (u x))) (vQ : WordQuery input (fun x => ticks (v x))) :
    WordQuery input (fun x => ticks ((t x).order.branch (u x) (v x))) :=
  (q.pair (uQ.pair vQ)).pipe (branchVertex.reindex fun x => ⟨t x,u x,v x⟩)

def treeAttachment {u v : (x : A) → V (t x).G} (q : WordQuery input (fun x => (t x).lookup))
    (uQ : WordQuery input (fun x => ticks (u x))) (vQ : WordQuery input (fun x => ticks (v x))) :
    WordQuery input (fun x => ticks ((t x).order.attachment (u x) (v x))) :=
  let meet := q.treeMeet uQ vQ
  ((meet.natValue.eqNat uQ.natValue).choose (q.treeBranch uQ vQ) (q.treeBranch meet uQ)).castOutput fun x => by
    by_cases h : (t x).order.meet (u x) (v x) = u x
    · simp [RootOrder.attachment,h]
    · have h' : ((t x).order.meet (u x) (v x)).val ≠ (u x).val := fun e => h (Fin.ext e)
      simp [RootOrder.attachment,h,h']

end WeightedECSS.WordQuery
