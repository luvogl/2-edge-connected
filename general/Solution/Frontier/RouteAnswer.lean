module

public import Solution.Frontier.RouteEncoding
public import Solution.Frontier.ChosenRouteCost
import Solution.Machines.BinaryFields
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.Composition
import Solution.Machines.SelectionQueries
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Read an optimized transition mask and emit its selected stops and
the distinct bypass labels whose arrival changed the stored symbol. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.SegmentRoutes

variable (a : SegmentRoutes)

@[expose] def answer : Finset a.Transition := Classical.choose a.choose_route

theorem answer_spec : MachineRoute.runs a.network.word (setWord a.answer) ∧
    (∃ l, a.network.Walk a.answer a.source a.sink l ∧ l.toFinset = a.answer) ∧
    (∀ i ∈ a.answer, a.network.enabled i = true) ∧
    (a.fallback ∈ a.answer → ¬ ∃ B l, a.fallback ∉ B ∧ a.network.Walk B a.source a.sink l ∧ ∀ i ∈ B, a.network.enabled i = true) ∧
    ∀ B l, a.network.Walk B a.source a.sink l → (∀ i ∈ B, a.network.enabled i = true) →
      (∑ i ∈ a.answer,a.network.spend i) ≤ ∑ i ∈ B,a.network.spend i := Classical.choose_spec a.choose_route

def optimize : WordQuery input (fun a => setWord a.answer) :=
  routeQuery.mapOutput MachineRoute (fun a => a.answer_spec.1)

structure Answer where
  a : SegmentRoutes
  mask : Finset a.Transition

namespace Answer

@[reducible, expose] def word (x : Answer) : Word := frameWord x.a.input (setWord x.mask)

@[expose] def visible (x : Answer) : Word := frameWord [decide (x.a.fallback ∈ x.mask)]
  (frameWord (setWord (x.a.visited x.mask)) (setWord (x.a.installed x.mask)))

private abbrev Stop := (x : Answer) × x.a.StopId
private abbrev Prev := (x : Stop) × x.1.a.Memory
private abbrev Next := (x : Prev) × x.1.1.a.Memory

@[reducible] private def stop (x : Stop) : Word := frameWord (List.replicate x.2.val true) x.1.word
@[reducible] private def prev (x : Prev) : Word := frameWord (List.replicate x.2.val true) (stop x.1)
@[reducible] private def next (x : Next) : Word := frameWord (List.replicate x.2.val true) (prev x.1)

private lemma position (a : SegmentRoutes) (j : a.Job) :
    (a.code (.inl j)).val = j.1.val*((a.labels+1)*(a.labels+1))+j.2.1.val*(a.labels+1)+j.2.2.val := by
  change j.2.2.val + (a.labels+1)*j.2.1.val + ((a.labels+1)*(a.labels+1))*j.1.val = _
  ring

private def unaryMultiply {T : Type} {input : T → Word} {m n : T → ℕ}
    (l : WordQuery input (fun a => List.replicate (m a) true))
    (r : WordQuery input (fun a => List.replicate (n a) true)) :
    WordQuery input (fun a => List.replicate (m a * n a) true) :=
  (l.pair r).mapOutput Machine.repeatWord fun a => Machine.runs_multiplyUnary (m a) (n a)

private def unaryAdd {T : Type} {input : T → Word} {m n : T → ℕ}
    (l : WordQuery input (fun a => List.replicate (m a) true))
    (r : WordQuery input (fun a => List.replicate (n a) true)) :
    WordQuery input (fun a => List.replicate (m a + n a) true) :=
  (l.append r).castOutput fun a => List.replicate_append_replicate

private def chosen : WordQuery next (fun x => [decide (x.1.1.1.a.code (.inl (x.1.1.2,x.1.2,x.2)) ∈ x.1.1.1.mask)]) :=
  let raw := WordQuery.id next
  let ctx := raw.right.right.right
  let n : WordQuery next (fun x => List.replicate (x.1.1.1.a.labels+1) true) := ctx.left.right.right.left.nextTicks
  let first := unaryMultiply raw.right.right.left (unaryMultiply n n)
  let second := unaryMultiply raw.right.left n
  let ticks : WordQuery next (fun x => List.replicate (x.1.1.1.a.code (.inl (x.1.1.2,x.1.2,x.2))).val true) :=
    (unaryAdd (unaryAdd first second) raw.left).castOutput fun x => by rw [position]
  ticks.maskBit (mask := fun x : Next => x.1.1.1.mask)
    (i := fun x => x.1.1.1.a.code (.inl (x.1.1.2,x.1.2,x.2))) ctx.right

private def hasAfter : WordQuery prev (fun x => [decide (∃ e, x.1.1.a.code (.inl (x.1.2,x.2,e)) ∈ x.1.1.mask)]) :=
  let raw := WordQuery.id prev
  let n := raw.right.right.left.right.right.left.nextTicks
  (n.pair raw).checkExists (dataWord := prev) (p := fun x e => x.1.1.a.code (.inl (x.1.2,x.2,e)) ∈ x.1.1.mask) chosen

private def hasStop : WordQuery stop (fun x => [decide (∃ b e, x.1.a.code (.inl (x.2,b,e)) ∈ x.1.mask)]) :=
  let raw := WordQuery.id stop
  let n := raw.right.left.right.right.left.nextTicks
  (n.pair raw).checkExists (dataWord := stop) (p := fun x b => ∃ e, x.1.a.code (.inl (x.2,b,e)) ∈ x.1.mask) hasAfter

private def stops : WordQuery word (fun x => setWord (x.a.visited x.mask)) :=
  let raw := WordQuery.id word
  ((raw.left.right.left.pair raw).writeMask (dataWord := word)
    (p := fun x i => ∃ b e, x.a.code (.inl (i,b,e)) ∈ x.mask) hasStop).castOutput fun x => by
      congr 1
      ext i
      simp only [visited,chosenJobs,mem_image,mem_filter,mem_univ,true_and]
      refine ⟨?_,?_⟩
      · rintro ⟨b,e,h⟩
        exact ⟨(i,b,e),h,rfl⟩
      · rintro ⟨⟨j,b,e⟩,h,rfl⟩
        exact ⟨b,e,h⟩

private abbrev Symbol := (x : Answer) × x.a.Memory
private abbrev ScanStop := (x : Symbol) × x.1.a.StopId
private abbrev ScanPrev := (x : ScanStop) × x.1.1.a.Memory

@[reducible] private def symbol (x : Symbol) : Word := frameWord (List.replicate x.2.val true) x.1.word
@[reducible] private def scanStop (x : ScanStop) : Word := frameWord (List.replicate x.2.val true) (symbol x.1)
@[reducible] private def scanPrev (x : ScanPrev) : Word := frameWord (List.replicate x.2.val true) (scanStop x.1)

private def installs : WordQuery scanPrev (fun x => [decide (x.2 ≠ x.1.1.2 ∧
    x.1.1.1.a.code (.inl (x.1.2,x.2,x.1.1.2)) ∈ x.1.1.1.mask)]) :=
  let raw := WordQuery.id scanPrev
  let enter := raw.right.right.left
  let prior := raw.left
  let F := (enter.pair (prior.pair (raw.right.left.pair raw.right.right.right))).pipe
    (chosen.reindex (fun x : ScanPrev => ⟨⟨⟨x.1.1.1,x.1.2⟩,x.2⟩,x.1.1.2⟩))
  ((prior.natValue.eqNat enter.natValue).notBit.andBit F).castOutput fun x => by
    simp only [Fin.val_inj,← decide_not,← Bool.decide_and]

private def installedAt : WordQuery scanStop (fun x => [decide (∃ b, b ≠ x.1.2 ∧
    x.1.1.a.code (.inl (x.2,b,x.1.2)) ∈ x.1.1.mask)]) :=
  let raw := WordQuery.id scanStop
  let n := raw.right.right.left.right.right.left.nextTicks
  (n.pair raw).checkExists (dataWord := scanStop)
    (p := fun x b => b ≠ x.1.2 ∧ x.1.1.a.code (.inl (x.2,b,x.1.2)) ∈ x.1.1.mask) installs

private def used : WordQuery symbol (fun x => [decide (∃ i b, b ≠ x.2 ∧
    x.1.a.code (.inl (i,b,x.2)) ∈ x.1.mask)]) :=
  let raw := WordQuery.id symbol
  let m := raw.right.left.right.left
  (m.pair raw).checkExists (dataWord := symbol) (p := fun x i =>
    ∃ b, b ≠ x.2 ∧ x.1.a.code (.inl (i,b,x.2)) ∈ x.1.mask) installedAt

private def symbols : WordQuery word (fun x => setWord (x.a.installed x.mask)) :=
  let raw := WordQuery.id word
  let n := raw.left.right.right.left.nextTicks
  ((n.pair raw).writeMask (dataWord := word) (p := fun x e =>
    ∃ i b, b ≠ e ∧ x.a.code (.inl (i,b,e)) ∈ x.mask) used).castOutput fun x => by
      congr 1
      ext e
      simp only [installed,chosenJobs,mem_image,mem_filter,mem_univ,true_and]
      refine ⟨?_,?_⟩
      · rintro ⟨i,b,hn,h⟩
        exact ⟨(i,b,e),⟨h,hn⟩,rfl⟩
      · rintro ⟨⟨i,b,j⟩,⟨h,hn⟩,rfl⟩
        exact ⟨i,b,hn,h⟩

private def hasFallback : WordQuery word (fun x => [decide (x.a.fallback ∈ x.mask)]) :=
  let raw := WordQuery.id word
  let idx : WordQuery word (fun x => List.replicate x.a.fallback.val true) :=
    raw.right.maskWidth.mapOutput Machine.dropBit fun x => by
      have h : x.a.network.m = x.a.fallback.val+1 := by
        unfold fallback code
        simp [finSumFinEquiv_apply_right,RouteNetwork.m]
        omega
      change Machine.dropBit.runs (List.replicate x.a.network.m true) _
      rw [h,List.replicate_succ]
      exact Machine.runs_dropBit true _
  idx.maskBit (i := fun x : Answer => x.a.fallback) (mask := fun x => x.mask) raw.right

def inspect : WordQuery word visible := hasFallback.pair (stops.pair symbols)

end Answer

def optimizeVisible : WordQuery input (fun a => (⟨a,a.answer⟩ : Answer).visible) :=
  ((WordQuery.id input).pair optimize).pipe (Answer.inspect.reindex fun a => ⟨a,a.answer⟩)

end WeightedECSS.Frontier.SegmentRoutes
