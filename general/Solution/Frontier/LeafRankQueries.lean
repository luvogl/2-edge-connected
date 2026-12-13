module

public import Solution.Frontier.OrderedColumns
import Solution.Machines.SelectionQueries
import Solution.Ascending.EligibilityEncoding
import Mathlib.Tactic

/-! Compare the column priorities and count predecessors of a leaf.
The comparisons work directly from the masks and their rational-free
integer ordering keys. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier

structure ColumnTable where
  n : ℕ
  k : ℕ
  root : Finset (Fin n)
  column : Fin k → Finset (Fin n)
  key : Fin k → ℕ

namespace ColumnTable
variable (a : ColumnTable)

@[expose] def record (i : Fin a.k) : Word := frameWord (setWord (a.column i)) (natWord (a.key i))

@[reducible, expose] def word : Word := frameWord (List.replicate a.k true)
  (frameWord (setWord a.root) (wordBatch (List.ofFn a.record)))

@[expose] def precedes (v w : Fin a.n) : Prop :=
  ∃ i, v ∈ a.column i ∧ w ∉ a.column i ∧
    ∀ j, a.key j < a.key i → (v ∈ a.column j ↔ w ∈ a.column j)

@[expose] def predecessors (v : Fin a.n) : Finset (Fin a.n) := a.root.filter fun w => a.precedes w v

abbrev LeafJob := (a : ColumnTable) × Fin a.n
@[reducible, expose] def leafJob (x : LeafJob) : Word :=
  frameWord (List.replicate x.2.val true) x.1.word

private abbrev CompareJob := (x : LeafJob) × Fin x.1.n
@[reducible] private def compareJob (x : CompareJob) : Word :=
  frameWord (List.replicate x.2.val true) (leafJob x.1)

private abbrev FirstJob := (r : CompareJob) × Fin r.1.1.k
@[reducible] private def firstJob (x : FirstJob) : Word := frameWord (List.replicate x.2.val true) (compareJob x.1)

private abbrev EarlierJob := (r : FirstJob) × Fin r.1.1.1.k
@[reducible] private def earlierJob (x : EarlierJob) : Word := frameWord (List.replicate x.2.val true) (firstJob x.1)

private def readFirst : WordQuery firstJob (fun x => x.1.1.1.record x.2) :=
  let raw := WordQuery.id firstJob
  raw.left.batchLookup (n := fun x : FirstJob => x.1.1.1.k) (i := fun x => x.2) (record := fun x i => x.1.1.1.record i)
    raw.right.right.right.right.right

private def agreesEarlier : WordQuery earlierJob (fun x =>
    [decide (x.1.1.1.1.key x.2 < x.1.1.1.1.key x.1.2 →
      (x.1.1.2 ∈ x.1.1.1.1.column x.2 ↔ x.1.1.1.2 ∈ x.1.1.1.1.column x.2))]) :=
  let raw := WordQuery.id earlierJob
  let data : WordQuery earlierJob (fun x => wordBatch (List.ofFn x.1.1.1.1.record)) :=
    raw.right.right.right.right.right.right
  let r := raw.left.batchLookup (n := fun x : EarlierJob => x.1.1.1.1.k) (i := fun x => x.2)
    (record := fun x i => x.1.1.1.1.record i) data
  let f := raw.right.pipe (readFirst.reindex fun x : EarlierJob => x.1)
  let smaller := r.right.compareNat f.right
  let v := raw.right.right.left.maskBit (mask := fun x : EarlierJob => x.1.1.1.1.column x.2) (i := fun x => x.1.1.2) r.left
  let w := raw.right.right.right.left.maskBit (mask := fun x : EarlierJob => x.1.1.1.1.column x.2) (i := fun x => x.1.1.1.2) r.left
  let same := (v.andBit w).orBit (v.notBit.andBit w.notBit)
  (smaller.notBit.orBit same).castOutput fun x => by
    simp only [← decide_not,← Bool.decide_or,← Bool.decide_and,List.cons.injEq,and_true]
    exact decide_eq_decide.mpr (by tauto)

private def witnesses : WordQuery firstJob (fun x =>
    [decide (x.1.2 ∈ x.1.1.1.column x.2 ∧ x.1.1.2 ∉ x.1.1.1.column x.2 ∧
      ∀ j, x.1.1.1.key j < x.1.1.1.key x.2 →
      (x.1.2 ∈ x.1.1.1.column j ↔ x.1.1.2 ∈ x.1.1.1.column j))]) :=
  let raw := WordQuery.id firstJob
  let c : WordQuery firstJob (fun x => List.replicate x.1.1.1.k true) := raw.right.right.right.left
  let v := raw.right.left.maskBit (i := fun x : FirstJob => x.1.2) (mask := fun x => x.1.1.1.column x.2) readFirst.left
  let w := raw.right.right.left.maskBit (i := fun x : FirstJob => x.1.1.2) (mask := fun x => x.1.1.1.column x.2) readFirst.left
  let agree := (c.pair raw).checkAll (dataWord := firstJob)
    (p := fun x j => x.1.1.1.key j < x.1.1.1.key x.2 →
      (x.1.2 ∈ x.1.1.1.column j ↔ x.1.1.2 ∈ x.1.1.1.column j)) agreesEarlier
  (v.andBit (w.notBit.andBit agree)).castOutput fun x => by
    simp only [← decide_not,← Bool.decide_and]

private def earlier : WordQuery compareJob (fun x => [decide (x.1.1.precedes x.2 x.1.2)]) :=
  let raw := WordQuery.id compareJob
  let count : WordQuery compareJob (fun x => List.replicate x.1.1.k true) := raw.right.right.left
  ((count.pair raw).checkExists (dataWord := compareJob) (p := fun x i =>
    x.2 ∈ x.1.1.column i ∧ x.1.2 ∉ x.1.1.column i ∧ ∀ j, x.1.1.key j < x.1.1.key i →
      (x.2 ∈ x.1.1.column j ↔ x.1.2 ∈ x.1.1.column j)) witnesses).castOutput fun x => by
        congr 1
        exact decide_eq_decide.mpr Iff.rfl

private def predecessorBit : WordQuery compareJob (fun x => [decide (x.2 ∈ x.1.1.root ∧ x.1.1.precedes x.2 x.1.2)]) :=
  let raw := WordQuery.id compareJob
  let root : WordQuery compareJob (fun x => setWord x.1.1.root) := raw.right.right.right.left
  let inRoot := raw.left.maskBit (mask := fun x : CompareJob => x.1.1.root) (i := fun x => x.2) root
  (inRoot.andBit earlier).castOutput fun x => by simp only [← Bool.decide_and]

def rankQuery : WordQuery leafJob (fun x => List.replicate (x.1.predecessors x.2).card true) :=
  let raw := WordQuery.id leafJob
  let root : WordQuery leafJob (fun x => setWord x.1.root) := raw.right.right.left
  let bits := (root.maskWidth.pair raw).writeMask (dataWord := leafJob)
    (p := fun x i => i ∈ x.1.root ∧ x.1.precedes i x.2) predecessorBit
  let mask : WordQuery leafJob (fun x => setWord (x.1.predecessors x.2)) := bits.castOutput fun x => by
    congr 1
    ext v
    simp [predecessors]
  WordQuery.maskTicks (S := fun x : LeafJob => x.1.predecessors x.2) mask

end ColumnTable
end WeightedECSS.Frontier
