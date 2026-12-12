module

public import Solution.Machines.WordQueries
import Solution.Machines.BitQueries
import Solution.Machines.IndexedQueries
import Solution.Machines.MaskTests
import Solution.Machines.NaturalComparison
import Solution.Machines.UnaryBounds
import Solution.Machines.UnaryLookups

/-! Read fields from tables and combine Boolean queries in a word encoding. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.WordQuery

variable {A : Type} {input : A → Word}

def batchLookup {n : A → ℕ} {i : (a : A) → Fin (n a)} {record : (a : A) → Fin (n a) → Word}
    (idx : WordQuery input (fun a => List.replicate (i a).val true))
    (table : WordQuery input (fun a => wordBatch (List.ofFn (record a)))) :
    WordQuery input (fun a => record a (i a)) :=
  (idx.pair table).mapOutput Machine.batchAt fun a => by
    have h := Machine.runs_batchAt (List.ofFn (record a)) (i a).val (by simpa only [List.length_ofFn] using (i a).isLt)
    simpa only [List.getElem_ofFn,Fin.eta] using h

def maskBit {n : A → ℕ} {i : (a : A) → Fin (n a)} {mask : (a : A) → Finset (Fin (n a))}
    (idx : WordQuery input (fun a => List.replicate (i a).val true))
    (q : WordQuery input (fun a => setWord (mask a))) :
    WordQuery input (fun a => [decide (i a ∈ mask a)]) :=
  (idx.pair q).mapOutput Machine.bitAt fun a => by
    have h := Machine.runs_bitAt (setWord (mask a)) (i a).val
      (by simpa only [setWord,List.length_ofFn] using (i a).isLt)
    simpa only [setWord,List.getElem_ofFn,Fin.eta] using h

def natValue {n : A → ℕ} (q : WordQuery input (fun a => List.replicate (n a) true)) :
    WordQuery input (fun a => natWord (n a)) :=
  q.mapOutput Machine.unaryToNat (fun a => Machine.runs_unaryToNat (n a))

def compareNat {a b : A → ℕ} (q : WordQuery input (fun x => natWord (a x)))
    (r : WordQuery input (fun x => natWord (b x))) : WordQuery input (fun x => [decide (a x < b x)]) :=
  (q.pair r).mapOutput Machine.lessNat (fun x => Machine.runs_lessNat (a x) (b x))

def eqNat {a b : A → ℕ} (q : WordQuery input (fun x => natWord (a x)))
    (r : WordQuery input (fun x => natWord (b x))) : WordQuery input (fun x => [decide (a x = b x)]) :=
  (q.pair r).mapOutput Machine.equalNat (fun x => Machine.runs_equalNat (a x) (b x))

def notBit {p : A → Bool} (q : WordQuery input (fun x => [p x])) : WordQuery input (fun x => [!p x]) :=
  ⟨q.machine.negateBit,fun x => Machine.runs_negateBit _ (q.runs x)⟩

def andBit {p r : A → Bool} (q : WordQuery input (fun x => [p x])) (s : WordQuery input (fun x => [r x])) :
    WordQuery input (fun x => [p x && r x]) :=
  ⟨q.machine.andQuery s.machine,fun x => Machine.runs_andQuery _ _ (q.runs x) (s.runs x)⟩

def orBit {p r : A → Bool} (q : WordQuery input (fun x => [p x])) (s : WordQuery input (fun x => [r x])) :
    WordQuery input (fun x => [p x || r x]) :=
  ⟨q.machine.orQuery s.machine,fun x => Machine.runs_orQuery _ _ (q.runs x) (s.runs x)⟩

def castOutput {left right : A → Word} (q : WordQuery input left) (h : ∀ x, left x = right x) :
    WordQuery input right :=
  ⟨q.machine,fun x => h x ▸ q.runs x⟩

def checkAll {n : A → ℕ} {dataWord : A → Word} {p : (a : A) → Fin (n a) → Prop}
    [∀ a i, Decidable (p a i)] [∀ a, Decidable (∀ i, p a i)]
    (q : WordQuery input (fun a => frameWord (List.replicate (n a) true) (dataWord a)))
    (r : WordQuery (fun x : (a : A) × Fin (n a) => frameWord (List.replicate x.2.val true) (dataWord x.1))
      (fun x => [decide (p x.1 x.2)])) : WordQuery input (fun a => [decide (∀ i, p a i)]) :=
  q.mapOutput (Machine.indexedAll r.machine) (fun a =>
    Machine.runs_indexedAll r.machine (n a) (dataWord a) (p a) (fun i => r.runs ⟨a,i⟩))

def checkExists {n : A → ℕ} {dataWord : A → Word} {p : (a : A) → Fin (n a) → Prop}
    [∀ a i, Decidable (p a i)] [∀ a, Decidable (∃ i, p a i)]
    (q : WordQuery input (fun a => frameWord (List.replicate (n a) true) (dataWord a)))
    (r : WordQuery (fun x : (a : A) × Fin (n a) => frameWord (List.replicate x.2.val true) (dataWord x.1))
      (fun x => [decide (p x.1 x.2)])) : WordQuery input (fun a => [decide (∃ i, p a i)]) :=
  q.mapOutput (Machine.indexedExists r.machine) (fun a =>
    Machine.runs_indexedExists r.machine (n a) (dataWord a) (p a) (fun i => r.runs ⟨a,i⟩))

def writeMask {n : A → ℕ} {dataWord : A → Word} {p : (a : A) → Fin (n a) → Prop}
    [∀ a i, Decidable (p a i)]
    (q : WordQuery input (fun a => frameWord (List.replicate (n a) true) (dataWord a)))
    (r : WordQuery (fun x : (a : A) × Fin (n a) => frameWord (List.replicate x.2.val true) (dataWord x.1))
      (fun x => [decide (p x.1 x.2)])) :
    WordQuery input (fun a => setWord (univ.filter (p a))) :=
  (q.indexed (entry := fun a i => [decide (p a i)]) r).castOutput fun a => by
    rw [flatten_ofFn_singleton]
    congr 1
    funext i
    exact decide_eq_decide.mpr (by simp only [mem_filter,mem_univ,true_and])

end BoundedWeights.WordQuery
