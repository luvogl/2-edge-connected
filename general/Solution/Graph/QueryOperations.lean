module

public import Solution.Machines.QueryFields
import Solution.Exchanges.ScanCuts
import Solution.Graph.ComponentEncoding
import Solution.Graph.DegreeEncoding
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.MaskExtremes
import Solution.Machines.MaskOperations
import Solution.Machines.MaskTests
import Solution.Machines.WordTransforms
import Solution.Paths.InducedMask
import Mathlib.Tactic

/-! Lift common operations on edge, shore and component encodings to word queries. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.WordQuery

open Graph

variable {T : Type} {input : T → Word} {n : T → ℕ} {G : T → Graph}

section Masks

variable {A B : (a : T) → Finset (Fin (n a))}

def diffMask (q : WordQuery input (fun a => setWord (A a))) (r : WordQuery input (fun a => setWord (B a))) :
    WordQuery input (fun a => setWord (A a \ B a)) :=
  (q.pair r).mapOutput (Machine.zipMasks (fun x y => x && !y)) fun a => by
    have h := Machine.runs_zipMasks (fun x y => x && !y) (setWord (A a)) (setWord (B a)) (by simp [setWord])
    rwa [zipMasks_setWord _ _ _ (A a \ B a) (by simp [Bool.decide_and,decide_not])] at h

def unionMask (q : WordQuery input (fun a => setWord (A a))) (r : WordQuery input (fun a => setWord (B a))) :
    WordQuery input (fun a => setWord (A a ∪ B a)) :=
  (q.pair r).mapOutput (Machine.zipMasks (· || ·)) fun a => by
    have h := Machine.runs_zipMasks (· || ·) (setWord (A a)) (setWord (B a)) (by simp [setWord])
    rwa [zipMasks_setWord _ _ _ (A a ∪ B a) (by simp [Bool.decide_or])] at h

def interMask (q : WordQuery input (fun a => setWord (A a))) (r : WordQuery input (fun a => setWord (B a))) :
    WordQuery input (fun a => setWord (A a ∩ B a)) :=
  (q.pair r).mapOutput (Machine.zipMasks (· && ·)) fun a => by
    have h := Machine.runs_zipMasks (· && ·) (setWord (A a)) (setWord (B a)) (by simp [setWord])
    rwa [zipMasks_setWord _ _ _ (A a ∩ B a) (by simp [Bool.decide_and])] at h

def complementMask (q : WordQuery input (fun a => setWord (A a))) : WordQuery input (fun a => setWord (univ \ A a)) :=
  q.mapOutput (Machine.mapWord (fun b => [!b]) []) fun a => by
    simpa only [List.append_nil,← List.map_eq_flatMap,setWord,List.map_ofFn,Function.comp_def,mem_sdiff,mem_univ,true_and,decide_not] using
      Machine.runs_mapWord (fun b => [!b]) [] (setWord (A a))

def subsetBit (q : WordQuery input (fun a => setWord (A a))) (r : WordQuery input (fun a => setWord (B a))) :
    WordQuery input (fun a => [decide (A a ⊆ B a)]) :=
  (q.pair r).mapOutput Machine.subsetMask (fun a => Machine.runs_subsetMask (A a) (B a))

def equalMaskBit (q : WordQuery input (fun a => setWord (A a))) (r : WordQuery input (fun a => setWord (B a))) :
    WordQuery input (fun a => [decide (A a = B a)]) :=
  (q.pair r).mapOutput Machine.equalMasks (fun a => Machine.runs_equalMasks (A a) (B a))

def eraseBit {f : (a : T) → Fin (n a)} (q : WordQuery input (fun a => setWord (A a)))
    (idx : WordQuery input (fun a => List.replicate (f a).val true)) : WordQuery input (fun a => setWord ((A a).erase (f a))) :=
  (idx.pair q).mapOutput Machine.eraseMaskBit (fun a => Machine.runs_eraseMaskBit (A a) (f a))

end Masks

def vertexTicks (q : WordQuery input (fun a => graphWord (G a))) : WordQuery input (fun a => List.replicate (G a).n true) :=
  q.mapOutput Machine.takeUnaryPrefix fun a => by
    simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix (G a).n _

def edgeTicks (q : WordQuery input (fun a => graphWord (G a))) : WordQuery input (fun a => List.replicate (G a).m true) :=
  q.mapOutput Machine.edgeCount fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount (G a) []

def endTicks {e : (a : T) → E (G a)} (idx : WordQuery input (fun a => List.replicate (e a).val true))
    (q : WordQuery input (fun a => graphWord (G a))) : WordQuery input (fun a =>
      frameWord (List.replicate ((G a).ends (e a)).1.val true) (List.replicate ((G a).ends (e a)).2.val true)) :=
  (idx.pair q).mapOutput Machine.edgeEndpointsAt (fun a => Machine.runs_edgeEndpointsAt (G a) (e a))

def componentMasks {B : (a : T) → Edges (G a)} (q : WordQuery input (fun a => graphWord (G a)))
    (b : WordQuery input (fun a => setWord (B a))) :
    WordQuery input (fun a => wordBatch (List.ofFn fun v : V (G a) => setWord ((G a).component (B a) v))) :=
  (q.append b).mapOutput Machine.markedComponentMasks (fun a => Machine.runs_markedComponentMasks (G a) (B a))

def cutMask {B : (a : T) → Edges (G a)} {S : (a : T) → Shore (G a)} (q : WordQuery input (fun a => graphWord (G a)))
    (b : WordQuery input (fun a => setWord (B a))) (s : WordQuery input (fun a => setWord (S a))) :
    WordQuery input (fun a => setWord ((G a).cut (B a) (S a))) :=
  (q.pair (s.pair b)).mapOutput Machine.scanCutMask (fun a => Machine.runs_scanCutMask (G a) (S a) (B a))

def internalMask {B : (a : T) → Edges (G a)} {S : (a : T) → Shore (G a)} (q : WordQuery input (fun a => graphWord (G a)))
    (b : WordQuery input (fun a => setWord (B a))) (s : WordQuery input (fun a => setWord (S a))) :
    WordQuery input (fun a => setWord ((G a).internal (B a) (S a))) :=
  (q.pair (b.pair s)).mapOutput Machine.induceEdgeMask (fun a => Machine.runs_induceEdgeMask (G a) (B a) (S a))

end WeightedECSS.WordQuery
