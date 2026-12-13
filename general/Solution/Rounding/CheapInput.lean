module

public import Solution.Packing.ReferenceMachine
public import Solution.Packing.ReferenceInput
public import Solution.Machines.GuidePrefix
import Solution.Machines.BinaryFields
import Solution.Machines.CountedWords
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.QueryFields
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Extract the tree-test inputs and encode the reference pass and its outcomes. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

structure CheapInput where
  G : Graph
  g : Guide G
  r : V G
  D : Arcs G
  R : Edges G
  T : Edges G
  u : ℚ

namespace CheapInput

@[expose] def tail (a : CheapInput) : Word :=
  natWord a.r.val ++ (a.G.arcsWord a.D ++ (setWord a.R ++ (setWord a.T ++ ratWord a.u)))

@[expose] def word (a : CheapInput) : Word := graphWord a.G ++ (guideWord a.g ++ a.tail)

def graph : WordQuery word (fun a => graphWord a.G) :=
  (WordQuery.id word).mapOutput Machine.graphPrefix fun a => Machine.runs_graphPrefix a.G _

def guide : WordQuery word (fun a => guideWord a.g) :=
  (WordQuery.id word).mapOutput Machine.graphGuide fun a => Machine.runs_graphGuide a.G a.g a.tail

private def fields : WordQuery word tail :=
  (WordQuery.id word).mapOutput Machine.dropGraphGuide fun a => Machine.runs_dropGraphGuide a.G a.g a.tail

def root : WordQuery word (fun a => natWord a.r.val) :=
  fields.mapOutput Machine.readNatWord fun a => Machine.runs_readNatWord a.r.val _

private def afterRoot : WordQuery word (fun a => a.G.arcsWord a.D ++ (setWord a.R ++ (setWord a.T ++ ratWord a.u))) :=
  fields.mapOutput Machine.dropNatWord fun a => Machine.runs_dropNatWord a.r.val _

private def width : WordQuery word (fun a => List.replicate a.G.m true) :=
  (WordQuery.id word).mapOutput Machine.edgeCount fun a => Machine.runs_edgeCount a.G _

private def arcWidth : WordQuery word (fun a => List.replicate (a.G.arcsWord a.D).length true) :=
  width.mapOutput (Machine.mapWord (fun _ => [true,true]) []) fun a => by
    have h := Machine.runs_mapWord (fun _ : Bool => [true,true]) [] (List.replicate a.G.m true)
    have hflat (n : ℕ) : (List.replicate n true).flatMap (fun _ : Bool => [true,true]) = List.replicate (n+n) true := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [show n+1+(n+1) = n+n+1+1 by omega]
        simp only [List.replicate_succ,List.flatMap_cons,List.cons_append,List.nil_append,ih]
    simp only [hflat,List.append_nil] at h
    simpa only [arcsWord_eq_map,List.length_map,arcOrder_length] using h

def arcs : WordQuery word (fun a => a.G.arcsWord a.D) :=
  (arcWidth.pair afterRoot).mapOutput Machine.takeCountedPrefix fun a => Machine.runs_takeCountedPrefix (a.G.arcsWord a.D) _

private def afterArcs : WordQuery word (fun a => setWord a.R ++ (setWord a.T ++ ratWord a.u)) :=
  (arcWidth.pair afterRoot).mapOutput Machine.dropCountedPrefix fun a => Machine.runs_dropCountedPrefix (a.G.arcsWord a.D) _

private def afterExtra : WordQuery word (fun a => setWord a.T ++ ratWord a.u) :=
  (width.pair afterArcs).mapOutput Machine.dropCountedPrefix fun a => by
    simpa only [setWord,List.length_ofFn] using Machine.runs_dropCountedPrefix (setWord a.R) (setWord a.T ++ ratWord a.u)

def tree : WordQuery word (fun a => setWord a.T) :=
  (width.pair afterExtra).mapOutput Machine.takeCountedPrefix fun a => by
    simpa only [setWord,List.length_ofFn] using Machine.runs_takeCountedPrefix (setWord a.T) (ratWord a.u)

def deficit : WordQuery word (fun a => ratWord a.u) :=
  (width.pair afterExtra).mapOutput Machine.dropCountedPrefix fun a => by
    simpa only [setWord,List.length_ofFn] using Machine.runs_dropCountedPrefix (setWord a.T) (ratWord a.u)

def referenceArgs : WordQuery word (fun a => referenceInput a.G a.r a.D a.T) :=
  (graph.append (root.append (arcs.append tree))).castOutput fun a => by simp only [referenceInput,List.append_assoc]

end CheapInput
end WeightedECSS
