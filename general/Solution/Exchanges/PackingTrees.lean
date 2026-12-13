module

public import Solution.Machines.GuidePrefix
public import Solution.Optimization.AllowedTrees
public import Solution.Optimization.GraphSpend
import Solution.Exchanges.RankDefect
import Solution.Graph.Connectivity
import Solution.Graph.FreeEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.GraphValues
import Solution.Machines.MaskOperations
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Read the packing and compute a minimum tree with or without the installed free labels. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

structure PackingInput where
  G : Graph
  g : Guide G
  r : V G
  D : Arcs G

namespace PackingInput

@[expose] def tail (a : PackingInput) : Word := natWord a.r.val ++ a.G.arcsWord a.D
@[expose] def word (a : PackingInput) : Word := graphWord a.G ++ (guideWord a.g ++ a.tail)

def graph : WordQuery word (fun a => graphWord a.G) :=
  (WordQuery.id word).mapOutput Machine.graphPrefix fun a => Machine.runs_graphPrefix a.G _

def guide : WordQuery word (fun a => guideWord a.g) :=
  (WordQuery.id word).mapOutput Machine.graphGuide fun a => Machine.runs_graphGuide a.G a.g a.tail

private def fields : WordQuery word tail :=
  (WordQuery.id word).mapOutput Machine.dropGraphGuide fun a => Machine.runs_dropGraphGuide a.G a.g a.tail

def root : WordQuery word (fun a => natWord a.r.val) :=
  fields.mapOutput Machine.readNatWord fun a => Machine.runs_readNatWord a.r.val _

def arcs : WordQuery word (fun a => a.G.arcsWord a.D) :=
  fields.mapOutput Machine.dropNatWord fun a => Machine.runs_dropNatWord a.r.val _

def width : WordQuery word (fun a => List.replicate a.G.m true) :=
  (WordQuery.id word).mapOutput Machine.edgeCount fun a => Machine.runs_edgeCount a.G _

def emptyMask : WordQuery word (fun a => setWord (∅ : Edges a.G)) :=
  width.mapOutput (Machine.mapWord (fun _ => [false]) []) fun a => by
    simpa only [← List.map_eq_flatMap,List.map_replicate,List.append_nil,setWord,notMem_empty,decide_false,List.ofFn_const] using
      Machine.runs_mapWord (fun _ => [false]) [] (List.replicate a.G.m true)

private def free : WordQuery word (fun a => setWord a.G.free) :=
  (WordQuery.id word).mapOutput Machine.graphFreeMask fun a => Machine.runs_graphFreeMask a.G _

private def projected : WordQuery word (fun a => setWord (a.G.proj a.D)) :=
  (width.pair arcs).mapOutput Machine.projectArcs fun a => Machine.runs_projectArcs a.G a.D

private def allowed (install : Bool) : WordQuery word (fun a =>
    setWord (if install then a.G.proj a.D ∪ a.G.free else a.G.proj a.D)) :=
  match install with
  | false => projected
  | true => (projected.pair free).mapOutput (Machine.zipMasks Bool.or) fun a => by
    have h := Machine.runs_zipMasks Bool.or (setWord (a.G.proj a.D)) (setWord a.G.free) (by simp [setWord])
    rw [zipMasks_setWord Bool.or (a.G.proj a.D) a.G.free (a.G.proj a.D ∪ a.G.free) (by simp [Bool.decide_or])] at h
    exact h

private def initial (install : Bool) : WordQuery word (fun a => setWord (if install then a.G.free else ∅)) :=
  match install with
  | false => emptyMask
  | true => free

def tree (install : Bool) : Machine :=
  (graph.pair ((allowed install).pair (initial install))).machine.compose Machine.minimumAllowedTree

theorem runs_tree (a : PackingInput) (hD : a.G.packing a.r a.D) (hn : a.G.normal) (install : Bool) :
    let S := if install then a.G.proj a.D ∪ a.G.free else a.G.proj a.D
    let F := if install then a.G.free else ∅
    ∃ T, (tree install).runs a.word (setWord T) ∧ a.G.tree T ∧ F ⊆ T ∧ T ⊆ S ∧
      ∀ U, a.G.tree U → U ⊆ S → a.G.price T ≤ a.G.price U := by
  let G := a.G
  let S := if install then G.proj a.D ∪ G.free else G.proj a.D
  let F : Edges G := if install then G.free else ∅
  have hp := G.packing_proj_joined hD
  have hS : G.proj a.D ⊆ S := by cases install <;> simp [S]
  have hF : G.forest F := by
    cases install
    · simp [F,Graph.forest]
    · exact hn.1
  have hFS : F ⊆ S := by cases install <;> simp [S,F]
  have hz : ∀ e ∈ F, G.c e = 0 := by
    intro e he
    cases install
    · exact (notMem_empty _ he).elim
    · exact (mem_filter.mp he).2
  obtain ⟨T,hr,ht⟩ := Machine.runs_minimumAllowedTree G S F a.r.pos hF hFS hz
    (fun u v => G.joined_mono hS (hp u v))
  exact ⟨T,Machine.runs_compose _ _ _ _ _ ((graph.pair ((allowed install).pair (initial install))).runs a) hr,ht⟩

def spend : WordQuery word (fun a => ratWord (rationalSpend a.G a.g)) :=
  (graph.pair guide).mapOutput Machine.graphSpend fun a => Machine.runs_graphSpend a.G a.g

private abbrev Picked := (a : PackingInput) × Edges a.G

private def pickedWord (x : Picked) : Word := frameWord (setWord x.2) x.1.word

private def price : WordQuery pickedWord (fun x => ratWord (x.1.G.price x.2)) :=
  let fields := WordQuery.id pickedWord
  let prices := fields.right.mapOutput Machine.graphPriceVector (fun x => Machine.runs_graphPriceVector x.1.G _)
  fields.left.sumOn prices

def minimumValue : Machine := ((tree false).pairOutput Machine.identityWord).compose price.machine

theorem runs_minimumValue (a : PackingInput) (hD : a.G.packing a.r a.D) (hn : a.G.normal) :
    ∃ m : ℚ, (m : ℝ) = a.G.packingMST a.D ∧ 0 ≤ m ∧ minimumValue.runs a.word (ratWord m) := by
  obtain ⟨T,hM,hT,_,hTD,hMin⟩ := runs_tree a hD hn false
  have he := a.G.optimal_packing_tree_price a.D T hT hTD hMin
  exact ⟨a.G.price T,he.symm,sum_nonneg (fun e _ => a.G.nonneg e),
    Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hM (Machine.runs_identityWord _))
      (price.runs ⟨a,T⟩)⟩

theorem runs_freeTree (a : PackingInput) (hD : a.G.packing a.r a.D) (hn : a.G.normal) :
    ∃ T, (tree true).runs a.word (setWord T) ∧ a.G.treeFor T ∧ T ⊆ a.G.proj a.D ∪ a.G.free ∧
      (a.G.price T : ℝ) ≤ a.G.packingMST a.D := by
  obtain ⟨T,hM,hT,hF,hTD,hMin⟩ := runs_tree a hD hn true
  obtain ⟨U,_,hU,_,hUD,hUMin⟩ := runs_tree a hD hn false
  have he := a.G.optimal_packing_tree_price a.D U hU hUD hUMin
  refine ⟨T,hM,⟨hT,hF⟩,hTD,?_⟩
  rw [he]
  exact_mod_cast hMin U hU (hUD.trans subset_union_left)

end PackingInput
end WeightedECSS
