module

public import Solution.Ascending.NearMSTSpecialCases
public import Solution.Ascending.NearAssembly
import Solution.Ascending.EligibilityEncoding
import Solution.Graph.FreeEncoding
import Solution.Graph.ComponentEdges
import Solution.Machines.GraphPrefix
import Solution.Machines.GuidePrefix
import Mathlib.Tactic

/-! Parse the near-MST call and select the connected-free or grid branch. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph Climb

structure NearInput where
  G : Graph
  g : Guide G
  d : Guide G
  context : G.context (realPoint g)
  admissible : G.admissible d

@[expose] def NearInput.word (x : NearInput) : Word :=
  graphWord x.G ++ guideWord x.g ++ guideWord x.d

def nearGraph : WordQuery NearInput.word (fun x => graphWord x.G) :=
  (WordQuery.id NearInput.word).mapOutput Machine.graphPrefix fun x => by
    simpa only [NearInput.word,List.append_assoc] using Machine.runs_graphPrefix x.G (guideWord x.g ++ guideWord x.d)

def nearPrice : WordQuery NearInput.word (fun x => guideWord x.d) :=
  (WordQuery.id NearInput.word).mapOutput Machine.dropGraphGuide fun x => by
    simpa only [NearInput.word,List.append_assoc] using Machine.runs_dropGraphGuide x.G x.g (guideWord x.d)

def nearFree : WordQuery NearInput.word (fun x => setWord x.G.free) :=
  nearGraph.mapOutput Machine.graphFreeMask fun x => by
    simpa only [List.append_nil] using Machine.runs_graphFreeMask x.G []

private def nearRoot (x : NearInput) : V x.G := ⟨0,by have := x.context.1; omega⟩

private theorem component_free_iff (d : NearInput) :
    d.G.component d.G.free (nearRoot d) = univ ↔ d.G.k ≤ 1 := by
  constructor
  · intro h
    have hMem (u : V d.G) : d.G.component d.G.free u = univ := by
      have hu : u ∈ d.G.component d.G.free (nearRoot d) := h.symm ▸ mem_univ u
      exact (d.G.component_eq_of_mem ((d.G.mem_components_iff _ _).mpr ⟨nearRoot d,rfl⟩) hu).trans h
    have he : d.G.components d.G.free ⊆ {univ} := by
      intro C hC
      obtain ⟨u,rfl⟩ := (d.G.mem_components_iff _ _).mp hC
      exact mem_singleton.mpr (hMem u)
    exact (card_le_card he).trans_eq (card_singleton _)
  · intro h
    exact eq_univ_of_forall (fun u => (d.G.mem_component_iff _ _ _).mpr (d.G.free_joined_of_k_le_one h _ u))

def connectedFreeBit : WordQuery NearInput.word (fun x => [decide (x.G.k ≤ 1)]) :=
  let graph := nearGraph
  let table := graph.componentMasks (G := NearInput.G) nearFree
  let component := (WordQuery.const NearInput.word []).batchLookup (i := nearRoot)
    (record := fun x u => setWord (x.G.component x.G.free u)) table
  (component.equalMaskBit (graph.vertexTicks (G := NearInput.G)).univMask).castOutput fun x => by
    congr 1
    exact decide_eq_decide.mpr (component_free_iff x)

def connectedInput : WordQuery NearInput.word (fun x =>
    frameWord (graphWord x.G) (frameWord (guideWord x.d) (frameWord (setWord x.G.free) (setWord x.G.links)))) :=
  nearGraph.pair (nearPrice.pair (nearFree.pair (nearFree.complementMask (n := fun x : NearInput => x.G.m))))

structure NearGrid where
  raw : NearInput
  p : Grid
  valid : raw.G.grid raw.d p

@[reducible, expose] def NearGrid.x (d : NearGrid) : AscendingInput :=
  ⟨d.raw.G,d.raw.g,d.raw.d,d.p,⟨d.raw.context,d.raw.admissible,d.valid⟩⟩

@[expose] def NearGrid.word (d : NearGrid) : Word := frameWord d.raw.word d.p.word

@[expose] def NearGrid.packet (d : NearGrid) : Word :=
  frameWord d.x.word (frameWord d.p.word d.x.context)

def nearGridPacket : WordQuery NearGrid.word NearGrid.packet :=
  let raw := WordQuery.id NearGrid.word
  let joined : WordQuery NearGrid.word (fun d => d.x.word) := raw.left.append raw.right
  joined.pair (raw.right.pair (joined.pipe (ascendingContext.reindex NearGrid.x)))

def nearGridIndex : WordQuery NearGrid.packet (fun d => guideWord d.raw.d ++ d.p.word) :=
  let raw := WordQuery.id NearGrid.packet
  (raw.right.right.climbPrice (x := NearGrid.x)).append raw.right.left

end WeightedECSS
