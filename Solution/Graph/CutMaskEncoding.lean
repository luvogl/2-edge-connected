module

public import Solution.Graph.ExteriorEncoding
import Solution.Graph.ArcEncoding
import Solution.Graph.Connectivity
import Solution.Graph.FreeEncoding
import Solution.Machines.GraphRows
import Solution.Machines.UnaryLookups

/-! Identify the positive-cost edges crossing a given shore. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

private abbrev CutInput := (G : Graph) × Shore G

private def cutInput (a : CutInput) : Word := frameWord (graphWord a.1) (setWord a.2)

private def cutData (a : CutInput) : Word := frameWord (setWord a.2)
  (frameWord (setWord a.1.free) (wordBatch ((arcOrder a.1).map (endpointFrame a.1))))

private def cutDataQuery : WordQuery cutInput cutData :=
  let fields := WordQuery.id cutInput
  let free := fields.left.mapOutput Machine.graphFreeMask fun a => by
    simpa only [List.append_nil] using Machine.runs_graphFreeMask a.1 []
  let ends := fields.left.mapOutput Machine.arcEndpointTable fun a => by
    simpa only [List.append_nil] using Machine.runs_arcEndpointTable a.1 []
  fields.right.pair (free.pair ends)

private def cutEdgeInput (x : (a : CutInput) × E a.1) : Word := frameWord (List.replicate x.2.val true) (cutData x.1)

private def cutEdge (x : (a : CutInput) × E a.1) : Prop := x.2 ∈ x.1.1.cut x.1.1.links x.1.2

private def cutEdgeQuery : WordQuery cutEdgeInput (fun x => [decide (cutEdge x)]) :=
  let fields := WordQuery.id cutEdgeInput
  let i := fields.left
  let shore := fields.right.left
  let free := i.maskBit fields.right.right.left
  let ends : WordQuery cutEdgeInput (fun x => endpointFrame x.1.1 (x.2,false)) :=
    (i.pair fields.right.right.right).mapOutput Machine.batchAt fun x => by
      have h := Machine.runs_batchAt ((arcOrder x.1.1).map (endpointFrame x.1.1)) x.2.val
        (by rw [List.length_map,arcOrder_length]; omega)
      rwa [arcEndpointAt_edge x.1.1 x.2] at h
  let a := ends.left.maskBit shore
  let b := ends.right.maskBit shore
  let crosses := (a.andBit b.notBit).orBit (b.andBit a.notBit)
  (free.notBit.andBit crosses).castOutput fun x => by
    apply congrArg (fun b : Bool => [b])
    apply Bool.eq_iff_iff.mpr
    have he : cutEdge x ↔ x.2 ∈ x.1.1.links ∧
        ¬ ((x.1.1.ends x.2).1 ∈ x.1.2 ↔ (x.1.1.ends x.2).2 ∈ x.1.2) :=
      Graph.mem_cut_iff x.1.1 x.1.1.links x.1.2 x.2
    rw [decide_eq_true_eq,he]
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,
      Graph.links,mem_sdiff,mem_univ,true_and,Graph.arcEnds,Bool.false_eq_true,ite_false]
    tauto

private def cutMask : WordQuery cutInput (fun a => setWord (a.1.cut a.1.links a.2)) :=
  let width : WordQuery cutInput (fun a => List.replicate a.1.m true) :=
    (WordQuery.id cutInput).left.mapOutput Machine.edgeCount fun a => by
      simpa only [List.append_nil] using Machine.runs_edgeCount a.1 []
  (WordQuery.writeMask (n := fun a : CutInput => a.1.m) (dataWord := cutData)
    (p := fun a e => cutEdge ⟨a,e⟩) (width.pair cutDataQuery) cutEdgeQuery).castOutput fun a => by
    congr 1
    ext e
    rw [mem_filter]
    exact ⟨And.right,fun he => ⟨mem_univ _,he⟩⟩

def Machine.graphCutLinks : Machine := cutMask.machine

theorem Machine.runs_graphCutLinks (G : Graph) (S : Shore G) :
    Machine.graphCutLinks.runs (frameWord (graphWord G) (setWord S)) (setWord (G.cut G.links S)) :=
  cutMask.runs ⟨G,S⟩

end BoundedWeights
