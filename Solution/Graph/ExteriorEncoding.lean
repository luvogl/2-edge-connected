module

public import Solution.Machines.QueryFields
public import Solution.Machines.MaskOperations
import Solution.Graph.Connectivity
import Solution.Graph.ArcEncoding
import Solution.Graph.FreeEncoding
import Solution.Graph.JoinEncoding
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.UnaryLookups

/-! Select the positive-cost links between distinct components of an edge set. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

theorem Machine.runs_unionSetWord {n : ℕ} (S T : Finset (Fin n)) :
    (Machine.zipMasks (· || ·)).runs (frameWord (setWord S) (setWord T)) (setWord (S ∪ T)) := by
  have h := Machine.runs_zipMasks (· || ·) (setWord S) (setWord T) (by simp only [setWord,List.length_ofFn])
  rwa [zipMasks_setWord (· || ·) S T (S ∪ T) (fun e => by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq,mem_union])] at h

theorem Machine.runs_subtractSetWord {n : ℕ} (S T : Finset (Fin n)) :
    (Machine.zipMasks (fun x y => x && !y)).runs (frameWord (setWord S) (setWord T)) (setWord (S \ T)) := by
  have h := Machine.runs_zipMasks (fun x y => x && !y) (setWord S) (setWord T) (by simp only [setWord,List.length_ofFn])
  rwa [zipMasks_setWord (fun x y => x && !y) S T (S \ T) (fun e => by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,mem_sdiff])] at h

namespace WordQuery

variable {A : Type} {input : A → Word} {n : A → ℕ}
variable {S T : (a : A) → Finset (Fin (n a))}

def intersectMask (s : WordQuery input (fun a => setWord (S a)))
    (t : WordQuery input (fun a => setWord (T a))) : WordQuery input (fun a => setWord (S a ∩ T a)) :=
  (s.pair t).mapOutput (Machine.zipMasks (· && ·)) fun a => by
    have h := Machine.runs_zipMasks (· && ·) (setWord (S a)) (setWord (T a)) (by simp only [setWord,List.length_ofFn])
    rw [zipMasks_setWord (· && ·) (S a) (T a) (S a ∩ T a) (fun e => by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,mem_inter])] at h
    exact h

def unionMask (s : WordQuery input (fun a => setWord (S a)))
    (t : WordQuery input (fun a => setWord (T a))) : WordQuery input (fun a => setWord (S a ∪ T a)) :=
  (s.pair t).mapOutput (Machine.zipMasks (· || ·)) fun a => Machine.runs_unionSetWord (S a) (T a)

def subtractMask (s : WordQuery input (fun a => setWord (S a)))
    (t : WordQuery input (fun a => setWord (T a))) : WordQuery input (fun a => setWord (S a \ T a)) :=
  (s.pair t).mapOutput (Machine.zipMasks (fun x y => x && !y)) fun a => Machine.runs_subtractSetWord (S a) (T a)

end WordQuery

private abbrev ExteriorInput := (G : Graph) × Edges G

private def exteriorWord (a : ExteriorInput) : Word := frameWord (graphWord a.1) (setWord a.2)

private def exteriorData (a : ExteriorInput) : Word :=
  frameWord (exteriorWord a)
    (frameWord (setWord a.1.free) (wordBatch ((arcOrder a.1).map (endpointFrame a.1))))

private def exteriorDataQuery : WordQuery exteriorWord exteriorData :=
  let input := WordQuery.id exteriorWord
  let free := input.left.mapOutput Machine.graphFreeMask fun a => by
    simpa only [List.append_nil] using Machine.runs_graphFreeMask a.1 []
  let endpoints := input.left.mapOutput Machine.arcEndpointTable fun a => by
    simpa only [List.append_nil] using Machine.runs_arcEndpointTable a.1 []
  input.pair (free.pair endpoints)

private abbrev ExteriorEdge := (a : ExteriorInput) × E a.1

private def exteriorEdgeWord (x : ExteriorEdge) : Word :=
  frameWord (List.replicate x.2.val true) (exteriorData x.1)

private def exteriorEdgeQuery : WordQuery exteriorEdgeWord (fun x => [decide
    (x.2 ∈ x.1.1.links ∧ ¬ x.1.1.joined x.1.2 (x.1.1.ends x.2).1 (x.1.1.ends x.2).2)]) :=
  let fields := WordQuery.id exteriorEdgeWord
  let i := fields.left
  let dataWord := fields.right
  let free := i.maskBit dataWord.right.left
  let endpoints : WordQuery exteriorEdgeWord (fun x => endpointFrame x.1.1 (x.2,false)) :=
    (i.pair dataWord.right.right).mapOutput Machine.batchAt fun x => by
      have h := Machine.runs_batchAt ((arcOrder x.1.1).map (endpointFrame x.1.1)) x.2.val
        (by rw [List.length_map,arcOrder_length]; omega)
      rwa [arcEndpointAt_edge x.1.1 x.2] at h
  let joined := (endpoints.left.pair (endpoints.right.pair dataWord.left)).mapOutput Machine.graphJoin fun x =>
    Machine.runs_graphJoin x.1.1 x.1.2 (x.1.1.ends x.2).1 (x.1.1.ends x.2).2
  (free.notBit.andBit joined.notBit).castOutput fun x => by
    simp [Graph.mem_component_iff,Graph.links,mem_sdiff]

private def exteriorQuery : WordQuery exteriorWord (fun a => setWord (a.1.exterior a.2)) :=
  let width : WordQuery exteriorWord (fun a => List.replicate a.1.m true) :=
    (WordQuery.id exteriorWord).left.mapOutput Machine.edgeCount fun a => by
    simpa only [List.append_nil] using Machine.runs_edgeCount a.1 []
  (WordQuery.writeMask (n := fun a : ExteriorInput => a.1.m) (dataWord := exteriorData)
    (p := fun a e => e ∈ a.1.links ∧ ¬ a.1.joined a.2 (a.1.ends e).1 (a.1.ends e).2)
    (width.pair exteriorDataQuery) exteriorEdgeQuery).castOutput fun a => by
    congr 1
    ext e
    simp only [Graph.exterior,mem_filter,mem_univ,true_and]

def Machine.graphExterior : Machine := exteriorQuery.machine

theorem Machine.runs_graphExterior (G : Graph) (A : Edges G) :
    Machine.graphExterior.runs (frameWord (graphWord G) (setWord A)) (setWord (G.exterior A)) :=
  exteriorQuery.runs ⟨G,A⟩

end BoundedWeights
