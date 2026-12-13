module

public import Solution.Banks.WalkMasks
public import Solution.Machines.QueryFields
import Solution.Graph.DegreeEncoding
import Solution.Machines.GraphHeader
import Mathlib.Tactic

/-! Read the non-isolated vertices of a physical mask. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def activeVertices (A : Edges G) : Shore G :=
  univ.filter fun v => 0 < G.degree A v

theorem activeVertices_eq_maskVertices (A : Edges G)
    (hLoop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) :
    G.activeVertices A = G.maskVertices A := by
  ext v
  simp only [activeVertices,mem_filter,mem_univ,true_and,degree,card_pos,maskVertices,mem_biUnion]
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨he,h⟩ := (G.mem_cut_iff _ _ _).mp he
    simp only [mem_insert,mem_singleton] at h ⊢
    exact ⟨e,he,by tauto⟩
  · rintro ⟨e,he,h⟩
    refine ⟨e,(G.mem_cut_iff _ _ _).mpr ⟨he,?_⟩⟩
    rcases mem_insert.mp h with h | h
    · simp [h,(hLoop e he).symm]
    · have h := mem_singleton.mp h
      simp [h,hLoop e he]

end WeightedECSS.Graph

namespace WeightedECSS

private structure ActiveInput where
  graph : Graph
  labels : Edges graph

private def ActiveInput.word (a : ActiveInput) : Word := frameWord (graphWord a.graph) (setWord a.labels)
private abbrev ActiveIndex := (a : ActiveInput) × V a.graph
private def activeIndexWord (a : ActiveIndex) : Word := frameWord (List.replicate a.2.val true) a.1.word

private def activeBit : WordQuery activeIndexWord (fun a => [decide (0 < a.1.graph.degree a.1.labels a.2)]) :=
  let raw := WordQuery.id activeIndexWord
  let d := raw.mapOutput Machine.degreeOnMask (fun a => Machine.runs_degreeOnMask a.1.graph a.1.labels a.2)
  (WordQuery.const activeIndexWord (natWord 0)).compareNat d

private def activeMask : WordQuery ActiveInput.word (fun a => setWord (a.graph.activeVertices a.labels)) :=
  let raw := WordQuery.id ActiveInput.word
  let n : WordQuery ActiveInput.word (fun a => List.replicate a.graph.n true) :=
    raw.left.mapOutput Machine.takeUnaryPrefix fun a => by
      simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix a.graph.n _
  (n.pair raw).writeMask (n := fun a => a.graph.n) (dataWord := ActiveInput.word)
    (p := fun a (v : V a.graph) => 0 < a.graph.degree a.labels v) activeBit

def Machine.activeVerticesMask : Machine := activeMask.machine

theorem Machine.runs_activeVerticesMask (G : Graph) (A : Edges G) :
    Machine.activeVerticesMask.runs (frameWord (graphWord G) (setWord A)) (setWord (G.activeVertices A)) :=
  activeMask.runs ⟨G,A⟩

end WeightedECSS
