module

public import Solution.Machines.QueryFields
public import Solution.Graph.JoinEncoding
import Solution.Graph.Connectivity
import Solution.Graph.DegreeEncoding
import Solution.Machines.GraphRows
import Mathlib.Tactic

/-! Select the exterior labels of the components of a supplied mask. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

@[expose] def componentCandidates (G : Graph) (P X : Edges G) : Edges G :=
  X.filter fun e => ¬ G.joined P (G.ends e).1 (G.ends e).2

end WeightedECSS.Graph

namespace WeightedECSS.Bank

private structure CandidateInput where
  graph : Graph
  paths : Edges graph
  labels : Edges graph

private def CandidateInput.word (a : CandidateInput) : Word :=
  frameWord (graphWord a.graph) (frameWord (setWord a.paths) (setWord a.labels))

private abbrev CandidateIndex := (a : CandidateInput) × E a.graph

private def candidateIndexWord (a : CandidateIndex) : Word :=
  frameWord (List.replicate a.2.val true) a.1.word

private def candidateIndexBit : WordQuery candidateIndexWord
    (fun a => [decide (a.2 ∈ a.1.graph.componentCandidates a.1.paths a.1.labels)]) :=
  let raw := WordQuery.id candidateIndexWord
  let ends := (raw.left.pair raw.right.left).mapOutput Machine.edgeEndpointsAt
    (fun a => Machine.runs_edgeEndpointsAt a.1.graph a.2)
  let joined := (ends.left.pair (ends.right.pair (raw.right.left.pair raw.right.right.left))).mapOutput
    Machine.graphJoin (fun a => Machine.runs_graphJoin a.1.graph a.1.paths (a.1.graph.ends a.2).1 (a.1.graph.ends a.2).2)
  ((raw.left.maskBit raw.right.right.right).andBit joined.notBit).castOutput
    (fun a => by simp only [componentCandidates,mem_filter,Bool.decide_and,← decide_not,Graph.mem_component_iff])

private def componentCandidatesQuery : WordQuery CandidateInput.word
    (fun a => setWord (a.graph.componentCandidates a.paths a.labels)) :=
  let raw := WordQuery.id CandidateInput.word
  let n := raw.left.mapOutput Machine.edgeCount (fun a => by simpa only [List.append_nil] using Machine.runs_edgeCount a.graph [])
  ((n.pair raw).writeMask (n := fun a => a.graph.m) (dataWord := CandidateInput.word)
    (p := fun a (e : E a.graph) => e ∈ a.graph.componentCandidates a.paths a.labels) candidateIndexBit).castOutput
    (fun a => by congr 1; ext e; simp)

end WeightedECSS.Bank

namespace WeightedECSS

def Machine.componentCandidates : Machine := Bank.componentCandidatesQuery.machine

theorem Machine.runs_componentCandidates (G : Graph) (P X : Edges G) :
    Machine.componentCandidates.runs (frameWord (graphWord G) (frameWord (setWord P) (setWord X)))
      (setWord (G.componentCandidates P X)) :=
  Bank.componentCandidatesQuery.runs ⟨G,P,X⟩

end WeightedECSS
