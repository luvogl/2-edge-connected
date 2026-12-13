module

public import Solution.Banks.ComponentQuotient
public import Solution.Banks.ComplementaryLabels
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Graph.MarkedFreeEncoding
import Solution.Machines.GraphRows
import Mathlib.Tactic

/-! Emit the bank quotient with one row per physical label. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

@[reducible] private def Data.quotient (a : Data) : Graph := a.input.G.componentGraph a.input.F

private def edgeRoot (b : EdgeIndex) (side : Bool) : V b.1.input.G :=
  b.1.input.G.componentRoot b.1.input.F (b.1.input.G.arcEnds (b.2,side)).1

private def quotientEndpoint (side : Bool) : WordQuery edgeWord (fun b => List.replicate (edgeRoot b side).val true) :=
  (endpointBlock side).mapOutput Machine.minimumMaskIndex (fun b =>
    Machine.runs_minimumMaskIndex _ (b.1.input.G.component_nonempty_at b.1.input.F _))

private def quotientRow (b : EdgeIndex) : Word :=
  edgeRowWord b.1.quotient b.2

private def quotientRowQuery : WordQuery edgeWord quotientRow :=
  (((quotientEndpoint false).natValue.append (quotientEndpoint true).natValue).append
    (WordQuery.const edgeWord (ratWord 0))).castOutput fun b => by
      simp only [quotientRow,edgeRowWord,Data.quotient,componentGraph,edgeRoot,Graph.arcEnds,Bool.false_eq_true,
        ite_true,ite_false,List.append_assoc,Prod.fst_swap]

private def quotientGraph : WordQuery Data.word (fun a => graphWord a.quotient) :=
  let raw := WordQuery.id Data.word
  let g := raw.left.left
  let n := raw.left.pipe (vertices.reindex Data.input)
  let m := g.mapOutput Machine.binaryEdgeCount (fun a => Machine.runs_binaryEdgeCount a.input.G)
  let rows := (dataLabelTicks.pair raw).indexed (n := fun a => a.input.G.m) (dataWord := Data.word)
    (entry := fun a e => quotientRow ⟨a,e⟩) quotientRowQuery
  (((n.append (WordQuery.const Data.word [false])).append m).append rows).castOutput fun a => by
    simp only [quotientRow,edgeRowWord,graphWord,Data.quotient,componentGraph,List.append_assoc,Function.comp_def]

end WeightedECSS.Bank
