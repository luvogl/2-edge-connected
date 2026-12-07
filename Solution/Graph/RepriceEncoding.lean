module

public import Solution.Machines.GraphValues
public import Solution.Machines.QueryFields
import Solution.Machines.BinaryFields
import Solution.Machines.GraphHeader
import Solution.Machines.UnaryLookups

/-! Write the same labelled graph with a new vector of nonnegative edge prices. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def Graph.reprice (G : Graph) (c : E G → ℚ) (h : ∀ e, 0 ≤ c e) : Graph :=
  { G with c := c, nonneg := h }

private structure RepriceInput where
  G : Graph
  c : E G → ℚ
  nonneg : ∀ e, 0 ≤ c e

private def repriceInput (a : RepriceInput) : Word := frameWord (graphWord a.G) (vectorWord a.c)

private def repriceContext (a : RepriceInput) : Word :=
  frameWord ((List.finRange a.G.m).flatMap (edgeRowWord a.G)) (vectorWord a.c)

private def repriceContextQuery : WordQuery repriceInput repriceContext :=
  let fields := WordQuery.id repriceInput
  let rows := fields.left.mapOutput Machine.dropGraphHeader fun a => by
    have h := Machine.runs_dropGraphHeader a.G []
    have he : (List.ofFn fun e : E a.G => natWord (a.G.ends e).1.val ++ natWord (a.G.ends e).2.val ++
        ratWord (a.G.c e)).flatten = (List.finRange a.G.m).flatMap (edgeRowWord a.G) := by
      simp only [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq]
      rfl
    simpa only [List.append_nil,he] using h
  rows.pair fields.right

private abbrev RepriceEdge := (a : RepriceInput) × E a.G

private def repriceEdgeWord (x : RepriceEdge) : Word := frameWord (List.replicate x.2.val true) (repriceContext x.1)

private def repriceEdge : WordQuery repriceEdgeWord
    (fun x => natWord (x.1.G.ends x.2).1.val ++ natWord (x.1.G.ends x.2).2.val ++ ratWord (x.1.c x.2)) :=
  let fields := WordQuery.id repriceEdgeWord
  let row : WordQuery repriceEdgeWord (fun x => edgeRowWord x.1.G x.2) :=
    (fields.left.pair fields.right.left).mapOutput Machine.edgeRowAt fun x => by
      have h := Machine.runs_edgeRowAt x.1.G (List.finRange x.1.G.m) [] x.2.val (by simp)
      have he : (List.finRange x.1.G.m)[x.2.val]'(by simp) = x.2 := Fin.ext (by simp)
      simpa only [List.append_nil,he] using h
  let u := row.mapOutput Machine.readNatWord fun x => by
    simpa only [edgeRowWord,List.append_assoc] using Machine.runs_readNatWord (x.1.G.ends x.2).1.val
      (natWord (x.1.G.ends x.2).2.val ++ ratWord (x.1.G.c x.2))
  let tail := row.mapOutput Machine.dropNatWord fun x => by
    simpa only [edgeRowWord,List.append_assoc] using Machine.runs_dropNatWord (x.1.G.ends x.2).1.val
      (natWord (x.1.G.ends x.2).2.val ++ ratWord (x.1.G.c x.2))
  let v := tail.mapOutput Machine.readNatWord fun x => Machine.runs_readNatWord (x.1.G.ends x.2).2.val (ratWord (x.1.G.c x.2))
  let p := (fields.left.pair fields.right.right).mapOutput Machine.ratWordAt fun x => by
    have h := Machine.runs_ratWordAt (List.ofFn x.1.c) [] x.2.val (by simp)
    simpa only [vectorWord,List.append_nil,List.getElem_ofFn,Fin.eta] using h
  (u.append (v.append p)).castOutput fun x =>
    (List.append_assoc (natWord (x.1.G.ends x.2).1.val) (natWord (x.1.G.ends x.2).2.val) (ratWord (x.1.c x.2))).symm

private def repriceQuery : WordQuery repriceInput (fun a => graphWord (a.G.reprice a.c a.nonneg)) :=
  let graph := (WordQuery.id repriceInput).left
  let n : WordQuery repriceInput (fun a => List.replicate a.G.n true) := graph.mapOutput Machine.takeUnaryPrefix fun a => by
    simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix a.G.n _
  let m : WordQuery repriceInput (fun a => List.replicate a.G.m true) := graph.mapOutput Machine.edgeCount fun a => by
    simpa only [List.append_nil] using Machine.runs_edgeCount a.G []
  let rows := WordQuery.indexed (n := fun a : RepriceInput => a.G.m) (dataWord := repriceContext)
    (entry := fun a e => natWord (a.G.ends e).1.val ++ natWord (a.G.ends e).2.val ++ ratWord (a.c e))
    (m.pair repriceContextQuery) repriceEdge
  (n.append ((WordQuery.const _ [false]).append (m.natValue.append rows))).castOutput fun _ =>
    by simp only [graphWord,Graph.reprice,List.append_assoc]

noncomputable def Machine.repriceGraph : Machine := repriceQuery.machine

theorem Machine.runs_repriceGraph (G : Graph) (c : E G → ℚ) (h : ∀ e, 0 ≤ c e) :
    Machine.repriceGraph.runs (frameWord (graphWord G) (vectorWord c)) (graphWord (G.reprice c h)) :=
  repriceQuery.runs ⟨G,c,h⟩

end BoundedWeights
