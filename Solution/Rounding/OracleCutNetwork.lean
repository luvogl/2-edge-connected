module

public import Solution.Rounding.OracleBoxes
public import Solution.Flow.RootedCutCheck
public import Solution.Packing.InputEncoding
import Solution.Graph.ArcEncoding
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphHeader
import Solution.Machines.UnaryLookups

/-! Encode the bidirected network with capacity one on free edges and the guide capacity on links. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.OracleInput

structure CutRequest where
  input : OracleInput
  boxes_ok : input.boxes
  nonempty : 0 < input.G.n

@[expose] def edgeCapacity (a : OracleInput) (e : E a.G) : ℚ := if e ∈ a.G.free then 1 else a.guide e

lemma edgeCapacity_nonneg (a : OracleInput) (h : a.boxes) (e : E a.G) : 0 ≤ a.edgeCapacity e := by
  by_cases he : e ∈ a.G.free
  · simp [edgeCapacity,he]
  · simp only [edgeCapacity,he,ite_false]
    exact (h e (mem_sdiff.mpr ⟨mem_univ _,he⟩)).1

@[expose] def CutRequest.net (a : CutRequest) : Flow.Network where
  n := a.input.G.n
  m := a.input.G.m + a.input.G.m
  tail := fun i => (a.input.G.arcEnds (a.input.G.bidirectedArc i)).1
  head := fun i => (a.input.G.arcEnds (a.input.G.bidirectedArc i)).2
  capacity := fun i => a.input.edgeCapacity (a.input.G.bidirectedArc i).1
  nonneg := fun i => a.input.edgeCapacity_nonneg a.boxes_ok (a.input.G.bidirectedArc i).1

def CutRequest.root (a : CutRequest) : V a.input.G := ⟨0,a.nonempty⟩

@[expose] def CutRequest.networkWord (a : CutRequest) : Word := a.net.rootedCutInput a.root 2

private def netArcWord (a : OracleInput) (d : Arc a.G) : Word :=
  frameWord (List.replicate (a.G.arcEnds d).1.val true)
    (frameWord (List.replicate (a.G.arcEnds d).2.val true) (ratWord (a.edgeCapacity d.1)))

private def arcContext (a : OracleInput) : Word :=
  frameWord (wordBatch ((arcOrder a.G).map (endpointFrame a.G))) a.boxContext

private def arcFields : WordQuery word arcContext :=
  let table : WordQuery word (fun a => wordBatch ((arcOrder a.G).map (endpointFrame a.G))) :=
    ⟨Machine.arcEndpointTable,fun a => Machine.runs_arcEndpointTable a.G _⟩
  table.pair boxContextQuery

private def arcInput (x : EdgeRequest) : Word := frameWord (List.replicate x.2.val true) (arcContext x.1)

private def arcRow (flip : Bool) : WordQuery arcInput (fun x => netArcWord x.1 (x.2,flip)) :=
  let fields := WordQuery.id arcInput
  let idx := fields.left
  let table := fields.right.left
  let box := fields.right.right
  let ends : WordQuery arcInput (fun x => endpointFrame x.1.G (x.2,false)) :=
    (idx.pair table).mapOutput Machine.batchAt fun x => by
      have h := Machine.runs_batchAt ((arcOrder x.1.G).map (endpointFrame x.1.G)) x.2.val
        (by rw [List.length_map,arcOrder_length]; omega)
      rwa [arcEndpointAt_edge x.1.G x.2] at h
  let x := (idx.pair box).pipe guideAt
  let free := WordQuery.maskBit (A := EdgeRequest) (n := fun x => x.1.G.m) (i := Sigma.snd)
    (mask := fun x => x.1.G.free) idx box.left
  let capacity : WordQuery arcInput (fun x => ratWord (x.1.edgeCapacity x.2)) :=
    (free.choose (WordQuery.const arcInput (ratWord 1)) x).castOutput fun x => by
      simp only [decide_eq_true_eq,edgeCapacity]
      split <;> rfl
  by
    cases flip
    · exact ends.left.pair (ends.right.pair capacity)
    · exact ends.right.pair (ends.left.pair capacity)

private def arcTableSide (flip : Bool) : WordQuery word (fun a => wordBatch (List.ofFn fun e : E a.G => netArcWord a (e,flip))) :=
  WordQuery.indexedFramed (n := fun a : OracleInput => a.G.m) (dataWord := arcContext)
    (entry := fun a e => netArcWord a (e,flip)) (edgeSize.pair arcFields) (arcRow flip)

private def coupledArcTable : WordQuery (fun a : CutRequest => a.input.word) (fun a => a.net.table) :=
  ((arcTableSide false).append (arcTableSide true)).reindex CutRequest.input |>.castOutput fun a => by
    have h : List.ofFn a.net.forwardRow = (List.ofFn fun e : E a.input.G => netArcWord a.input (e,false)) ++
        (List.ofFn fun e : E a.input.G => netArcWord a.input (e,true)) :=
      a.input.G.ofFn_bidirectedArc (netArcWord a.input)
    simp only [Function.comp_apply,Flow.Network.table,h,wordBatch,List.flatMap_append]

def cutNetwork :
    WordQuery (fun a : CutRequest => a.input.word) CutRequest.networkWord :=
  let n : WordQuery (fun a : CutRequest => a.input.word) (fun a => List.replicate a.input.G.n true) :=
    ⟨Machine.takeUnaryPrefix,fun a => by
      simpa only [word,graphWord,List.append_assoc,List.singleton_append,List.cons_append] using
        Machine.runs_takeUnaryPrefix a.input.G.n _⟩
  let width := edgeSize.reindex CutRequest.input
  let m := (width.append width).castOutput (fun a => (List.replicate_add a.input.G.m a.input.G.m true).symm)
  n.pair (m.pair ((WordQuery.const _ []).pair ((WordQuery.const _ (ratWord 2)).pair coupledArcTable)))

end BoundedWeights.OracleInput
