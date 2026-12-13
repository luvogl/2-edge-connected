module

public import Solution.Terminal.PaddedPorts
import all Solution.Terminal.PaddedPorts
import all Solution.Terminal.ProfileEncoding
import all Solution.Terminal.TrimEncoding
import Solution.Machines.BatchLength
import Solution.Machines.GraphRows
import Solution.Machines.QueryFields
import Solution.Machines.UnaryArithmetic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! Emit the loopless fixed-layout terminal graph from the ordered profile table. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph

namespace WeightedECSS

private def gadgetBaseTicks : WordQuery PaddedInput.word (fun a => List.replicate (a.args.G.orderedTerminals a.args.T).length true) :=
  ((WordQuery.id PaddedInput.word).right.left).mapOutput Machine.batchUnaryLength fun a => by
    simpa only [profileTable,List.length_map] using
      Machine.runs_batchUnaryLength ((a.args.G.orderedTerminals a.args.T).map (terminalProfileWord a.args))

private def gadgetPhysicalTicks : WordQuery PaddedInput.word (fun a => List.replicate a.args.G.m true) :=
  ((WordQuery.id PaddedInput.word).left.left).mapOutput Machine.edgeCount fun a => by
    simpa only [List.append_nil] using Machine.runs_edgeCount a.args.G []

private def gadgetVertexTicks : WordQuery PaddedInput.word (fun a => List.replicate (paddedGadgetVertices a.args.T) true) :=
  let ticks := ((gadgetBaseTicks.append (WordQuery.const PaddedInput.word [true])).append gadgetPhysicalTicks).castOutput
    (right := fun a => List.replicate ((a.args.G.orderedTerminals a.args.T).length+1+a.args.G.m) true) (fun a => by
      change ((List.replicate _ true ++ List.replicate 1 true) ++ List.replicate _ true) = _
      simp only [List.replicate_append_replicate])
  ticks.mapOutput (Machine.unaryLengthAffine 2 0) fun a => by
    simpa only [List.length_replicate,Nat.mul_comm,add_zero,paddedGadgetVertices] using
      Machine.runs_unaryLengthAffine 2 0 (List.replicate ((a.args.G.orderedTerminals a.args.T).length+1+a.args.G.m) true)

private def gadgetLabelTicks : WordQuery PaddedInput.word (fun a => List.replicate (a.args.G.m*5) true) :=
  gadgetPhysicalTicks.mapOutput (Machine.unaryLengthAffine 5 0) fun a => by
    simpa only [List.length_replicate,add_zero] using Machine.runs_unaryLengthAffine 5 0 (List.replicate a.args.G.m true)

private def paddedPrivateTicks (side : Bool) : WordQuery paddedEdgeWord (fun b =>
    List.replicate (paddedPrivate b.1.args.T b.2 side).val true) :=
  let raw := WordQuery.id paddedEdgeWord
  let base := raw.right.pipe (gadgetBaseTicks.reindex Sigma.fst)
  let count := ((base.append (WordQuery.const paddedEdgeWord [true])).append raw.left).castOutput
    (right := fun b => List.replicate ((b.1.args.G.orderedTerminals b.1.args.T).length+1+b.2.val) true)
    (fun b => by
      change ((List.replicate _ true ++ List.replicate 1 true) ++ List.replicate _ true) = _
      simp only [List.replicate_append_replicate])
  count.mapOutput (Machine.unaryLengthAffine 2 (if side then 1 else 0)) fun b => by
    simpa only [List.length_replicate,Nat.mul_comm,paddedPrivate] using
      Machine.runs_unaryLengthAffine 2 (if side then 1 else 0)
        (List.replicate ((b.1.args.G.orderedTerminals b.1.args.T).length+1+b.2.val) true)

private def paddedSlotTicks (side : Bool) (start : Fin 2) : WordQuery paddedEdgeWord (fun b =>
    List.replicate (paddedSlot b.1.args.T (paddedPortIndex b.1.args.T b.1.valid b.2 side) start).val true) :=
  (paddedPortTicks side).mapOutput (Machine.unaryLengthAffine 2 start.val) fun b => by
    simpa only [List.length_replicate,Nat.mul_comm,paddedSlot] using
      Machine.runs_unaryLengthAffine 2 start.val (List.replicate (paddedPortIndex b.1.args.T b.1.valid b.2 side).val true)

private def gadgetEdgeFields (a : PaddedInput) (e : E a.args.G) (kind : Fin 5) : Word :=
  let p := paddedGadgetEnds a.args.T a.valid (paddedLabel e kind)
  natWord p.1.val ++ natWord p.2.val ++ ratWord 0

private def paddedMiddleRecord : WordQuery paddedEdgeWord (fun b => gadgetEdgeFields b.1 b.2 0) :=
  (((paddedPrivateTicks false).natValue.append (paddedPrivateTicks true).natValue).append
    (WordQuery.const paddedEdgeWord (ratWord 0))).castOutput fun a => by
      simp only [gadgetEdgeFields,paddedEnds_center]

private def paddedSpokeRecord (b : Bool) (i : Fin 2) :
    WordQuery paddedEdgeWord (fun a => gadgetEdgeFields a.1 a.2 (paddedAttachmentIndex b i)) :=
  (((paddedPrivateTicks b).natValue.append (paddedSlotTicks b i).natValue).append
    (WordQuery.const paddedEdgeWord (ratWord 0))).castOutput fun a => by
      simp only [gadgetEdgeFields,paddedEnds_attachment]

private def paddedEdgeRecords :
    WordQuery paddedEdgeWord (fun a => (List.ofFn (gadgetEdgeFields a.1 a.2)).flatten) :=
  ((((paddedMiddleRecord.append (paddedSpokeRecord false 0)).append (paddedSpokeRecord false 1)).append
    (paddedSpokeRecord true 0)).append (paddedSpokeRecord true 1)).castOutput fun a => by
    simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
    rfl

private theorem padded_ofFn {α : Type} {m : ℕ} (f : Fin (m*5) → α) :
    List.ofFn f = (List.ofFn fun e : Fin m => List.ofFn fun i : Fin 5 => f (finProdFinEquiv (e,i))).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext e
  apply congrArg List.ofFn
  funext i
  congr 1
  apply Fin.ext
  change e.val*5+i.val = i.val+5*e.val
  omega

set_option maxHeartbeats 850000 in
private def paddedGraphQuery :
    WordQuery PaddedInput.word (fun a => graphWord (paddedGadget a.args.T a.valid)) :=
  let raw := WordQuery.id PaddedInput.word
  let rows := (gadgetPhysicalTicks.pair raw).indexed (n := fun a => a.args.G.m) (dataWord := PaddedInput.word)
    (entry := fun a e => (List.ofFn (gadgetEdgeFields a e)).flatten) paddedEdgeRecords
  (((gadgetVertexTicks.append (WordQuery.const PaddedInput.word [false])).append gadgetLabelTicks.natValue).append rows).castOutput
    fun a => by
      unfold graphWord
      have h := padded_ofFn (m := a.args.G.m) (fun i =>
        natWord (paddedGadgetEnds a.args.T a.valid i).1.val ++ natWord (paddedGadgetEnds a.args.T a.valid i).2.val ++ ratWord 0)
      change _ ++ (List.ofFn fun e => (List.ofFn (gadgetEdgeFields a e)).flatten).flatten =
        _ ++ (List.ofFn (fun i => natWord (paddedGadgetEnds a.args.T a.valid i).1.val ++
          natWord (paddedGadgetEnds a.args.T a.valid i).2.val ++ ratWord 0)).flatten
      rw [h,List.flatten_flatten]
      simp only [paddedGadget,List.map_ofFn,Function.comp_def]
      rfl

def Machine.encodePaddedGadget : Machine := paddedGraphQuery.machine

end WeightedECSS
