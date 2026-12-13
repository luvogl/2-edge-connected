module

public import Solution.Terminal.PaddedGraphEncoding
import all Solution.Terminal.PaddedGraphEncoding
import all Solution.Terminal.PaddedPorts
import all Solution.Terminal.ProfileEncoding
import all Solution.Terminal.TrimEncoding
import Solution.Machines.Conditional
import Solution.Machines.QueryFields
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Emit the trimmed capacities on the middle edges and terminal attachments. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private def selectedBlock (b : SelectedPaddedEdge) (side : Bool) : TerminalBlock b.1.1.args.T :=
  b.1.1.args.G.terminalPort b.1.1.args.T b.1.1.valid ⟨b.1.2,b.property⟩ side

private def selectedBlockIndex (b : SelectedPaddedEdge) (side : Bool) : Fin (b.1.1.args.G.orderedTerminals b.1.1.args.T).length :=
  terminalBlockIndex b.1.1.args.T (selectedBlock b side)

private def selectedProfileEntry (side : Bool) :
    WordQuery (paddedEdgeWord ∘ (Subtype.val : SelectedPaddedEdge → PaddedEdge))
      (fun b => terminalProfileWord b.1.1.args (selectedBlock b side).val) :=
  let raw := WordQuery.id (paddedEdgeWord ∘ (Subtype.val : SelectedPaddedEdge → PaddedEdge))
  let table := raw.right.right.left
  let indexQ := (selectedPortIndex side).castOutput
    (right := fun b => List.replicate (selectedBlockIndex b side).val true) fun b => by
      simp only [paddedPortIndex,b.property,dite_true,Fin.val_castSucc,selectedBlockIndex,selectedBlock]
  (indexQ.batchLookup (n := fun b => (b.1.1.args.G.orderedTerminals b.1.1.args.T).length)
    (i := fun b => selectedBlockIndex b side)
    (record := fun b i => terminalProfileWord b.1.1.args ((b.1.1.args.G.orderedTerminals b.1.1.args.T).get i))
    (table.castOutput fun b => by
      unfold profileTable
      congr 1
      let bs := b.1.1.args.G.orderedTerminals b.1.1.args.T
      have h := congrArg (List.map (terminalProfileWord b.1.1.args)) (List.ofFn_get bs)
      simpa only [List.map_ofFn,Function.comp_def,bs] using h.symm)).castOutput fun b => by
    rw [selectedBlockIndex,terminalBlockIndex_get]

private def physicalTrimmedValue : WordQuery paddedEdgeWord (fun b => ratWord (b.1.y b.2)) :=
  let raw := WordQuery.id paddedEdgeWord
  raw.left.ratAt raw.right.right.right

private def spokeValue (b : SelectedPaddedEdge) (side : Bool) (slot : Fin 2) : ℚ :=
  if slot.val < b.1.1.args.T.demand (selectedBlock b side).val
    then b.1.1.y b.1.2 / b.1.1.args.T.demand (selectedBlock b side).val else 0

private def selectedSpokeValue (side : Bool) (slot : Fin 2) :
    WordQuery (paddedEdgeWord ∘ (Subtype.val : SelectedPaddedEdge → PaddedEdge))
      (fun b => ratWord (spokeValue b side slot)) :=
  let q := selectedProfileEntry side
  let n := q.right.left
  let x := physicalTrimmedValue.reindex (Subtype.val : SelectedPaddedEdge → PaddedEdge)
  let v : WordQuery _ (fun b : SelectedPaddedEdge =>
      ratWord (b.1.1.y b.1.2 / b.1.1.args.T.demand (selectedBlock b side).val)) :=
    (x.pair n.ratNaturals).mapOutput Machine.divideRat fun b =>
      Machine.runs_divideRat _ _ (by
        exact_mod_cast (terminal_demand_pos b.1.1.args.T b.1.1.valid (selectedBlock b side)).ne')
  let index := WordQuery.const (paddedEdgeWord ∘ (Subtype.val : SelectedPaddedEdge → PaddedEdge)) (natWord slot.val)
  ((index.compareNat n).choose v (WordQuery.const _ (ratWord 0))).castOutput fun b => by
    simp only [spokeValue,decide_eq_true_eq]
    split <;> rfl

private def paddedWeightAt (b : PaddedEdge) (kind : Fin 5) : ℚ :=
  paddedGadgetPoint b.1.args.T b.1.valid b.1.y (paddedLabel b.2 kind)

private def paddedMiddleValue : WordQuery paddedEdgeWord (fun b => ratWord (paddedWeightAt b 0)) :=
  ((WordQuery.const paddedEdgeWord (ratWord 1)).subRat physicalTrimmedValue).castOutput fun b => by
    rw [paddedWeightAt,paddedPoint_central]

private def paddedSpokeValue (side : Bool) (slot : Fin 2) : WordQuery paddedEdgeWord
    (fun b => ratWord (paddedWeightAt b (paddedAttachmentIndex side slot))) :=
  let on := selectedSpokeValue side slot
  let off := WordQuery.const paddedEdgeWord (ratWord 0)
  ⟨paddedEdgeSelected.machine.chooseQuery on.machine off.machine,fun b =>
    Machine.runs_chooseQuery _ _ _ (paddedEdgeSelected.runs b)
      (fun h => by
        have hp := of_decide_eq_true h
        have he : paddedWeightAt b (paddedAttachmentIndex side slot) = spokeValue ⟨b,hp⟩ side slot := by
          unfold paddedWeightAt spokeValue selectedBlock
          rw [paddedPoint_attachment,dite_eq_left hp]
        rw [he]
        exact on.runs ⟨b,hp⟩)
      (fun h => by
        simpa only [paddedWeightAt,paddedPoint_attachment,of_decide_eq_false h,dite_false] using off.runs b)⟩

private def paddedWeights :
    WordQuery paddedEdgeWord (fun b => (List.ofFn (fun kind => ratWord (paddedWeightAt b kind))).flatten) :=
  ((((paddedMiddleValue.append (paddedSpokeValue false 0)).append (paddedSpokeValue false 1)).append
    (paddedSpokeValue true 0)).append (paddedSpokeValue true 1)).castOutput fun b => by
      simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
      rfl

set_option maxHeartbeats 850000 in
private def paddedGuideQuery :
    WordQuery PaddedInput.word (fun a => vectorWord (paddedGadgetPoint a.args.T a.valid a.y)) :=
  let raw := WordQuery.id PaddedInput.word
  let values := (gadgetPhysicalTicks.pair raw).indexed (n := fun a => a.args.G.m) (dataWord := PaddedInput.word)
    (entry := fun a e => (List.ofFn (fun i => ratWord (paddedWeightAt ⟨a,e⟩ i))).flatten) paddedWeights
  values.castOutput fun a => by
    simp only [vectorWord,List.flatMap_def,List.map_ofFn]
    rw [padded_ofFn (m := a.args.G.m) (ratWord ∘ paddedGadgetPoint a.args.T a.valid a.y),List.flatten_flatten]
    simp only [List.map_ofFn,Function.comp_def]
    rfl

def Machine.encodePaddedGuide : Machine := paddedGuideQuery.machine

end WeightedECSS
