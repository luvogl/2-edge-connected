module

public import Solution.Terminal.PaddedGuideEncoding
public import Solution.Terminal.PaddedMixture
public import Solution.Terminal.RecordTable
import all Solution.Terminal.PaddedGuideEncoding
import all Solution.Terminal.PaddedGraphEncoding
import all Solution.Terminal.PaddedPorts
import all Solution.Terminal.Records
import Solution.Machines.BatchLength
import Solution.Machines.Conditional
import Solution.Machines.CountedWords
import Solution.Machines.QueryFields
import Solution.Machines.RecordProducts
import Solution.Machines.UnaryLookups
import Mathlib.Tactic

/-! Decode the active attachments of each output matching in physical label order. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private structure PaddedMatchInput where
  a : PaddedInput
  H : Edges (paddedGadget a.args.T a.valid)

private def PaddedMatchInput.word (s : PaddedMatchInput) : Word := frameWord s.a.word (setWord s.H)

private def PaddedMatchInput.project (s : PaddedMatchInput) : Edges s.a.args.G :=
  paddedProject s.a.args.T s.a.valid s.H

private abbrev ProjectIndex := (s : PaddedMatchInput) × E s.a.args.G

private def projectIndexWord (b : ProjectIndex) : Word :=
  frameWord (List.replicate b.2.val true) b.1.word

private def paddedProjectEdge (b : ProjectIndex) : PaddedEdge := ⟨b.1.a,b.2⟩

private def projectEdgeQuery : WordQuery projectIndexWord (fun b => paddedEdgeWord (paddedProjectEdge b)) :=
  let raw := WordQuery.id projectIndexWord
  raw.left.pair raw.right.left

private def projectHasAttachment (b : ProjectIndex) (side : Bool) (slot : Fin 2) : Prop :=
  paddedLabel b.2 (paddedAttachmentIndex side slot) ∈ b.1.H

private def purchasedSpoke (side : Bool) (slot : Fin 2) :
    WordQuery projectIndexWord (fun b => [decide (projectHasAttachment b side slot)]) :=
  let raw := WordQuery.id projectIndexWord
  let k := (paddedAttachmentIndex side slot).val
  let i : WordQuery projectIndexWord (fun b => List.replicate (paddedLabel b.2 (paddedAttachmentIndex side slot)).val true) :=
    raw.left.mapOutput (Machine.unaryLengthAffine 5 k) fun b => by
      change (Machine.unaryLengthAffine 5 k).runs (List.replicate b.2.val true)
        (List.replicate (k+5*b.2.val) true)
      simpa only [List.length_replicate,Nat.mul_comm,Nat.add_comm] using Machine.runs_unaryLengthAffine 5 k (List.replicate b.2.val true)
  (i.maskBit raw.right.right).castOutput fun b => by
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private abbrev SelectedProject := {b : ProjectIndex // b.2 ∈ b.1.a.args.T.labels}

private def selectedProjectEdge (b : SelectedProject) : SelectedPaddedEdge := ⟨paddedProjectEdge b.val,b.property⟩

private def selectedProjectWord (b : SelectedProject) : Word := projectIndexWord b.val

private def projectBlock (b : SelectedProject) (side : Bool) : TerminalBlock b.1.1.a.args.T :=
  selectedBlock (selectedProjectEdge b) side

private def projectedSpoke (side : Bool) (slot : Fin 2) :
    WordQuery selectedProjectWord (fun b =>
      [decide (slot.val < b.1.1.a.args.T.demand (projectBlock b side).val ∧ projectHasAttachment b.1 side slot)]) :=
  let row := ((projectEdgeQuery.reindex (Subtype.val : SelectedProject → ProjectIndex)).pipe
    ((selectedProfileEntry side).reindex selectedProjectEdge)).right.left
  let index := WordQuery.const selectedProjectWord (natWord slot.val)
  ((index.compareNat row).andBit ((purchasedSpoke side slot).reindex Subtype.val)).castOutput fun b => by
    rfl

private def projSide (b : SelectedProject) (side : Bool) : Prop :=
  attachmentUsed b.1.1.a.args.T b.1.1.a.valid (paddedActiveMatching b.1.1.a.args.T b.1.1.a.valid b.1.1.H)
    (⟨b.1.2,b.property⟩,side)

private theorem projected_side_iff (b : SelectedProject) (side : Bool) :
    projSide b side ↔
      ¬ (∀ j : Fin 2, ¬ (j.val < b.1.1.a.args.T.demand (projectBlock b side).val ∧
        projectHasAttachment b.1 side j)) := by
  constructor
  · rintro ⟨i,hi⟩ h
    let j := i.castLE (terminalSlot_bound b.1.1.a.args.T b.1.1.a.valid (projectBlock b side))
    have hh := mem_preimage.mp hi
    exact h j ⟨i.isLt,hh⟩
  · intro hn
    by_contra hb
    apply hn
    intro j hj
    refine hb ⟨⟨j.val,hj.1⟩,mem_preimage.mpr ?_⟩
    exact hj.2

private def projectSideBit (side : Bool) :
    WordQuery selectedProjectWord (fun b => [decide (projSide b side)]) :=
  ((projectedSpoke side 0).orBit (projectedSpoke side 1)).castOutput fun b => by
    congr 1
    rw [← Bool.decide_or]
    apply decide_eq_decide.mpr
    rw [projected_side_iff]
    constructor
    · rintro (h | h) hh
      · exact hh 0 h
      · exact hh 1 h
    · intro h
      by_contra hh
      apply h
      intro j hj
      apply hh
      fin_cases j
      · exact Or.inl hj
      · exact Or.inr hj

private def selectedProjectBit :
    WordQuery selectedProjectWord (fun b => [decide (b.1.2 ∈ b.1.1.project)]) :=
  ((projectSideBit false).andBit (projectSideBit true)).castOutput fun b => by
    congr 1
    rw [← Bool.decide_and]
    apply decide_eq_decide.mpr
    exact (gadget_project_mem b.1.1.a.args.T b.1.1.a.valid
      (paddedActiveMatching b.1.1.a.args.T b.1.1.a.valid b.1.1.H) ⟨b.1.2,b.property⟩).symm

private def projectBit : WordQuery projectIndexWord (fun b => [decide (b.2 ∈ b.1.project)]) :=
  let test := projectEdgeQuery.pipe (paddedEdgeSelected.reindex paddedProjectEdge)
  let off := WordQuery.const projectIndexWord [false]
  ⟨test.machine.chooseQuery selectedProjectBit.machine off.machine,fun b =>
    Machine.runs_chooseQuery _ _ _ (test.runs b)
      (fun h => selectedProjectBit.runs ⟨b,of_decide_eq_true h⟩)
      (fun h => by
        have hno : b.2 ∉ b.1.project := fun he => of_decide_eq_false h
          (gadget_project_subset b.1.a.args.T b.1.a.valid _ he)
        rw [decide_eq_false hno]
        exact off.runs b)⟩

set_option maxHeartbeats 850000 in
private def projectMask : WordQuery PaddedMatchInput.word (fun s => setWord s.project) :=
  let raw := WordQuery.id PaddedMatchInput.word
  let count := raw.left.pipe (gadgetPhysicalTicks.reindex PaddedMatchInput.a)
  ((count.pair raw).writeMask (n := fun s => s.a.args.G.m) (dataWord := PaddedMatchInput.word)
    (p := fun s (e : Fin s.a.args.G.m) => e ∈ s.project) projectBit).castOutput fun s => by
    congr 1
    ext e
    simp

private def dropPaddedMixItem : Machine :=
  Machine.dropCountedPrefix.compose Machine.dropRatWord

private theorem runs_dropPaddedMixItem (a : PaddedInput) (p : Edges (paddedGadget a.args.T a.valid) × ℚ) (tail : Word) :
    dropPaddedMixItem.runs (frameWord (List.replicate (a.args.G.m*5) true)
      ((setWord p.1 ++ ratWord p.2) ++ tail)) tail := by
  have hh := Machine.runs_dropCountedPrefix (setWord p.1) (ratWord p.2 ++ tail)
  simp only [setWord,List.length_ofFn,paddedGadget] at hh
  simpa only [dropPaddedMixItem,List.append_assoc,setWord] using Machine.runs_compose _ _ _ _ _ hh
    (Machine.runs_dropRatWord p.2 tail)

private def paddedMixItem {a : PaddedInput} (p : Edges (paddedGadget a.args.T a.valid) × ℚ) : Word :=
  setWord p.1 ++ ratWord p.2

private abbrev PaddedMixInput := (a : PaddedInput) × Mix (Edges (paddedGadget a.args.T a.valid))

private def paddedMixWord (p : PaddedMixInput) : Word := frameWord p.1.word (mixWord setWord p.2)

private def paddedMixTable : WordQuery paddedMixWord (fun p => wordBatch (p.2.map paddedMixItem)) :=
  let raw := WordQuery.id paddedMixWord
  let width := raw.left.pipe (gadgetLabelTicks.reindex Sigma.fst)
  ((width.pair raw.right).mapOutput (Machine.frameRecordTable dropPaddedMixItem) (output := fun p =>
      frameWord [] (wordBatch (p.2.map paddedMixItem))) (fun p => by
    let rows := p.2.map paddedMixItem
    have hLength : rows.length ≤ rows.flatten.length := by
      rw [List.flatten_eq_flatMap,List.flatMap_map]
      simp only [rows,List.length_map,Function.comp_def,id_eq]
      exact list_length_le_flatMap p.2 paddedMixItem (fun b _ => by simp [paddedMixItem,ratWord,natWord])
    have hDrop (w : Word) (hw : w ∈ rows) (tail : Word) : dropPaddedMixItem.runs
        (frameWord (List.replicate (p.1.args.G.m*5) true) (w++tail)) tail := by
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hw
      exact runs_dropPaddedMixItem p.1 b tail
    have hRun := Machine.runs_frameRecordTable dropPaddedMixItem (List.replicate (p.1.args.G.m*5) true) rows []
      (by simpa only [List.append_nil] using hLength) hDrop
    simpa only [rows,paddedMixItem,mixWord,listWord,List.length_map,List.append_nil,List.flatten_eq_flatMap,List.flatMap_map,
      Function.comp_def,id_eq] using hRun)).right

private abbrev PaddedProjectItem := (a : PaddedInput) × (Edges (paddedGadget a.args.T a.valid) × ℚ)

private def paddedProjectItemWord (b : PaddedProjectItem) : Word := frameWord (paddedMixItem b.2) b.1.word

private def paddedProjectItem : WordQuery paddedProjectItemWord
    (fun b => setWord (paddedProject b.1.args.T b.1.valid b.2.1) ++ ratWord b.2.2) :=
  let raw := WordQuery.id paddedProjectItemWord
  let width := raw.right.pipe (gadgetLabelTicks.reindex Sigma.fst)
  let split : WordQuery paddedProjectItemWord (fun b => frameWord (setWord b.2.1) (ratWord b.2.2)) :=
    (width.pair raw.left).mapOutput Machine.frameCountedPrefix fun b => by
      simpa only [paddedMixItem,setWord,List.length_ofFn,paddedGadget,Function.comp_def] using
        Machine.runs_frameCountedPrefix (setWord b.2.1) (ratWord b.2.2)
  ((raw.right.pair split.left).pipe (projectMask.reindex fun b : PaddedProjectItem => ⟨b.1,b.2.1⟩)).append split.right

private def paddedProjectMixQuery : WordQuery paddedMixWord
    (fun b => mixWord setWord (paddedProjectMix b.1.args.T b.1.valid b.2)) :=
  let raw := WordQuery.id paddedMixWord
  let count := paddedMixTable.mapOutput Machine.batchLength (fun b => by
    simpa only [List.length_map] using Machine.runs_batchLength (b.2.map paddedMixItem))
  let rendered := (raw.left.pair paddedMixTable).mapOutput (Machine.mapSharedRecords paddedProjectItem.machine)
    (fun b => Machine.runs_mapSharedRecords paddedProjectItem.machine b.1.word b.2 paddedMixItem
      (fun p => setWord (paddedProject b.1.args.T b.1.valid p.1) ++ ratWord p.2) (fun p _ => paddedProjectItem.runs ⟨b.1,p⟩))
  (count.append rendered).castOutput fun b => by
    simp only [mixWord,listWord,paddedProjectMix,List.length_map,List.flatMap_map,Function.comp_def]

def Machine.projectPaddedMixture : Machine := paddedProjectMixQuery.machine

end WeightedECSS
