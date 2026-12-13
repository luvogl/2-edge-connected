module

public import Solution.Terminal.PaddedErrorEncoding
public import Solution.Terminal.GadgetParity
import all Solution.Terminal.PaddedErrorEncoding
import all Solution.Terminal.PaddedGraphEncoding
import all Solution.Terminal.PaddedPorts
import all Solution.Terminal.ProfileEncoding
import Solution.Machines.FamilyEncoding
import Solution.Machines.MaskSortMachine
import Solution.Machines.Conditional
import Solution.Machines.Determinism
import Solution.Machines.QueryFields
import Solution.Machines.UnaryLookups
import Mathlib.Tactic

/-! Render the terminal-row indices read off a fixed-layout gadget shore. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private structure RowWitnessInput where
  a : PaddedInput
  S : Shore (paddedGadget a.args.T a.valid)

private def RowWitnessInput.word (b : RowWitnessInput) : Word := frameWord b.a.word (setWord b.S)

private def RowWitnessInput.active (b : RowWitnessInput) : Finset (TerminalGadgetVertex b.a.args.T) :=
  paddedActiveShore b.a.args.T b.a.valid b.S

private def RowWitnessInput.U (b : RowWitnessInput) : Finset (Shore b.a.args.G) :=
  gadgetRowBlocks b.a.args.T b.active

private def RowWitnessInput.J (b : RowWitnessInput) : Edges b.a.args.G :=
  gadgetRowLabels b.a.args.T b.active

private abbrev RowBlockIndex := (b : RowWitnessInput) × Fin (b.a.args.G.orderedTerminals b.a.args.T).length

private def rowBlockWord (p : RowBlockIndex) : Word := frameWord (List.replicate p.2.val true) p.1.word

private def rowBlockVertex (p : RowBlockIndex) : TerminalBlock p.1.a.args.T := blockAt p.1.a p.2

private def rowBlockProfile : WordQuery rowBlockWord (fun p => terminalProfileWord p.1.a.args (rowBlockVertex p)) :=
  let raw := WordQuery.id rowBlockWord
  let table := raw.right.left.right.left
  raw.left.batchLookup (n := fun p => (p.1.a.args.G.orderedTerminals p.1.a.args.T).length)
    (i := fun p => p.2) (record := fun p i => terminalProfileWord p.1.a.args (blockAt p.1.a i))
    (table.castOutput fun p => by simp [profileTable,blockAt,← List.ofFn_getElem_eq_map])

private def rowSlot (p : RowBlockIndex) (j : Fin 2) : V (paddedGadget p.1.a.args.T p.1.a.valid) :=
  paddedSlot p.1.a.args.T p.2.castSucc j

private def rowSlotOK (p : RowBlockIndex) (j : Fin 2) : Prop :=
  j.val < p.1.a.args.T.demand (rowBlockVertex p) → rowSlot p j ∈ p.1.S

private def rowSlotQuery (j : Fin 2) : WordQuery rowBlockWord (fun p => [decide (rowSlotOK p j)]) :=
  let raw := WordQuery.id rowBlockWord
  let i : WordQuery rowBlockWord (fun p => List.replicate (rowSlot p j).val true) :=
    raw.left.mapOutput (Machine.unaryLengthAffine 2 j.val) fun p => by
      simpa only [rowSlot,paddedSlot,Fin.val_castSucc,List.length_replicate,Nat.mul_comm] using
        Machine.runs_unaryLengthAffine 2 j.val (List.replicate p.2.val true)
  let used := (WordQuery.const rowBlockWord (natWord j.val)).compareNat rowBlockProfile.right.left
  (used.notBit.orBit (i.maskBit raw.right.right)).castOutput fun p => by
    congr 1
    rw [← decide_not,← Bool.decide_or]
    exact decide_eq_decide.mpr (by unfold rowSlotOK; tauto)

private theorem rowBlock_mem (p : RowBlockIndex) :
    (rowBlockVertex p).val ∈ p.1.U ↔ ∀ j : Fin 2, rowSlotOK p j := by
  have he : (rowBlockVertex p).val ∈ p.1.U ↔ rowBlockVertex p ∈ uniformSlotShore p.1.a.args.T p.1.active := by
    constructor
    · intro h
      obtain ⟨v,hv,he⟩ := mem_map.mp h
      exact (Subtype.ext he : v = rowBlockVertex p) ▸ hv
    · intro h
      exact mem_map.mpr ⟨_,h,rfl⟩
  rw [he]
  simp only [uniformSlotShore,mem_filter,mem_univ,true_and,paddedActiveShore_mem,RowWitnessInput.active]
  constructor
  · intro h j hj
    have hh := h (⟨j.val,hj⟩ : Fin (p.1.a.args.T.demand (rowBlockVertex p)))
    change paddedSlot p.1.a.args.T (terminalBlockIndex p.1.a.args.T (rowBlockVertex p)).castSucc j ∈ p.1.S at hh
    simpa only [rowSlot,rowBlockVertex,terminalBlockIndex_blockAt] using hh
  · intro h j
    let l := j.castLE (terminalSlot_bound p.1.a.args.T p.1.a.valid (rowBlockVertex p))
    have hh := h l j.isLt
    change paddedSlot p.1.a.args.T (terminalBlockIndex p.1.a.args.T (rowBlockVertex p)).castSucc l ∈ p.1.S
    simpa only [rowSlot,rowBlockVertex,terminalBlockIndex_blockAt] using hh

private def chosenBlockFlag : WordQuery rowBlockWord (fun p => [decide ((rowBlockVertex p).val ∈ p.1.U)]) :=
  ((rowSlotQuery 0).andBit (rowSlotQuery 1)).castOutput fun p => by
    congr 1
    rw [← Bool.decide_and]
    apply decide_eq_decide.mpr
    rw [rowBlock_mem]
    exact ⟨fun h j => by fin_cases j <;> first | exact h.1 | exact h.2, fun h => ⟨h 0,h 1⟩⟩

private def chosenBlock : WordQuery rowBlockWord (fun p =>
    if (rowBlockVertex p).val ∈ p.1.U then batchEntryWord (setWord (rowBlockVertex p).val) else []) :=
  (chosenBlockFlag.choose rowBlockProfile.left.frame (WordQuery.const rowBlockWord [])).castOutput
    (fun p => by simp only [decide_eq_true_eq])

private def chosenBlockMasks (b : RowWitnessInput) : List Word :=
  (((b.a.args.G.orderedTerminals b.a.args.T).filter fun v => decide (v ∈ b.U)).map setWord)

private theorem chosenBlocks_eq (b : RowWitnessInput) :
    (↑(chosenBlockMasks b) : Multiset Word) = b.U.val.map setWord := by
  have hN := ((b.a.args.G.orderedTerminals_nodup b.a.args.T).filter (fun v => decide (v ∈ b.U))).map setWord_injective
  apply (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hN) (b.U.nodup.map setWord_injective)).mpr
  intro w
  simp only [chosenBlockMasks,Multiset.mem_coe,List.mem_map,List.mem_filter,decide_eq_true_eq,
    Multiset.mem_map,Finset.mem_val]
  exact ⟨fun ⟨v,hv,he⟩ => ⟨v,hv.2,he⟩,fun ⟨v,hv,he⟩ =>
    ⟨v,⟨(b.a.args.G.orderedTerminals_mem b.a.args.T v).mpr (gadgetRowBlocks_subset b.a.args.T b.active hv),hv⟩,he⟩⟩

private def chosenBlockBatch : WordQuery RowWitnessInput.word (fun b => wordBatch (chosenBlockMasks b)) :=
  let raw := WordQuery.id RowWitnessInput.word
  let count := raw.left.pipe (gadgetBaseTicks.reindex RowWitnessInput.a)
  ((count.pair raw).indexed (n := fun b => (b.a.args.G.orderedTerminals b.a.args.T).length)
    (dataWord := RowWitnessInput.word) chosenBlock).castOutput fun b => by
    let xs := b.a.args.G.orderedTerminals b.a.args.T
    let entry (v : Shore b.a.args.G) := if v ∈ b.U then batchEntryWord (setWord v) else []
    have hOfFn : (List.ofFn fun i : Fin xs.length => entry (xs.get i)) = xs.map entry := by
      simp only [← Function.comp_def,← List.map_ofFn,List.ofFn_get]
    change (List.ofFn fun i : Fin xs.length => entry (xs.get i)).flatten = _
    rw [hOfFn,← List.flatMap_def]
    change xs.flatMap entry = wordBatch ((xs.filter (fun v => decide (v ∈ b.U))).map setWord)
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      by_cases h : v ∈ b.U <;> simp [entry,wordBatch,h,ih]

private def rowBlockFamily : WordQuery RowWitnessInput.word (fun b => familyWord b.U) :=
  let raw := WordQuery.id RowWitnessInput.word
  let width : WordQuery RowWitnessInput.word (fun b => List.replicate b.a.args.G.n true) :=
    raw.left.left.left.mapOutput Machine.takeUnaryPrefix fun b => by
      simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using
        Machine.runs_takeUnaryPrefix b.a.args.G.n _
  let sorted : WordQuery RowWitnessInput.word (fun b => wordBatch (familyMasks b.U)) :=
    (width.pair chosenBlockBatch).mapOutput Machine.sortMasks fun b => by
      have hw (w : Word) (h : w ∈ chosenBlockMasks b) : w.length = b.a.args.G.n := by
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
        exact List.length_ofFn
      have h := Machine.runs_sortMasks b.a.args.G.n (chosenBlockMasks b) hw
      rwa [maskSort_eq_sort _ _ hw,chosenBlocks_eq] at h
  sorted.mapOutput Machine.unframeFamily fun b => Machine.runs_unframeMaskFamily b.U

private abbrev RowLabelIndex := (b : RowWitnessInput) × E b.a.args.G

private def rowLabelWord (p : RowLabelIndex) : Word := frameWord (List.replicate p.2.val true) p.1.word

private def rowPaddedEdge (p : RowLabelIndex) : PaddedEdge := ⟨p.1.a,p.2⟩

private def rowEdgeQuery : WordQuery rowLabelWord (fun p => paddedEdgeWord (rowPaddedEdge p)) :=
  let raw := WordQuery.id rowLabelWord
  raw.left.pair raw.right.left

private def rowPrivateBit (side : Bool) :
    WordQuery rowLabelWord (fun p => [decide (paddedPrivate p.1.a.args.T p.2 side ∈ p.1.S)]) :=
  let i := rowEdgeQuery.pipe ((paddedPrivateTicks side).reindex rowPaddedEdge)
  i.maskBit (WordQuery.id rowLabelWord).right.right

private def rowLabelBit : WordQuery rowLabelWord (fun p => [decide (p.2 ∈ p.1.J)]) :=
  let a := rowPrivateBit false
  let b := rowPrivateBit true
  ((rowEdgeQuery.pipe (paddedEdgeSelected.reindex rowPaddedEdge)).andBit
    ((a.andBit b.notBit).orBit (a.notBit.andBit b))).castOutput fun p => by
      simp only [← decide_not,← Bool.decide_and,← Bool.decide_or]
      congr 1
      apply decide_eq_decide.mpr
      by_cases he : p.2 ∈ p.1.a.args.T.labels
      · have hh := gadget_row_split_mem p.1.a.args.T p.1.active ⟨p.2,he⟩
        simp only [RowWitnessInput.active,paddedActiveShore_mem,paddedVertex] at hh
        change _ ↔ p.2 ∈ gadgetRowLabels p.1.a.args.T (paddedActiveShore p.1.a.args.T p.1.a.valid p.1.S)
        rw [hh]
        change p.2 ∈ p.1.a.args.T.labels ∧ _ ↔ _
        tauto
      · have hh : p.2 ∉ p.1.J := fun h => he (gadgetRowLabels_subset p.1.a.args.T p.1.active h)
        change p.2 ∈ p.1.a.args.T.labels ∧ _ ↔ _
        tauto

private def rowLabels : WordQuery RowWitnessInput.word (fun b => setWord b.J) :=
  let raw := WordQuery.id RowWitnessInput.word
  let count := raw.left.pipe (gadgetPhysicalTicks.reindex RowWitnessInput.a)
  ((count.pair raw).writeMask (n := fun b => b.a.args.G.m) (dataWord := RowWitnessInput.word)
    (p := fun b (e : Fin b.a.args.G.m) => e ∈ b.J) rowLabelBit).castOutput fun b => by
    congr 1
    ext e
    simp

private def rowWitness : WordQuery RowWitnessInput.word (fun b => familyWord b.U ++ setWord b.J) :=
  rowBlockFamily.append rowLabels

end WeightedECSS
