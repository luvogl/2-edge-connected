module

public import Solution.Banks.BankLeaders
public import Solution.Banks.TerminalChoices
import all Solution.Banks.BankLeaders
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Graph.DegreeEncoding
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.QueryFields
import Mathlib.Tactic

/-! Record the alternate label and terminal signs for each bank representative. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def Data.mates (a : Data) (e : E a.input.G) : Edges a.input.G :=
  univ.filter fun f => pairFilter a e f

private theorem Data.mates_nonempty (a : Data) {e : E a.input.G} (he : e ∈ a.options) :
    (a.mates e).Nonempty := by
  obtain ⟨f,hf⟩ := (mem_filter.mp he).2
  exact ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩

private def Data.mate (a : Data) (e : E a.input.G) (he : e ∈ a.options) : E a.input.G :=
  (a.mates e).min' (a.mates_nonempty he)

private theorem Data.mate_ok (a : Data) (e : E a.input.G) (he : e ∈ a.options) :
    pairFilter a e (a.mate e he) :=
  (mem_filter.mp (min'_mem _ _)).2

private def mateMask : WordQuery edgeWord (fun a => setWord (a.1.mates a.2)) :=
  let raw := WordQuery.id edgeWord
  let m := raw.right.pipe (dataLabelTicks.reindex Sigma.fst)
  (m.pair raw).writeMask (n := fun a => a.1.input.G.m) (dataWord := edgeWord)
    (p := fun a (f : E a.1.input.G) => pairFilter a.1 a.2 f) pairFilterQuery

private abbrev OptionIndex := {p : EdgeIndex // p.2 ∈ p.1.options}
private def optionWord (p : OptionIndex) : Word := edgeWord p.val

private def mateTicks : WordQuery optionWord
    (fun p => List.replicate (p.1.1.mate p.1.2 p.property).val true) :=
  (mateMask.reindex (Subtype.val : OptionIndex → EdgeIndex)).mapOutput Machine.minimumMaskIndex
    (fun p => Machine.runs_minimumMaskIndex _ (p.1.1.mates_nonempty p.property))

private abbrev TerminalScanIndex := (a : EdgeIndex) × V a.1.input.G

private def terminalScanWord (a : TerminalScanIndex) : Word :=
  frameWord (List.replicate a.2.val true) (edgeWord a.1)

private def sideTerminalBit (side : Bool) : WordQuery terminalScanWord
    (fun a => [decide (a.2 ∈ a.1.1.input.G.bankTerminalMask a.1.1.input.F
      (a.1.1.input.G.bankEndpoint a.1.1.input.F a.1.2 side))]) :=
  let raw := WordQuery.id terminalScanWord
  let G := raw.right.right.left.left
  let F := raw.right.right.left.right.right.right.left
  let deg := (raw.left.pair (G.pair F)).mapOutput Machine.degreeAtMostOne
    (fun a => Machine.runs_degreeAtMostOne a.1.1.input.G a.1.1.input.F a.2)
  let own := raw.right.pipe ((endpointBlock side).reindex Sigma.fst)
  (((raw.left.maskBit own).andBit deg)).castOutput fun a => by
    congr 1
    rw [← Bool.decide_and]
    exact decide_eq_decide.mpr (by simp only [bankTerminalMask,mem_filter])

private def sideTerminalMask (side : Bool) : WordQuery edgeWord
    (fun a => setWord (a.1.input.G.bankTerminalMask a.1.input.F (a.1.input.G.bankEndpoint a.1.input.F a.2 side))) :=
  let raw := WordQuery.id edgeWord
  let n := raw.right.left.pipe (vertices.reindex fun a : EdgeIndex => a.1.input)
  ((n.pair raw).writeMask (n := fun a => a.1.input.G.n) (dataWord := edgeWord)
    (p := fun a (v : V a.1.input.G) => v ∈ a.1.input.G.bankTerminalMask a.1.input.F
      (a.1.input.G.bankEndpoint a.1.input.F a.2 side)) (sideTerminalBit side)).castOutput fun a => by
    congr 1
    ext v
    simp

private def terminalMaskAt (p : EdgeIndex) (side : Bool) : Shore p.1.input.G :=
  p.1.input.G.bankTerminalMask p.1.input.F (p.1.input.G.bankEndpoint p.1.input.F p.2 side)

private theorem endpoint_is_terminal (p : OptionIndex) (side : Bool) :
    (p.1.1.input.G.arcEnds (p.1.2,side)).1 ∈ terminalMaskAt p.val side := by
  let a := p.1.1
  let e := p.1.2
  let G := a.input.G
  let F := a.input.F
  let D := G.bankEndpoint F e side
  have he := a.mate_ok e p.property
  have hD : D ∈ G.components F := (G.mem_components_iff _ _).mpr ⟨_,rfl⟩
  have hd : e ∈ G.cut univ D := (G.bankEndpoint_cut_iff hD (a.between e he.1)).mpr (by
    cases side <;> simp [D])
  have h : (G.arcEnds (e,side)).1 ∈ D := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have heq : G.insideBankEnd D e = (G.arcEnds (e,side)).1 := by
    cases side
    · change (G.ends e).1 ∈ D at h
      simp only [Graph.arcEnds,Bool.false_eq_true,ite_false,insideBankEnd,ite_eq_left h]
    · have hnot : (G.ends e).1 ∉ D := by
        intro h'
        have hh := ((G.mem_cut_iff _ _ _).mp hd).2
        exact hh (iff_of_true h' h)
      simp only [Graph.arcEnds,ite_true,Prod.fst_swap,insideBankEnd,ite_eq_right hnot]
  have hdeg := (G.opposite_choice_positions hD hd he.2.2).1
  rw [heq] at hdeg
  exact mem_filter.mpr ⟨h,hdeg⟩

private def terminalMin (p : OptionIndex) (side : Bool) : V p.1.1.input.G :=
  (terminalMaskAt p.val side).min' ⟨_,endpoint_is_terminal p side⟩

private def terminalMinTicks (side : Bool) :
    WordQuery optionWord (fun p => List.replicate (terminalMin p side).val true) :=
  ((sideTerminalMask side).reindex (Subtype.val : OptionIndex → EdgeIndex)).mapOutput Machine.minimumMaskIndex
    (fun p => Machine.runs_minimumMaskIndex _ ⟨_,endpoint_is_terminal p side⟩)

private def sideSign (p : EdgeIndex) (side : Bool) : Bool :=
  decide (∀ v ∈ terminalMaskAt p side, (p.1.input.G.arcEnds (p.2,side)).1 ≤ v)

private theorem side_sign_eq (p : OptionIndex) (side : Bool) :
    sideSign p.val side = decide ((p.1.1.input.G.arcEnds (p.1.2,side)).1 = terminalMin p side) := by
  unfold sideSign terminalMin
  apply decide_eq_decide.mpr
  constructor
  · intro h
    exact le_antisymm (h _ (min'_mem _ _)) (min'_le _ _ (endpoint_is_terminal p side))
  · intro h v hv
    rw [h]
    exact min'_le _ _ hv

private def optionSideBit (side : Bool) : WordQuery optionWord (fun p => [sideSign p.val side]) :=
  (((endpointTicks side).reindex (Subtype.val : OptionIndex → EdgeIndex)).natValue.eqNat (terminalMinTicks side).natValue).castOutput
    (fun p => by simp only [Fin.val_inj,side_sign_eq p side])

private def optionRecord (p : OptionIndex) : Word :=
  frameWord [sideSign p.val false] (frameWord [sideSign p.val true] (List.replicate (p.1.1.mate p.1.2 p.property).val true))

private def optionRecordQuery : WordQuery optionWord optionRecord :=
  (optionSideBit false).pair ((optionSideBit true).pair mateTicks)

private def optionIndexWire (p : LabelIndex) : Word :=
  if h : p.2 ∈ p.1.options then optionRecord ⟨p,h⟩ else []

private def optionIndexQuery : WordQuery labelIndexWord optionIndexWire :=
  let raw := WordQuery.id labelIndexWord
  let test := raw.left.maskBit raw.right.right
  let selected := (labelEdgeQuery.reindex (fun p : OptionIndex => p.val)).pipe optionRecordQuery
  ⟨test.machine.chooseQuery selected.machine (Machine.constantWord []),fun p =>
    Machine.runs_chooseQuery _ _ _ (test.runs p)
      (fun h => by
        have hp := of_decide_eq_true h
        simpa only [optionIndexWire,hp,dite_true,Function.comp_def] using selected.runs ⟨p,hp⟩)
      (fun h => by
        have hp := of_decide_eq_false h
        simpa only [optionIndexWire,hp,dite_false] using Machine.runs_constantWord (labelIndexWord p) [])⟩

private def optionsTable (a : Data) : Word := wordBatch (List.ofFn fun e => optionIndexWire ⟨a,e⟩)

private def optionsTableQuery : WordQuery Data.labelWord optionsTable :=
  let raw := WordQuery.id Data.labelWord
  let m := raw.left.pipe dataLabelTicks
  (m.pair raw).indexedFramed (n := fun a => a.input.G.m) (dataWord := Data.labelWord)
    (entry := fun a e => optionIndexWire ⟨a,e⟩) optionIndexQuery

end WeightedECSS.Bank
