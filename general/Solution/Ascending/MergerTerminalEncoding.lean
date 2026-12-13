module

public import Solution.Terminal.TerminalOrder
public import Solution.Terminal.Indices
import all Solution.Ascending.MergerTables
import all Solution.Ascending.MergerSelectors
import all Solution.Terminal.PenaltyReplayMachine
import all Solution.Terminal.ReplayFields
import all Solution.Terminal.BandReplayEncoding
import Solution.Terminal.PenaltyPackets
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.RecordProducts
import Solution.Machines.Conditional
import Solution.Machines.Composition
import Mathlib.Tactic

/-! Serialize the terminal index from the candidate shores and their reconstituted penalties. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

open TerminalReplay

private def mergerTerminal (x : WireInput) : Terminal x.c.G := (x.c.a.exists_terminalAt x.c.ready x.c.C).choose

private theorem mergerTerminal_spec (x : WireInput) : x.c.a.terminalAt x.c.t x.c.i x.c.C (mergerTerminal x) :=
  (x.c.a.exists_terminalAt x.c.ready x.c.C).choose_spec

private def TerminalContext (x : WireInput) : Word := frameWord x.working (setWord (mergerTerminal x).labels)

private abbrev BlockInput := (x : WireInput) × {S : Shore x.c.G // S ∈ (mergerTerminal x).blocks}

private def blockWord (b : BlockInput) : Word := frameWord (setWord b.2.val) (TerminalContext b.1)

private def blockGraph : WordQuery blockWord (fun b => graphWord b.1.c.G) :=
  (WordQuery.id blockWord).right.left.pipe (mergerGraph.reindex fun b : BlockInput => b.1)

private def blockEntry : WordQuery blockWord (fun b => setWord b.1.c.A) :=
  (WordQuery.id blockWord).right.left.pipe (mergerEntry.reindex fun b : BlockInput => b.1)

private def blockRest : WordQuery blockWord (fun b => setWord (b.1.c.a.rest b.1.c.i)) :=
  ((WordQuery.id blockWord).right.left.pipe (mergerBand.reindex fun b : BlockInput => b.1)).left

private def blockReserve : WordQuery blockWord (fun b => setWord (b.1.c.a.reserve b.1.c.i b.1.c.A)) :=
  (WordQuery.id blockWord).right.left.right.right.left

private def blockCut : WordQuery blockWord (fun b => setWord (b.1.c.G.cut b.1.c.A b.2.val)) :=
  blockGraph.cutMask (G := fun b : BlockInput => b.1.c.G) blockEntry (WordQuery.id blockWord).left

private def isolatedRecord : WordQuery blockWord (fun b => setWord b.2.val ++ (natWord 2 ++
    penaltyWord (⟨(b.1.c.G.cut (b.1.c.a.rest b.1.c.i \ (mergerTerminal b.1).labels) b.2.val).sort,[]⟩ : Penalty b.1.c.G))) :=
  let raw := WordQuery.id blockWord
  let rest := blockRest.diffMask raw.right.right
  let cut := blockGraph.cutMask (G := fun b : BlockInput => b.1.c.G) rest raw.left
  let extra := cut.maskPenalty (G := fun b : BlockInput => b.1.c.G) (noCuts blockWord (G := fun b : BlockInput => b.1.c.G))
  raw.left.append ((WordQuery.const blockWord (natWord 2)).append
    (extra.mapOutput Machine.finishPenalty (fun b => Machine.runs_finishPenalty _)))

private abbrev LeafInput := {b : BlockInput // b.1.c.G.cut b.1.c.A b.2.val ≠ ∅}

private def leafLabel (b : LeafInput) : E b.val.1.c.G :=
  (b.val.1.c.G.cut b.val.1.c.A b.val.2.val).min' (nonempty_iff_ne_empty.mpr b.property)

private def LeafInput.replayInput (b : LeafInput) : Input :=
  ⟨b.val.1.c.G,b.val.1.c.a,b.val.1.guide,b.val.1.realGuide,b.val.1.c.t,b.val.1.c.i,b.val.2.val,(leafLabel b),b.val.1.c.ready.1⟩

private def leafQuery : WordQuery (blockWord ∘ (Subtype.val : LeafInput → BlockInput)) (fun b => penaltyPacket
    (b.val.1.c.a.replay b.val.1.c.t b.val.2.val (leafLabel b) b.val.1.c.i)) :=
  let input := blockWord ∘ (Subtype.val : LeafInput → BlockInput)
  let raw := WordQuery.id input
  let working := raw.right.left
  let index := working.pipe (mergerIndex.reindex fun b : LeafInput => b.val.1)
  let bands := working.pipe (mergerHierarchy.reindex fun b : LeafInput => b.val.1)
  let history : WordQuery input (fun b => b.val.1.c.a.traceFields b.val.1.c.t b.val.1.c.i) := working.left.right.right
  let table := history.traceTable (G := fun b : LeafInput => b.val.1.c.G) (a := fun b => b.val.1.c.a) (t := fun b => b.val.1.c.t) (i := fun b => b.val.1.c.i)
  let label := (blockCut.reindex (Subtype.val : LeafInput → BlockInput)).mapOutput Machine.minimumMaskIndex (fun b =>
    Machine.runs_minimumMaskIndex _ (nonempty_iff_ne_empty.mpr b.property))
  let graph := blockGraph.reindex (Subtype.val : LeafInput → BlockInput)
  let guide := working.pipe (mergerGuide.reindex fun b : LeafInput => b.val.1)
  let packet := graph.pair (guide.pair (index.pair (bands.pair (table.pair (history.left.pair (raw.left.pair label))))))
  packet.pipe (replayQuery.reindex LeafInput.replayInput)

private def leafFullPenalty : WordQuery (blockWord ∘ (Subtype.val : LeafInput → BlockInput))
    (fun b => penaltyWord ((mergerTerminal b.val.1).penalty b.val.2.val)) :=
  let input := blockWord ∘ (Subtype.val : LeafInput → BlockInput)
  let raw := WordQuery.id input
  let fromBlock : LeafInput → BlockInput := Subtype.val
  let suffix := ((blockReserve.reindex fromBlock).unionMask (blockRest.reindex fromBlock)).diffMask raw.right.right
  let extra := (blockGraph.reindex fromBlock).cutMask (G := fun b : LeafInput => b.val.1.c.G) suffix raw.left
  let add := (WordQuery.const input [true]).pair (extra.maskPenalty (G := fun b : LeafInput => b.val.1.c.G)
    (noCuts input (G := fun b : LeafInput => b.val.1.c.G)))
  let joined : WordQuery input (fun b => penaltyPacket ((mergerTerminal b.val.1).penalty b.val.2.val)) :=
    (leafQuery.pair add).mapOutput Machine.applyPenaltyAction fun b => by
      let x := b.val.1
      let S := b.val.2.val
      have ht := (mergerTerminal_spec x).2.2.2 S b.val.2.property
      rw [ite_eq_right b.property] at ht
      obtain ⟨_,v,_,_,hv,P,hP,_,hEq⟩ := ht
      obtain ⟨f,hf⟩ := card_eq_one.mp (mem_filter.mp hv).2
      have hLabel : f = (leafLabel b) := by
        have hmem := min'_mem (x.c.G.cut x.c.A S) (nonempty_iff_ne_empty.mpr b.property)
        exact (mem_singleton.mp (hf ▸ hmem)).symm
      have hp := x.c.a.replay_eq x.c.ready.1 x.c.ready.2.2.2.1 x.c.ready.2.2.2.2.1 (hLabel ▸ hf) hP
      let delta : Penalty x.c.G := ⟨(x.c.G.cut ((x.c.a.reserve x.c.i x.c.A ∪ x.c.a.rest x.c.i) \ (mergerTerminal x).labels) S).sort,[]⟩
      have hr := Machine.runs_applyPenaltyAction (x.c.a.replay x.c.t S (leafLabel b) x.c.i) ⟨true,delta⟩
      have he : (⟨true,delta⟩ : Action x.c.G).apply (x.c.a.replay x.c.t S (leafLabel b) x.c.i) = (mergerTerminal x).penalty S := by
        rw [hp,hEq]
        rfl
      rw [he] at hr
      exact hr
  joined.mapOutput Machine.finishPenalty (fun b => Machine.runs_finishPenalty ((mergerTerminal b.val.1).penalty b.val.2.val))

private def leafRecord : WordQuery (blockWord ∘ (Subtype.val : LeafInput → BlockInput))
    (fun b => b.val.1.c.G.terminalRecord (mergerTerminal b.val.1) b.val.2.val) :=
  let input := blockWord ∘ (Subtype.val : LeafInput → BlockInput)
  ((WordQuery.id input).left.append ((WordQuery.const input (natWord 1)).append leafFullPenalty)).castOutput fun b => by
    have ht := (mergerTerminal_spec b.val.1).2.2.2 _ b.val.2.property
    rw [ite_eq_right b.property] at ht
    simp only [Graph.terminalRecord,ht.1,penaltyWord]

private def recordQuery : WordQuery blockWord (fun b => b.1.c.G.terminalRecord (mergerTerminal b.1) b.2.val) :=
  ⟨blockCut.maskClear.machine.chooseQuery isolatedRecord.machine leafRecord.machine,fun b => by
    apply Machine.runs_chooseQuery _ _ _ (blockCut.maskClear.runs b)
    · intro yes
      have he : b.1.c.G.cut b.1.c.A b.2.val = ∅ := of_decide_eq_true yes
      have ht := (mergerTerminal_spec b.1).2.2.2 _ b.2.property
      rw [ite_eq_left he] at ht
      simpa only [Graph.terminalRecord,ht.1,ht.2,penaltyWord] using isolatedRecord.runs b
    · intro no
      have he : b.1.c.G.cut b.1.c.A b.2.val ≠ ∅ := of_decide_eq_false no
      exact leafRecord.runs ⟨b,he⟩⟩

private def terminalRows : WordQuery WireInput.working (fun x => ((x.c.G.orderedTerminals (mergerTerminal x)).map
    (x.c.G.terminalRecord (mergerTerminal x))).flatten) :=
  let vertices := mergerGraph.vertexTicks (G := fun x : WireInput => x.c.G)
  let blocks := mergerBlocks.castOutput (right := fun x => familyWord (mergerTerminal x).blocks)
    (fun x => congrArg familyWord (mergerTerminal_spec x).1.symm)
  let ordered := (vertices.pair blocks).mapOutput Machine.frameFamily (fun x => Machine.runs_frameMaskFamily x.c.n_pos (mergerTerminal x).blocks)
  let labels : WordQuery WireInput.working (fun x => setWord (mergerTerminal x).labels) :=
    mergerCandidates.castOutput (fun x => congrArg setWord (mergerTerminal_spec x).2.1.symm)
  let data := (WordQuery.id WireInput.working).pair labels
  (data.pair ordered).mapOutput (Machine.mapSharedRecords recordQuery.machine) fun x => by
    let T := mergerTerminal x
    let xs := (x.c.G.orderedTerminals T).attach
    let read (v : { B // B ∈ x.c.G.orderedTerminals T }) : {S // S ∈ T.blocks} := ⟨v.val,(x.c.G.orderedTerminals_mem T v.val).mp v.property⟩
    have he : xs.map (fun v => setWord (read v).val) = familyMasks T.blocks := by
      change ((x.c.G.orderedTerminals T).attach.map fun v => setWord v.val) = _
      rw [List.attach_map_val,x.c.G.orderedTerminals_words]
    have hr := Machine.runs_mapSharedRecords recordQuery.machine (TerminalContext x) xs (fun v => setWord (read v).val)
      (fun v => x.c.G.terminalRecord T (read v).val) (fun v _ => recordQuery.runs ⟨x,read v⟩)
    rw [he] at hr
    simpa only [xs,List.flatMap_def,read,List.attach_map_val,TerminalContext,T] using hr

private def terminalWordQuery : WordQuery WireInput.working (fun x => x.c.G.terminalWord (mergerTerminal x)) :=
  let blocks := mergerBlocks.castOutput (right := fun x => familyWord (mergerTerminal x).blocks)
    (fun x => congrArg familyWord (mergerTerminal_spec x).1.symm)
  let count := blocks.mapOutput Machine.readNatWord (fun x => by rw [familyWord_eq]; exact Machine.runs_readNatWord _ _)
  let labels : WordQuery WireInput.working (fun x => setWord (mergerTerminal x).labels) :=
    mergerCandidates.castOutput (fun x => congrArg setWord (mergerTerminal_spec x).2.1.symm)
  (labels.append (count.append terminalRows)).castOutput fun x => by
    rw [x.c.G.terminalWord_ordered,x.c.G.orderedTerminals_length]

end WeightedECSS.Graph.Climb.Merger
