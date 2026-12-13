module

public import Solution.Rounding.OddRowPacket
import Solution.Terminal.PenaltyEncoding
import Solution.Machines.FamilyMembership
import Solution.Machines.ComponentMasks
import Solution.Graph.QueryOperations
import Solution.Ascending.EligibilityEncoding
import Solution.Optimization.RationalQueries
import Solution.Machines.RecordProducts
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.BinaryFields
import Mathlib.Tactic

/-! Evaluate the linear part of an odd-row penalty at each unit vector.
The constant penalty term cancels against the value at zero. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Rounding.OddRowPacket
open Graph

private abbrev Axis := (a : OddRowPacket) × E a.G
private def axisWord (r : Axis) : Word := frameWord (List.replicate r.2.val true) r.1.parsed

private def unitQuery : WordQuery axisWord (fun r => vectorWord (r.1.G.unitMask {r.2})) :=
  let raw := WordQuery.id axisWord
  let G := raw.right.left
  let m := G.edgeTicks (G := fun r => r.1.G)
  let singleton := (raw.left.pair (m.pair G)).mapOutput Machine.singletonMask
    (fun r => Machine.runs_singletonMask r.2 (graphWord r.1.G))
  singleton.maskIndicator

private def zeroQuery : WordQuery axisWord (fun r => vectorWord (0 : Guide r.1.G)) :=
  let raw := WordQuery.id axisWord
  let m := raw.right.left.edgeTicks (G := fun r => r.1.G)
  let full := m.univMask
  (full.diffMask full).maskIndicator.castOutput fun r => by
    apply congrArg vectorWord
    funext e
    simp only [sdiff_self,bot_eq_empty,notMem_empty,ite_false,Pi.zero_apply]

private def shared (r : Axis) : Word := frameWord (graphWord r.1.G) (frameWord (familyWord r.1.U)
  (frameWord (vectorWord (r.1.G.unitMask {r.2})) (vectorWord (0 : Guide r.1.G))))

private def sharedQuery : WordQuery axisWord shared :=
  let raw := WordQuery.id axisWord
  raw.right.left.pair (raw.right.right.right.right.left.pair (unitQuery.pair zeroQuery))

private abbrev PenaltyAxis := (r : Axis) × Shore r.1.G
private def penaltyAxisWord (s : PenaltyAxis) : Word :=
  frameWord (s.1.1.G.terminalRecord s.1.1.T s.2) (shared s.1)

private def penaltyQuery : WordQuery penaltyAxisWord (fun s =>
    ratWord (s.1.1.G.penaltyNormal (s.1.1.T.penalty s.2) s.1.2)) :=
  let raw := WordQuery.id penaltyAxisWord
  let graph := raw.right.left
  let n := graph.vertexTicks (G := fun s => s.1.1.G)
  let rest := (n.pair raw.left).mapOutput Machine.dropCountedPrefix fun s => by
    have h := Machine.runs_dropCountedPrefix (setWord s.2)
      (natWord (s.1.1.T.demand s.2) ++
        (listWord (fun i => natWord i.val) (s.1.1.T.penalty s.2).coords ++ listWord setWord (s.1.1.T.penalty s.2).cuts))
    simpa only [Graph.terminalRecord,setWord,List.length_ofFn] using h
  let penalty := rest.mapOutput Machine.dropNatWord (fun s =>
    Machine.runs_dropNatWord (s.1.1.T.demand s.2) _)
  let atUnit := (penalty.pair (graph.pair raw.right.right.right.left)).mapOutput Machine.terminalPenalty
    (fun s => Machine.runs_terminalPenalty s.1.1.G (s.1.1.T.penalty s.2) (s.1.1.G.unitMask {s.1.2}) s.1.1.hn)
  let atZero := (penalty.pair (graph.pair raw.right.right.right.right)).mapOutput Machine.terminalPenalty
    (fun s => Machine.runs_terminalPenalty s.1.1.G (s.1.1.T.penalty s.2) 0 s.1.1.hn)
  (atUnit.subRat atZero).castOutput fun s => by
    congr 1
    apply (Rat.cast_injective (α := ℝ))
    rw [Rat.cast_sub,terminalPenaltyValue_cast,terminalPenaltyValue_cast]
    have hZero : realPoint (0 : Guide s.1.1.G) = 0 := by ext; simp [realPoint]
    rw [hZero]
    exact s.1.1.G.penaltyNormal_eval _ _

private def pickedPenalty : WordQuery penaltyAxisWord (fun s =>
    batchEntryWord (ratWord (if s.2 ∈ s.1.1.U then s.1.1.G.penaltyNormal (s.1.1.T.penalty s.2) s.1.2 else 0))) :=
  let raw := WordQuery.id penaltyAxisWord
  let n := raw.right.left.vertexTicks (G := fun s => s.1.1.G)
  let shore := (n.pair raw.left).mapOutput Machine.takeCountedPrefix fun s => by
    have h := Machine.runs_takeCountedPrefix (setWord s.2)
      (natWord (s.1.1.T.demand s.2) ++
        (listWord (fun i => natWord i.val) (s.1.1.T.penalty s.2).coords ++ listWord setWord (s.1.1.T.penalty s.2).cuts))
    simpa only [Graph.terminalRecord,setWord,List.length_ofFn] using h
  let member : WordQuery penaltyAxisWord (fun s => [decide (s.2 ∈ s.1.1.U)]) :=
    (n.pair (shore.pair raw.right.right.left)).mapOutput Machine.memberMaskFamily
      (fun s => Machine.runs_memberMaskFamily s.2 s.1.1.U s.1.1.hn)
  let v : WordQuery penaltyAxisWord (fun s =>
      ratWord (if s.2 ∈ s.1.1.U then s.1.1.G.penaltyNormal (s.1.1.T.penalty s.2) s.1.2 else 0)) :=
    (member.choose penaltyQuery (WordQuery.const penaltyAxisWord (ratWord 0))).castOutput
      (fun s => by by_cases h : s.2 ∈ s.1.1.U <;> simp only [decide_eq_true_eq,h,ite_false,ite_true])
  v.frame

private def penaltySum : WordQuery axisWord (fun r =>
    ratWord (∑ v ∈ r.1.U,r.1.G.penaltyNormal (r.1.T.penalty v) r.2)) :=
  let raw := WordQuery.id axisWord
  let rows := raw.right.right.right.left
  let values := (sharedQuery.pair rows).mapOutput (Machine.mapSharedRecords pickedPenalty.machine) fun r => by
    let l := r.1.G.orderedTerminals r.1.T
    let v := fun s : Shore r.1.G => if s ∈ r.1.U then r.1.G.penaltyNormal (r.1.T.penalty s) r.2 else 0
    have h := Machine.runs_mapSharedRecords pickedPenalty.machine (shared r) l (r.1.G.terminalRecord r.1.T)
      (fun s => batchEntryWord (ratWord (v s))) (fun s _ => pickedPenalty.runs ⟨r,s⟩)
    simpa only [Graph.terminalTable,l,v,wordBatch,List.flatMap_map,Function.comp_def] using h
  values.mapOutput Machine.sumRat fun r => by
    let l := r.1.G.orderedTerminals r.1.T
    let v := fun s : Shore r.1.G => if s ∈ r.1.U then r.1.G.penaltyNormal (r.1.T.penalty s) r.2 else 0
    have hSet : l.toFinset = r.1.T.blocks := by
      ext s
      rw [List.mem_toFinset]
      exact r.1.G.orderedTerminals_mem r.1.T s
    have hFilt : r.1.T.blocks.filter (· ∈ r.1.U) = r.1.U := by
      ext s
      exact mem_filter.trans ⟨And.right,fun h => ⟨r.1.hU h,h⟩⟩
    have hSum : (l.map v).sum = ∑ s ∈ r.1.U,r.1.G.penaltyNormal (r.1.T.penalty s) r.2 := by
      rw [← List.sum_toFinset _ (r.1.G.orderedTerminals_nodup r.1.T),hSet,← hFilt,sum_filter]
    have h := Machine.runs_sumRat (l.map v)
    simpa only [hSum,l,v,wordBatch,List.flatMap_map,Function.comp_def] using h

private def axisNormal : WordQuery axisWord (fun r => ratWord (r.1.G.terminalNormal r.1.T r.1.U r.1.J r.2)) :=
  let raw := WordQuery.id axisWord
  let graph := raw.right.left
  let labels := raw.right.right.left
  let shore := raw.right.pipe (unionShore.reindex (fun r : Axis => r.1))
  let J := raw.right.right.right.right.right
  let inner := graph.internalMask labels shore
  let cross := (graph.cutMask labels shore).diffMask J
  let asRat {S : (r : Axis) → Edges r.1.G} (q : WordQuery axisWord (fun r => setWord (S r))) :
      WordQuery axisWord (fun r => ratWord (r.1.G.unitMask (S r) r.2)) :=
    (raw.left.maskBit q).choose (WordQuery.const axisWord (ratWord 1)) (WordQuery.const axisWord (ratWord 0))
      |>.castOutput (fun r => by by_cases h : r.2 ∈ S r <;> simp [h,unitMask])
  (((asRat inner).addRat (asRat cross)).addRat penaltySum).castOutput
    (fun r => by simp only [terminalNormal])

def normal : WordQuery word (fun a => vectorWord (a.G.terminalNormal a.T a.U a.J)) :=
  let raw := WordQuery.id parsed
  let m := raw.left.edgeTicks (G := fun a => a.G)
  (parse.pipe ((m.pair raw).indexed (dataWord := parsed)
    (entry := fun a e => ratWord (a.G.terminalNormal a.T a.U a.J e)) axisNormal)).castOutput
    (fun a => by simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def])

end WeightedECSS.Rounding.OddRowPacket
