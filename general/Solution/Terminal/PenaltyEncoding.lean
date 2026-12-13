module

public import Solution.Terminal.TableEncoding
public import Solution.Terminal.GadgetInequality
import all Solution.Terminal.Records
import Solution.Exchanges.ScanCuts
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.RecordProducts
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Evaluate the encoded coordinate and cut lists of a terminal penalty. -/

public section
noncomputable section
set_option autoImplicit false
open Finset

namespace WeightedECSS

private structure PenaltyRow where
  G : Graph
  x : Guide G
  P : G.Penalty

private def guidePacket (G : Graph) (x : Guide G) : Word := frameWord (graphWord G) (vectorWord x)

private def penaltyCoords (a : PenaltyRow) : Word := listWord (fun i : E a.G => natWord i.val) a.P.coords
private def penaltyCuts (a : PenaltyRow) : Word := listWord setWord a.P.cuts
private def penaltyWord (a : PenaltyRow) : Word := frameWord (penaltyCoords a ++ penaltyCuts a) (guidePacket a.G a.x)

private def splitPenaltyCoords : Machine :=
  let raw := Machine.keepFrameContext
  let pair := (Machine.constantWord []).pairOutput raw
  pair.compose (Machine.frameRecordTable (Machine.takeFramePayload.compose Machine.dropNatWord))

private theorem runs_splitPenaltyCoords (a : PenaltyRow) :
    splitPenaltyCoords.runs (penaltyWord a)
      (frameWord (penaltyCuts a) (wordBatch (a.P.coords.map (fun i => natWord i.val)))) := by
  let coords := a.P.coords.map (fun i => natWord i.val)
  let cuts := penaltyCuts a
  let raw := penaltyCoords a ++ cuts
  have hw : raw = natWord coords.length ++ (coords.flatten ++ cuts) := by
    simp only [raw,penaltyCoords,coords,listWord,List.length_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq,
      Function.comp_def,List.append_assoc]
  have hDrop (w : Word) (hw : w ∈ coords) (tail : Word) :
      (Machine.takeFramePayload.compose Machine.dropNatWord).runs (frameWord [] (w++tail)) tail := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload [] _) (Machine.runs_dropNatWord i.val tail)
  have hc : coords.length ≤ (coords.flatten++cuts).length := by
    simp only [coords,List.length_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq,Function.comp_def,List.length_append]
    exact (list_length_le_flatMap _ _ (fun i _ => by simp [natWord])).trans (Nat.le_add_right _ _)
  have hRun := Machine.runs_frameRecordTable (Machine.takeFramePayload.compose Machine.dropNatWord) [] coords cuts hc hDrop
  rw [← hw] at hRun
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ (penaltyWord a) _ _
    (Machine.runs_constantWord (penaltyWord a) []) (Machine.runs_keepFrameContext raw (guidePacket a.G a.x))) hRun

private abbrev CoordinateTerm := (a : PenaltyRow) × E a.G
private def coordinateTermWord (u : CoordinateTerm) : Word :=
  frameWord (natWord u.2.val) (guidePacket u.1.G u.1.x)

private def coordinateTerm : WordQuery coordinateTermWord (fun u => batchEntryWord (ratWord (u.1.x u.2))) :=
  let raw := WordQuery.id coordinateTermWord
  let width : WordQuery coordinateTermWord (fun u => List.replicate u.1.G.m true) :=
    raw.right.left.mapOutput Machine.edgeCount fun u => by
      simpa only [List.append_nil] using Machine.runs_edgeCount u.1.G []
  let index := (raw.left.append width).mapOutput Machine.listCount (fun u => Machine.runs_listCount u.2.val _
    (by simpa only [List.length_replicate] using u.2.isLt.le))
  (index.ratAt raw.right.right).frame

private def penaltyCoordinateTotal : Machine :=
  let shared := Machine.takeFramePayload
  let coords := splitPenaltyCoords.compose Machine.takeFramePayload
  ((shared.pairOutput coords).compose (Machine.mapSharedRecords coordinateTerm.machine)).compose Machine.sumRat

private theorem runs_penaltyCoordinateTotal (a : PenaltyRow) :
    penaltyCoordinateTotal.runs (penaltyWord a) (ratWord (a.P.coords.map a.x).sum) := by
  let words := a.P.coords.map (fun i => natWord i.val)
  let shared := guidePacket a.G a.x
  have hCoords := Machine.runs_compose _ _ _ _ _ (runs_splitPenaltyCoords a)
    (Machine.runs_takeFramePayload (penaltyCuts a) (wordBatch words))
  have hShare := Machine.runs_takeFramePayload (penaltyCoords a++penaltyCuts a) shared
  have hMap := Machine.runs_mapSharedRecords coordinateTerm.machine shared a.P.coords
    (fun i => natWord i.val) (fun i => batchEntryWord (ratWord (a.x i))) (fun i _ => coordinateTerm.runs ⟨a,i⟩)
  have he : a.P.coords.flatMap (fun i => batchEntryWord (ratWord (a.x i))) =
      wordBatch ((a.P.coords.map a.x).map ratWord) := by
    simp only [wordBatch,List.map_map,List.flatMap_map,Function.comp_def]
  rw [he] at hMap
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ (penaltyWord a) _ _ hShare hCoords) hMap)
    (Machine.runs_sumRat (a.P.coords.map a.x))

private abbrev CutTerm := (a : PenaltyRow) × Shore a.G
private def cutTermWord (u : CutTerm) : Word := frameWord (setWord u.2) (guidePacket u.1.G u.1.x)

private def penaltyCutTerm : WordQuery cutTermWord
    (fun u => batchEntryWord (ratWord (u.1.G.matchMass u.1.x (u.1.G.cut univ u.2)-2))) :=
  let raw := WordQuery.id cutTermWord
  let cutInput : WordQuery cutTermWord (fun u => scanCutWord u.1.G u.2 univ) :=
    raw.right.left.pair (raw.left.pair ((raw.right.left.mapOutput Machine.edgeCount (fun u => by
      simpa only [List.append_nil] using Machine.runs_edgeCount u.1.G [])).castOutput
      (fun u => by simp [setWord,List.ofFn_const])))
  let mask := cutInput.mapOutput Machine.scanCutMask (fun u => Machine.runs_scanCutMask u.1.G u.2 univ)
  ((mask.sumOn raw.right.right).subRat (WordQuery.const cutTermWord (ratWord 2))).frame

private theorem run_cut_table_core (a : PenaltyRow) (hn : 0 < a.G.n) :
    (Machine.frameRecordTable Machine.dropCountedPrefix).runs
      (frameWord (List.replicate a.G.n true) (penaltyCuts a)) (frameWord [] (wordBatch (a.P.cuts.map setWord))) := by
  let records := a.P.cuts.map setWord
  have hSize : records.length ≤ records.flatten.length := by
    simp only [records,List.length_map,List.flatten_eq_flatMap,List.flatMap_map,Function.comp_def,id_eq,flatMap_mask_length]
    exact Nat.le_mul_of_pos_right _ hn
  have hDrop (r : Word) (hr : r ∈ records) (tail : Word) :
      Machine.dropCountedPrefix.runs (frameWord (List.replicate a.G.n true) (r++tail)) tail := by
    obtain ⟨S,_,rfl⟩ := List.mem_map.mp hr
    simpa only [setWord,List.length_ofFn] using Machine.runs_dropCountedPrefix (setWord S) tail
  have hTable := Machine.runs_frameRecordTable Machine.dropCountedPrefix (List.replicate a.G.n true) records []
    (hSize.trans (by simp)) hDrop
  have hIn : natWord records.length ++ (records.flatten++[]) = penaltyCuts a := by
    simp only [records,penaltyCuts,listWord,List.length_map,List.flatten_eq_flatMap,List.flatMap_map,Function.comp_def,
      id_eq,List.append_nil]
  rwa [hIn] at hTable

private abbrev NonemptyPenalty := {a : PenaltyRow // 0 < a.G.n}

private def penaltyCutTableQuery : WordQuery (penaltyWord ∘ (Subtype.val : NonemptyPenalty → PenaltyRow))
    (fun a => wordBatch (a.1.P.cuts.map setWord)) :=
  let raw := WordQuery.id (penaltyWord ∘ (Subtype.val : NonemptyPenalty → PenaltyRow))
  let n : WordQuery _ (fun a : NonemptyPenalty => List.replicate a.1.G.n true) :=
    raw.right.left.mapOutput Machine.takeUnaryPrefix fun a => by
      simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix a.1.G.n _
  let cuts := raw.mapOutput splitPenaltyCoords (fun a => runs_splitPenaltyCoords a.1)
  ((n.pair cuts.left).mapOutput (Machine.frameRecordTable Machine.dropCountedPrefix)
    (fun a => run_cut_table_core a.1 a.property)).right

private def penaltyCutTable : Machine := penaltyCutTableQuery.machine

private theorem runs_penaltyCutTable (a : PenaltyRow) (hn : 0 < a.G.n) :
    penaltyCutTable.runs (penaltyWord a) (wordBatch (a.P.cuts.map setWord)) := penaltyCutTableQuery.runs ⟨a,hn⟩

private def penaltyCutTotal : Machine :=
  ((Machine.takeFramePayload.pairOutput penaltyCutTable).compose (Machine.mapSharedRecords penaltyCutTerm.machine)).compose Machine.sumRat

private theorem runs_penaltyCutTotal (a : PenaltyRow) (hn : 0 < a.G.n) :
    penaltyCutTotal.runs (penaltyWord a) (ratWord (a.P.cuts.map (fun S => a.G.matchMass a.x (a.G.cut univ S) - 2)).sum) := by
  let shared := guidePacket a.G a.x
  let v (S : Shore a.G) := a.G.matchMass a.x (a.G.cut univ S) - 2
  have hMap := Machine.runs_mapSharedRecords penaltyCutTerm.machine shared a.P.cuts
    setWord (fun S => batchEntryWord (ratWord (v S))) (fun S _ => penaltyCutTerm.runs ⟨a,S⟩)
  have he : a.P.cuts.flatMap (fun S => batchEntryWord (ratWord (v S))) =
      wordBatch ((a.P.cuts.map v).map ratWord) := by
    simp only [wordBatch,List.map_map,List.flatMap_map,Function.comp_def]
  rw [he] at hMap
  have hShare := Machine.runs_takeFramePayload (penaltyCoords a++penaltyCuts a) shared
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ (penaltyWord a) _ _ hShare (runs_penaltyCutTable a hn)) hMap)
    (Machine.runs_sumRat (a.P.cuts.map v))

def Machine.terminalPenalty : Machine := (penaltyCoordinateTotal.pairOutput penaltyCutTotal).compose Machine.addRat

theorem Machine.runs_terminalPenalty (G : Graph) (P : G.Penalty) (x : Guide G) (hn : 0 < G.n) :
    Machine.terminalPenalty.runs (frameWord
      (listWord (fun i : E G => natWord i.val) P.coords ++ listWord setWord P.cuts) (frameWord (graphWord G) (vectorWord x)))
      (ratWord (Graph.terminalPenaltyValue P x)) := by
  let a : PenaltyRow := ⟨G,x,P⟩
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ (penaltyWord a) _ _
    (runs_penaltyCoordinateTotal a) (runs_penaltyCutTotal a hn)) (Machine.runs_addRat _ _)

end WeightedECSS
