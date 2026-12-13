module

public import Solution.Terminal.PenaltyEncoding
import Solution.Exchanges.ScanCuts
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.CountedWords
import Solution.Machines.GraphHeader
import Solution.Machines.QueryFields
import Solution.Machines.RecordProducts
import Solution.Machines.UnaryLookups
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Evaluate the degree, penalty, and overload of each terminal block. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private structure ProfileInput where
  G : Graph
  x : Guide G
  T : G.Terminal
  positiveVertices : 0 < G.n

private def ProfileInput.shared (a : ProfileInput) : Word :=
  frameWord (graphWord a.G) (frameWord (vectorWord a.x) (setWord a.T.labels))

private def ProfileInput.parsed (a : ProfileInput) : Word :=
  frameWord (graphWord a.G) (frameWord (vectorWord a.x) (frameWord (setWord a.T.labels) (a.G.terminalTable a.T)))

private def terminalProfileWord (a : ProfileInput) (v : Shore a.G) : Word :=
  frameWord (setWord v) (frameWord (natWord (a.T.demand v))
    (frameWord (setWord (a.G.cut a.T.labels v)) (frameWord (ratWord (a.G.terminalDegree a.T a.x v))
      (frameWord (ratWord (Graph.terminalPenaltyValue (a.T.penalty v) a.x)) (ratWord (a.G.overloadFraction a.T a.x v))))))

private abbrev ProfileRow := (a : ProfileInput) × Shore a.G

private def profileRowWord (b : ProfileRow) : Word :=
  frameWord (b.1.G.terminalRecord b.1.T b.2) b.1.shared

private def profileAfterMask : WordQuery profileRowWord (fun b =>
    natWord (b.1.T.demand b.2) ++
      (listWord (fun i : E b.1.G => natWord i.val) (b.1.T.penalty b.2).coords ++
        listWord setWord (b.1.T.penalty b.2).cuts)) :=
  let raw := WordQuery.id profileRowWord
  let n : WordQuery profileRowWord (fun b => List.replicate b.1.G.n true) :=
    raw.right.left.mapOutput Machine.takeUnaryPrefix fun b => by
      simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix b.1.G.n _
  (n.pair raw.left).mapOutput Machine.dropCountedPrefix fun b => by
    simpa only [Graph.terminalRecord,setWord,List.length_ofFn] using Machine.runs_dropCountedPrefix (setWord b.2)
      (natWord (b.1.T.demand b.2) ++
        (listWord (fun i : E b.1.G => natWord i.val) (b.1.T.penalty b.2).coords ++ listWord setWord (b.1.T.penalty b.2).cuts))

private def profileMask : WordQuery profileRowWord (fun b => setWord b.2) :=
  let raw := WordQuery.id profileRowWord
  let n : WordQuery profileRowWord (fun b => List.replicate b.1.G.n true) :=
    raw.right.left.mapOutput Machine.takeUnaryPrefix fun b => by
      simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix b.1.G.n _
  (n.pair raw.left).mapOutput Machine.takeCountedPrefix fun b => by
    simpa only [Graph.terminalRecord,setWord,List.length_ofFn] using Machine.runs_takeCountedPrefix (setWord b.2)
      (natWord (b.1.T.demand b.2) ++
        (listWord (fun i : E b.1.G => natWord i.val) (b.1.T.penalty b.2).coords ++ listWord setWord (b.1.T.penalty b.2).cuts))

private def profileDemand : WordQuery profileRowWord (fun b => natWord (b.1.T.demand b.2)) :=
  profileAfterMask.mapOutput Machine.readNatWord (fun b => Machine.runs_readNatWord (b.1.T.demand b.2) _)

private def profileCut : WordQuery profileRowWord (fun b => setWord (b.1.G.cut b.1.T.labels b.2)) :=
  let raw := WordQuery.id profileRowWord
  (raw.right.left.pair (profileMask.pair raw.right.right.right)).mapOutput Machine.scanCutMask
    (fun b => Machine.runs_scanCutMask b.1.G b.2 b.1.T.labels)

private def profilePenalty : WordQuery profileRowWord
    (fun b => ratWord (Graph.terminalPenaltyValue (b.1.T.penalty b.2) b.1.x)) :=
  let raw := WordQuery.id profileRowWord
  let penalty := profileAfterMask.mapOutput Machine.dropNatWord (fun b => Machine.runs_dropNatWord (b.1.T.demand b.2) _)
  let shared := raw.right.left.pair raw.right.right.left
  (penalty.pair shared).mapOutput Machine.terminalPenalty (fun b =>
    Machine.runs_terminalPenalty b.1.G (b.1.T.penalty b.2) b.1.x b.1.positiveVertices)

private def profileDegree : WordQuery profileRowWord (fun b => ratWord (b.1.G.terminalDegree b.1.T b.1.x b.2)) :=
  let raw := WordQuery.id profileRowWord
  profileCut.sumOn raw.right.right.left

private def profileOverload : WordQuery profileRowWord (fun b => ratWord (b.1.G.terminalOverload b.1.T b.1.x b.2)) :=
  let z := WordQuery.const profileRowWord (ratWord 0)
  let raw := profileDegree.subRat profileDemand.ratNaturals
  ((z.lessRat raw).choose raw z).castOutput fun a => by
    unfold Graph.terminalOverload
    split
    · rename_i h
      rw [max_eq_right (le_of_lt (of_decide_eq_true h))]
    · rename_i h
      exact congrArg ratWord (max_eq_left (le_of_not_gt (fun hp => h (decide_eq_true hp)))).symm

private def profileFraction : WordQuery profileRowWord (fun b => ratWord (b.1.G.overloadFraction b.1.T b.1.x b.2)) := by
  let d := profileDegree
  let z := WordQuery.const profileRowWord (ratWord 0)
  let zeroTest := (z.lessRat d).orBit (d.lessRat z)
  let A := {b : ProfileRow // b.1.G.terminalDegree b.1.T b.1.x b.2 ≠ 0}
  let frac : WordQuery (profileRowWord ∘ (Subtype.val : A → ProfileRow)) (fun b =>
      ratWord (b.1.1.G.overloadFraction b.1.1.T b.1.1.x b.1.2)) :=
    ((profileOverload.pair d).reindex Subtype.val).mapOutput Machine.divideRat (fun b =>
      Machine.runs_divideRat _ _ b.property)
  refine ⟨zeroTest.machine.chooseQuery frac.machine z.machine,?_⟩
  intro b
  refine Machine.runs_chooseQuery _ _ _ (zeroTest.runs b) ?_ ?_
  · intro h
    have hn : b.1.G.terminalDegree b.1.T b.1.x b.2 ≠ 0 := by
      intro he
      simp only [he,lt_irrefl,decide_false,Bool.or_self,Bool.false_eq_true] at h
    exact frac.runs ⟨b,hn⟩
  · intro h
    have he : b.1.G.terminalDegree b.1.T b.1.x b.2 = 0 := by
      simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not,not_lt] at h
      exact le_antisymm h.1 h.2
    simpa only [Graph.overloadFraction,he,div_zero] using z.runs b

private def profileRow : WordQuery profileRowWord (fun b => batchEntryWord (terminalProfileWord b.1 b.2)) :=
  (profileMask.pair (profileDemand.pair (profileCut.pair (profileDegree.pair (profilePenalty.pair profileFraction))))).frame

private def terminalProfileTable : WordQuery ProfileInput.parsed (fun a =>
    wordBatch ((a.G.orderedTerminals a.T).map (terminalProfileWord a))) :=
  let raw := WordQuery.id ProfileInput.parsed
  let shared : WordQuery ProfileInput.parsed ProfileInput.shared := raw.left.pair (raw.right.left.pair raw.right.right.left)
  (shared.pair raw.right.right.right).mapOutput (Machine.mapSharedRecords profileRow.machine) fun a => by
    simpa only [Graph.terminalTable,wordBatch,List.flatMap_map,Function.comp_def] using
      Machine.runs_mapSharedRecords profileRow.machine a.shared (a.G.orderedTerminals a.T) (a.G.terminalRecord a.T)
        (fun v => batchEntryWord (terminalProfileWord a v)) (fun v _ => profileRow.runs ⟨a,v⟩)

def Machine.terminalProfiles : Machine := terminalProfileTable.machine

end WeightedECSS
