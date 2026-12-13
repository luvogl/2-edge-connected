module

public import Solution.Terminal.ProfileEncoding
import all Solution.Terminal.ProfileEncoding
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.QueryFields
import Solution.Machines.RecordProducts
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Compute the trimmed physical guide from the encoded terminal profiles. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private def profileTable (a : ProfileInput) : Word :=
  wordBatch ((a.G.orderedTerminals a.T).map (terminalProfileWord a))

private abbrev ProfileEdge := (a : ProfileInput) × E a.G

private def profileEdgeWord (b : ProfileEdge) : Word :=
  frameWord (List.replicate b.2.val true) (frameWord b.1.shared (profileTable b.1))

private abbrev TrimTerm := (b : ProfileEdge) × Shore b.1.G

private def trimTermWord (u : TrimTerm) : Word :=
  frameWord (terminalProfileWord u.1.1 u.2) (List.replicate u.1.2.val true)

private def trimTermValue (u : TrimTerm) : ℚ :=
  if u.1.2 ∈ u.1.1.G.cut u.1.1.T.labels u.2 then u.1.1.G.overloadFraction u.1.1.T u.1.1.x u.2 else 0

private def trimTerm : WordQuery trimTermWord (fun u => batchEntryWord (ratWord (trimTermValue u))) :=
  let raw := WordQuery.id trimTermWord
  let selected := raw.right.maskBit raw.left.right.right.left
  let frac := raw.left.right.right.right.right.right
  let z := WordQuery.const trimTermWord (ratWord 0)
  ((selected.choose frac z).castOutput fun u => by simp only [trimTermValue,decide_eq_true_eq]; split <;> rfl).frame

private def profileTrimFraction : WordQuery profileEdgeWord (fun b => ratWord (b.1.G.trimFraction b.1.T b.1.x b.2)) :=
  let raw := WordQuery.id profileEdgeWord
  (raw.left.pair raw.right.right).mapOutput ((Machine.mapSharedRecords trimTerm.machine).compose Machine.sumRat) fun b => by
    let row (v : Shore b.1.G) := trimTermValue ⟨b,v⟩
    let xs := b.1.G.orderedTerminals b.1.T
    have hMap := Machine.runs_mapSharedRecords trimTerm.machine (List.replicate b.2.val true) xs
      (terminalProfileWord b.1) (fun v => batchEntryWord (ratWord (row v))) (fun v _ => trimTerm.runs ⟨b,v⟩)
    have hWords : xs.flatMap (fun v => batchEntryWord (ratWord (row v))) = wordBatch ((xs.map row).map ratWord) := by
      simp only [wordBatch,List.map_map,List.flatMap_map,Function.comp_def]
    rw [hWords] at hMap
    have hSum : (xs.map row).sum = b.1.G.trimFraction b.1.T b.1.x b.2 := by
      rw [← List.sum_toFinset row (b.1.G.orderedTerminals_nodup b.1.T)]
      have he : xs.toFinset = b.1.T.blocks := by ext v; exact List.mem_toFinset.trans (b.1.G.orderedTerminals_mem b.1.T v)
      rw [he,Graph.trimFraction,sum_filter]
      rfl
    have h := Machine.runs_sumRat (xs.map row)
    rw [hSum] at h
    exact Machine.runs_compose _ _ _ _ _ hMap h

private def profileTrimValue : WordQuery profileEdgeWord (fun b => ratWord (b.1.G.trimmedTerminal b.1.T b.1.x b.2)) :=
  let raw := WordQuery.id profileEdgeWord
  let x := raw.left.ratAt raw.right.left.right.left
  let term := x.subRat (x.mulRat profileTrimFraction)
  let z := WordQuery.const profileEdgeWord (ratWord 0)
  let maxTerm := (z.lessRat term).choose term z
  let active := raw.left.maskBit raw.right.left.right.right
  (active.choose maxTerm z).castOutput fun b => by
    simp only [Graph.trimmedTerminal,decide_eq_true_eq]
    by_cases h : b.2 ∈ b.1.T.labels
    · simp only [h,ite_true]
      split
      · exact congrArg ratWord (max_eq_right (le_of_lt (by assumption))).symm
      · exact congrArg ratWord (max_eq_left (le_of_not_gt (by assumption))).symm
    · simp only [h,ite_false]

private def profileTrimInput (a : ProfileInput) : Word :=
  frameWord (List.replicate a.G.m true) (frameWord a.shared (profileTable a))

set_option maxHeartbeats 850000 in
private def profileTrim : WordQuery profileTrimInput (fun a => vectorWord (a.G.trimmedTerminal a.T a.x)) :=
  ((WordQuery.id profileTrimInput).indexed (n := fun a => a.G.m) (dataWord := fun a => frameWord a.shared (profileTable a))
    (entry := fun a e => ratWord (a.G.trimmedTerminal a.T a.x e))
    profileTrimValue).castOutput fun _ => by simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

private def profilesWithGuide (a : ProfileInput) : Word := frameWord a.shared (profileTable a)

private def linkedProfiles : WordQuery ProfileInput.parsed profilesWithGuide :=
  let raw := WordQuery.id ProfileInput.parsed
  (raw.left.pair (raw.right.left.pair raw.right.right.left)).pair terminalProfileTable

private def trimmedFromProfiles : WordQuery profilesWithGuide
    (fun a => vectorWord (a.G.trimmedTerminal a.T a.x)) :=
  let raw := WordQuery.id profilesWithGuide
  let m : WordQuery profilesWithGuide (fun a => List.replicate a.G.m true) :=
    raw.left.left.mapOutput Machine.edgeCount (fun a => by
      simpa only [List.append_nil] using Machine.runs_edgeCount a.G [])
  (m.pair raw).pipe profileTrim

def Machine.trimTerminalGuide : Machine := (linkedProfiles.pipe trimmedFromProfiles).machine

theorem Machine.runs_trimTerminalGuide (G : Graph) (T : G.Terminal) (x : Guide G) (hn : 0 < G.n) :
    Machine.trimTerminalGuide.runs (frameWord (graphWord G)
      (frameWord (vectorWord x) (frameWord (setWord T.labels) (G.terminalTable T))))
      (vectorWord (G.trimmedTerminal T x)) :=
  (linkedProfiles.pipe trimmedFromProfiles).runs ⟨G,x,T,hn⟩

end WeightedECSS
