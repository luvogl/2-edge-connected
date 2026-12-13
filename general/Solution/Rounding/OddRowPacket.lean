module

public import Solution.Rounding.CapacityQueries
public import Solution.Terminal.TerminalOrder
import all Solution.Terminal.Records
import Solution.Terminal.RecordTable
import Solution.Machines.Composition
import Solution.Graph.QueryOperations
import Solution.Machines.UnaryLookups
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Split an odd-row certificate into retained terminal records, the
selected block family, and the crossing labels excluded by the row. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace WeightedECSS.Rounding
open Graph

structure OddRowPacket where
  G : Graph
  T : Terminal G
  U : Finset (Shore G)
  J : Edges G
  hn : 0 < G.n
  hU : U ⊆ T.blocks

namespace OddRowPacket

variable (a : OddRowPacket)

@[expose] def word : Word := frameWord (graphWord a.G)
  (a.G.terminalWord a.T ++ familyWord a.U ++ setWord a.J)

@[expose] def parsed : Word := frameWord (graphWord a.G) (frameWord (setWord a.T.labels)
  (frameWord (a.G.terminalTable a.T) (frameWord (familyWord a.U) (setWord a.J))))

private def suffix : Word := familyWord a.U ++ setWord a.J
private def records : List Word := (a.G.orderedTerminals a.T).map (a.G.terminalRecord a.T)
private def body : Word := natWord a.records.length ++ (a.records.flatten ++ a.suffix)

private def splitLabels : WordQuery word (fun a => frameWord (setWord a.T.labels) a.body) :=
  let raw := WordQuery.id word
  let m := raw.left.edgeTicks (G := fun a => a.G)
  (m.pair raw.right).mapOutput Machine.frameCountedPrefix fun a => by
    have h := Machine.runs_frameCountedPrefix (setWord a.T.labels) a.body
    simpa only [body,records,suffix,Graph.terminalWord_ordered,List.length_map,List.append_assoc,setWord,List.length_ofFn] using h

private def frameRecords : WordQuery word (fun a => frameWord a.suffix (a.G.terminalTable a.T)) :=
  let raw := WordQuery.id word
  let n := raw.left.vertexTicks (G := fun a => a.G)
  (n.pair splitLabels.right).mapOutput (Machine.frameRecordTable Machine.dropTerminalRecord) fun a => by
    have hl := list_length_le_flatMap (a.G.orderedTerminals a.T) (a.G.terminalRecord a.T) (fun v _ => by
      simp only [Graph.terminalRecord,List.length_append,setWord,List.length_ofFn]
      have := a.hn
      omega)
    have h := Machine.runs_frameRecordTable Machine.dropTerminalRecord (List.replicate a.G.n true) a.records a.suffix
      (by
        change a.records.length ≤ (a.records.flatten ++ a.suffix).length
        simp only [records,List.length_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq,List.length_append]
        exact hl.trans (Nat.le_add_right _ _))
      (fun r hr s => by
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
        exact Machine.runs_dropTerminalRecord a.G a.T v a.hn s)
    exact h

private def splitU : WordQuery word (fun a => frameWord (familyWord a.U) (setWord a.J)) :=
  let raw := WordQuery.id word
  let n := raw.left.vertexTicks (G := fun a => a.G)
  let family := frameRecords.left
  let width := (n.pair family).mapOutput readMaskListWidth fun a => by
    let T : Terminal a.G := ⟨a.U,a.T.labels,a.T.demand,a.T.penalty⟩
    let xs := a.G.orderedTerminals T
    have hMap : xs.map setWord = familyMasks a.U := a.G.orderedTerminals_words T
    have hLen : xs.length = a.U.card := a.G.orderedTerminals_length T
    have h := runs_readMaskListWidth a.hn xs (setWord a.J)
    simpa only [suffix,familyWord_eq,listWord,hLen,List.flatMap_def,hMap,List.append_assoc] using h
  let parts := width.mapOutput Machine.frameCountedPrefix fun a => by
    let T : Terminal a.G := ⟨a.U,a.T.labels,a.T.demand,a.T.penalty⟩
    let xs := a.G.orderedTerminals T
    have hMap : xs.map setWord = familyMasks a.U := a.G.orderedTerminals_words T
    have hLen : xs.length = a.U.card := a.G.orderedTerminals_length T
    have hWidth : (familyMasks a.U).flatten.length = a.U.card*a.G.n := by
      rw [← hMap,← List.flatMap_def,flatMap_mask_length,hLen]
    have h := Machine.runs_frameCountedPrefix (familyMasks a.U).flatten (setWord a.J)
    rwa [hWidth] at h
  let count := family.mapOutput Machine.readNatWord (fun a => by
    rw [suffix,familyWord_eq]
    simpa only [List.append_assoc] using Machine.runs_readNatWord a.U.card ((familyMasks a.U).flatten ++ setWord a.J))
  ((count.append parts.left).pair parts.right).castOutput (fun a => by rw [familyWord_eq])

def parse : WordQuery word parsed :=
  (WordQuery.id word).left.pair (splitLabels.left.pair (frameRecords.right.pair splitU))

def unionShore : WordQuery parsed (fun a => setWord (a.U.biUnion id)) :=
  let raw := WordQuery.id parsed
  let n := raw.left.vertexTicks (G := fun a => a.G)
  let family := (n.pair raw.right.right.right.left).mapOutput Machine.frameFamily
    (fun a => Machine.runs_frameMaskFamily a.hn a.U)
  (n.pair family).mapOutput Machine.unionMasks fun a => by
    let T : Terminal a.G := ⟨a.U,a.T.labels,a.T.demand,a.T.penalty⟩
    let xs := a.G.orderedTerminals T
    have hMap : xs.map setWord = familyMasks a.U := a.G.orderedTerminals_words T
    have hSet : xs.toFinset = a.U := by
      ext v
      rw [List.mem_toFinset]
      exact a.G.orderedTerminals_mem T v
    simpa only [hMap,hSet] using Machine.runs_unionMasks xs

end OddRowPacket
end WeightedECSS.Rounding
