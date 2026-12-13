module

public import Solution.Graph.ShoreMaskEncoding
public import Solution.Machines.QueryFields
import Solution.Machines.BoundedIndices
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskRanks
import Solution.Machines.UnaryLookups
import Solution.Machines.UnaryBounds
import Mathlib.Tactic

/-! Lift a cut mask from a shore graph to the original vertex labels. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

structure LiftShoreArgs where
  G : Graph
  C : Shore G
  W : Finset (Fin C.card)
  positive : 0 < C.card

@[expose] def LiftShoreArgs.word (a : LiftShoreArgs) : Word := frameWord (setWord a.C) (setWord a.W)

private abbrev LiftShoreSlot := (a : LiftShoreArgs) × V a.G
private def liftShoreSlot (s : LiftShoreSlot) : Word := frameWord (List.replicate s.2.val true) s.1.word

private def liftShoreBit : WordQuery liftShoreSlot (fun s => [decide (s.2 ∈ s.1.G.liftShore s.1.C s.1.W)]) := by
  let raw := WordQuery.id liftShoreSlot
  let supported := raw.left.maskBit (mask := fun s : LiftShoreSlot => s.1.C) (i := fun s => s.2) raw.right.left
  let label := (raw.left.machine.pairOutput raw.right.left.machine).compose Machine.maskRank
  let width := raw.right.left.machine.compose Machine.wordLength
  let index := (label.concatOutput width).compose (boundedBinaryIndexMachine.compose Machine.takeUnaryPrefix)
  let check := (index.pairOutput raw.right.right.machine).compose Machine.bitAt
  refine ⟨supported.machine.chooseQuery check (Machine.constantWord [false]),fun s => ?_⟩
  apply Machine.runs_chooseQuery _ _ _ (supported.runs s)
  · intro hm
    have hv : s.2 ∈ s.1.C := of_decide_eq_true hm
    let j := s.1.G.shoreIndex s.1.C s.1.positive s.2
    have hRank := Machine.runs_maskRank s.1.C s.2 hv
    rw [← s.1.G.shoreIndex_val s.1.C s.1.positive hv] at hRank
    have hLabel := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _
      (raw.left.runs s) (raw.right.left.runs s)) hRank
    have hWidth' : Machine.wordLength.runs (setWord s.1.C) (List.replicate s.1.G.n true) := by
      simpa only [setWord,List.length_ofFn] using Machine.runs_wordLength (setWord s.1.C)
    have hWidth := Machine.runs_compose _ _ _ _ _ (raw.right.left.runs s) hWidth'
    have hj : j.val ≤ (List.replicate s.1.G.n true).length := by
      have h := j.isLt
      have hc : s.1.C.card ≤ s.1.G.n := by simpa using card_le_card (subset_univ s.1.C)
      simp only [List.length_replicate]
      omega
    have hDecode := Machine.runs_boundedBinaryIndex j.val (List.replicate s.1.G.n true) hj
    have hRead : Machine.takeUnaryPrefix.runs (unaryIndexWord j.val ++ List.replicate s.1.G.n true) (List.replicate j.val true) := by
      simpa only [unaryIndexWord,List.append_assoc,List.singleton_append] using
        Machine.runs_takeUnaryPrefix j.val (List.replicate s.1.G.n true)
    have hIndex := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ _ _ _ hLabel hWidth)
      (Machine.runs_compose _ _ _ _ _ hDecode hRead)
    have hLookup := Machine.runs_bitAt (setWord s.1.W) j.val (by simpa only [setWord,List.length_ofFn] using j.isLt)
    simp only [setWord,List.getElem_ofFn,Fin.eta] at hLookup
    have hOut : decide (j ∈ s.1.W) = decide (s.2 ∈ s.1.G.liftShore s.1.C s.1.W) :=
      decide_eq_decide.mpr (s.1.G.mem_liftShore_iff s.1.C s.1.positive hv).symm
    rw [hOut] at hLookup
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hIndex (raw.right.right.runs s)) hLookup
  · intro hm
    have hv : s.2 ∉ s.1.C := of_decide_eq_false hm
    have hn : s.2 ∉ s.1.G.liftShore s.1.C s.1.W := by
      rintro h
      obtain ⟨j,_,he⟩ := mem_map.mp h
      exact hv (he ▸ s.1.G.shoreVertex_mem s.1.C j)
    simpa only [decide_eq_false hn] using Machine.runs_constantWord (liftShoreSlot s) [false]

/-- The mask is paired with the shore mask that determines its coordinates. -/
def liftShoreMask : WordQuery LiftShoreArgs.word (fun a => setWord (a.G.liftShore a.C a.W)) :=
  let raw := WordQuery.id LiftShoreArgs.word
  let width := raw.left.mapOutput Machine.wordLength (fun a => by
    simpa only [setWord,List.length_ofFn] using Machine.runs_wordLength (setWord a.C))
  ((width.pair raw).indexed (n := fun a => a.G.n) (dataWord := LiftShoreArgs.word)
    (entry := fun a (v : V a.G) => [decide (v ∈ a.G.liftShore a.C a.W)]) liftShoreBit).castOutput fun a => by
      rw [flatten_ofFn_singleton]
      rfl

end WeightedECSS.Frontier
