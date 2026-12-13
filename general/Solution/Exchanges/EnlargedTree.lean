module

public import Solution.Exchanges.PackingTrees
public import Solution.Exchanges.ScanRunner
import Solution.Exchanges.RankDefect
import Solution.Graph.Connectivity
import Solution.Graph.FreeEncoding
import Solution.Machines.Composition
import Solution.Machines.MaskOperations
import Solution.Optimization.RootedSpanningMachine
import Mathlib.Tactic

/-! Install the scanned labels and find a cheapest tree containing every free edge. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

@[expose] def scannedTreeWord (a : PackingInput) (R T : Edges a.G) : Word :=
  frameWord a.word (frameWord (setWord R) (setWord T))

private def enlargedTree : Machine :=
  let a := Machine.keepFrameContext
  let R := Machine.takeFramePayload
  let graph := a.compose PackingInput.graph.machine
  let F := graph.compose Machine.graphFreeMask
  let n := a.compose PackingInput.width.machine
  let D := a.compose PackingInput.arcs.machine
  let proj := (n.pairOutput D).compose Machine.projectArcs
  let allowed := (proj.pairOutput R).compose (Machine.zipMasks Bool.or)
  (graph.pairOutput (allowed.pairOutput F)).compose Machine.minimumAllowedTree

private theorem runs_enlargedTree (a : PackingInput) (R : Edges a.G) (hn : a.G.normal)
    (hD : a.G.packing a.r a.D) (hR : a.G.free ⊆ R) :
    ∃ T : Edges a.G, enlargedTree.runs (frameWord a.word (setWord R)) (setWord T) ∧
      a.G.treeFor T ∧ T ⊆ a.G.proj a.D ∪ R ∧
      ∀ S ⊆ a.G.proj a.D ∪ R, a.G.tree S → a.G.price T ≤ a.G.price S := by
  let G := a.G
  let A := G.proj a.D ∪ R
  let w := frameWord a.word (setWord R)
  have hF : G.free ⊆ A := hR.trans subset_union_right
  have hConnected (u v : V G) : G.joined A u v :=
    G.joined_mono subset_union_left (G.packing_proj_joined hD u v)
  obtain ⟨T,ht,hTree,hFree,hT,hMin⟩ := Machine.runs_minimumAllowedTree G A G.free a.r.pos hn.1 hF
    (fun e he => (G.mem_free_iff e).mp he) hConnected
  have ha := Machine.runs_keepFrameContext a.word (setWord R)
  have hr := Machine.runs_takeFramePayload a.word (setWord R)
  have hg := Machine.runs_compose _ _ _ _ _ ha (PackingInput.graph.runs a)
  have hD' := Machine.runs_compose _ _ _ _ _ ha (PackingInput.arcs.runs a)
  have hN := Machine.runs_compose _ _ _ _ _ ha (PackingInput.width.runs a)
  have hFreeMask := Machine.runs_graphFreeMask G []
  rw [List.append_nil] at hFreeMask
  have hf := Machine.runs_compose _ _ _ _ _ hg hFreeMask
  have hp := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hN hD')
    (Machine.runs_projectArcs G a.D)
  have hUnion := Machine.runs_zipMasks Bool.or (setWord (G.proj a.D)) (setWord R) (by simp [setWord,G])
  rw [zipMasks_setWord Bool.or _ _ A (by simp [A,Bool.decide_or])] at hUnion
  have hs := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hp hr) hUnion
  have hOut := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hg
    (Machine.runs_pairOutput _ _ w _ _ hs hf)) ht
  exact ⟨T,hOut,⟨hTree,hFree⟩,hT,fun U hU hUT => hMin U hUT hU⟩

def Machine.scannedTree (h : ℚ) : Machine :=
  let a := Machine.keepFrameContext
  let table := Machine.takeFramePayload
  let graph := a.compose PackingInput.graph.machine
  let D := a.compose PackingInput.arcs.machine
  let R := (graph.pairOutput (D.pairOutput table)).compose (Machine.runScans h)
  let T := (a.pairOutput R).compose enlargedTree
  a.pairOutput (R.pairOutput T)

theorem Machine.runs_scannedTree (a : PackingInput) (h : ℚ) (hh : 0 < h) (w : Mix (Arcs a.G))
    (hn : a.G.normal) (hD : a.G.packing a.r a.D) :
    ∃ R : ℕ → Edges a.G, ∃ T : Edges a.G,
      a.G.allScans h a.D w R ∧ a.G.treeFor T ∧ T ⊆ a.G.proj a.D ∪ a.G.extraLabels h R ∧
      (∀ S ⊆ a.G.proj a.D ∪ a.G.extraLabels h R, a.G.tree S → a.G.price T ≤ a.G.price S) ∧
      (Machine.scannedTree h).runs (frameWord a.word (wordBatch (w.map (moveItem a.G))))
        (scannedTreeWord a (a.G.extraLabels h R) T) := by
  let s : ScanInput := ⟨a.G,a.D,w⟩
  let table := wordBatch (w.map (moveItem a.G))
  let input := frameWord a.word table
  obtain ⟨R,hR,hScan⟩ := Machine.runs_runScans s h hh
  let S := a.G.extraLabels h R
  obtain ⟨T,hT,hTree,hSub,hMin⟩ := runs_enlargedTree a S hn hD subset_union_left
  have ha := Machine.runs_keepFrameContext a.word table
  have ht := Machine.runs_takeFramePayload a.word table
  have hg := Machine.runs_compose _ _ _ _ _ ha (PackingInput.graph.runs a)
  have hD' := Machine.runs_compose _ _ _ _ _ ha (PackingInput.arcs.runs a)
  have hS := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hg
    (Machine.runs_pairOutput _ _ input _ _ hD' ht)) hScan
  have hMST := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ ha hS) hT
  exact ⟨R,T,hR,hTree,hSub,hMin,Machine.runs_pairOutput _ _ input _ _ ha (Machine.runs_pairOutput _ _ input _ _ hS hMST)⟩

end WeightedECSS
