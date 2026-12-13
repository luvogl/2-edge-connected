module

public import Solution.Paths.OpenChain
import Solution.Graph.Connectivity
import Solution.Graph.CutSums
import Solution.Paths.InducedMask
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Mathlib.Tactic

/-! Run the ordinary, saving, and heavy-interval purchases on a single open piece. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

@[expose] def localPieceInput (G : Graph) (g : Guide G) (P J X : Edges G) (C : Shore G) : Word :=
  frameFields [setWord C,graphWord G,guideWord g,setWord P,setWord J] (setWord X)

@[expose] def piecePurchasesWord {G : Graph} (H A B : Edges G) : Word :=
  frameFields [setWord H,setWord A] (setWord B)

@[expose] def PiecePurchases (G : Graph) (g : Guide G) (P J X : Edges G) (C : Shore G)
    (H A B : Edges G) : Prop :=
  ∃ hn : 0 < C.card, LocalChainPurchases (G.shoreGraph C hn) g (G.internal P C) (G.internal J C) (G.internal X C) H A B

noncomputable def Machine.localPiecePurchase : Machine :=
  let C := Machine.frameField 0
  let G := Machine.frameField 1
  let g := Machine.frameField 2
  let P := Machine.frameField 3
  let J := Machine.frameField 4
  let X := Machine.dropFrameFields 5
  let localGraph := (G.pairOutput C).compose Machine.shoreGraphWord
  let mask (src : Machine) := (G.pairOutput (src.pairOutput C)).compose Machine.induceEdgeMask
  (localGraph.pairOutput (g.pairOutput ((mask P).pairOutput ((mask J).pairOutput (mask X))))).compose
    Machine.localChainPurchase

set_option maxHeartbeats 600000 in
theorem Machine.runs_localPiecePurchase (G : Graph) (g : Guide G) (F X R J : Edges G) (U : Finset (Shore G))
    (h : G.provisional F X R J U) (hy : ∀ e ∈ X, 0 ≤ realPoint g e)
    (C : Shore G) (hc : C ∈ G.usedOpenPieces (F \ R) J) :
    ∃ H A B, Machine.localPiecePurchase.runs (localPieceInput G g (F \ R) J X C) (piecePurchasesWord H A B) ∧
      PiecePurchases G g (F \ R) J X C H A B := by
  let P := F \ R
  let fields := [setWord C,graphWord G,guideWord g,setWord P,setWord J]
  let w := localPieceInput G g P J X C
  have hn : 0 < C.card := card_pos.mpr (G.components_nonempty _ (mem_filter.mp (mem_filter.mp hc).1).1)
  let N := G.shoreGraph C hn
  have hC := Machine.runs_frameField fields (setWord X) 0 (by simp [fields])
  have hg := Machine.runs_frameField fields (setWord X) 1 (by simp [fields])
  have hy' := Machine.runs_frameField fields (setWord X) 2 (by simp [fields])
  have hp := Machine.runs_frameField fields (setWord X) 3 (by simp [fields])
  have hj := Machine.runs_frameField fields (setWord X) 4 (by simp [fields])
  have hx := Machine.runs_dropFrameFields fields (setWord X) 5 (by simp [fields])
  change (Machine.frameField 0).runs w (setWord C) at hC
  change (Machine.frameField 1).runs w (graphWord G) at hg
  change (Machine.frameField 2).runs w (guideWord g) at hy'
  change (Machine.frameField 3).runs w (setWord P) at hp
  change (Machine.frameField 4).runs w (setWord J) at hj
  change (Machine.dropFrameFields 5).runs w (setWord X) at hx
  have hN := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hg hC)
    (Machine.runs_shoreGraphWord G C hn)
  have hmask (M : Machine) (D : Edges G) (hD : M.runs w (setWord D)) :
      ((Machine.frameField 1).pairOutput (M.pairOutput (Machine.frameField 0))).compose Machine.induceEdgeMask |>.runs w
        (setWord (G.internal D C)) := by
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hD hC))
      (Machine.runs_induceEdgeMask G D C)
  obtain ⟨ht,hpaths,hd,_⟩ := G.open_piece_inputs h hc hn
  obtain ⟨H,A,B,hM,hQ⟩ := Machine.runs_localChainPurchase N g (G.internal P C) (G.internal J C) (G.internal X C)
    ht hpaths hd hn (fun e he => hy e (mem_filter.mp he).1)
  refine ⟨H,A,B,?_,⟨hn,hQ⟩⟩
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hN
    (Machine.runs_pairOutput _ _ w _ _ hy' (Machine.runs_pairOutput _ _ w _ _ (hmask _ _ hp)
      (Machine.runs_pairOutput _ _ w _ _ (hmask _ _ hj) (hmask _ _ hx))))) hM

end WeightedECSS
