module

public import Solution.Ascending.CompletePurchase
public import Solution.Ascending.GridChoice
public import Solution.Ascending.PassEntry
import Solution.Ascending.ResetSelection
import Solution.Ascending.WorkingBridgeEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.FiniteLookup
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Choose the grid and reset residue, make the ascending purchases, and
repair the remaining bridges upon a successful pass. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph Climb

private def repairInput : WordQuery PrefixInput.word
    (fun d => frameWord (graphWord d.x.G) (frameWord (guideWord d.x.d)
      (frameWord (setWord d.B) (setWord (d.x.climb.reserve d.i d.B))))) :=
  let raw := WordQuery.id PrefixInput.word
  let price := raw.left.climbPrice (x := PrefixInput.x)
  let reserve := (prefixGraph.pair (prefixBought.pair (prefixIndex.pair prefixBands))).mapOutput
    Machine.reserveMask (fun d => Machine.runs_reserveMask d.x.climb d.i d.B)
  prefixGraph.pair (price.pair (prefixBought.pair reserve))

private def finishPass (M : Machine) : Machine :=
  let left := Machine.keepFrameContext
  let right := Machine.takeFramePayload
  let live := left.pairOutput (right.compose Machine.dropBit)
  let done := (Machine.constantWord [true]).concatOutput (live.compose (repairInput.machine.compose M))
  (right.compose Machine.firstBit).chooseQuery done right

private theorem finish_violation (M : Machine) (x : AscendingInput) (w : Word) :
    (finishPass M).runs (frameWord x.context (false :: w)) (false :: w) := by
  have hr := Machine.runs_takeFramePayload x.context (false :: w)
  have ht := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_firstBit false w)
  exact Machine.runs_chooseQuery _ _ _ ht (fun h => by contradiction) (fun _ => hr)

private theorem finish_purchase (M : Machine) (d : PrefixInput) (H : Edges d.x.G)
    (h : M.runs (frameWord (graphWord d.x.G) (frameWord (guideWord d.x.d)
      (frameWord (setWord d.B) (setWord (d.x.climb.reserve d.i d.B))))) (setWord H)) :
    (finishPass M).runs (frameWord d.x.context (true :: d.payload)) (true :: setWord H) := by
  let input := frameWord d.x.context (true :: d.payload)
  have hr := Machine.runs_takeFramePayload d.x.context (true :: d.payload)
  have ht := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_firstBit true d.payload)
  have hd := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_dropBit true d.payload)
  have hf := Machine.runs_pairOutput _ _ input _ _ (Machine.runs_keepFrameContext d.x.context (true :: d.payload)) hd
  have ho := Machine.runs_compose _ _ _ _ _ hf (Machine.runs_compose _ _ _ _ _ (repairInput.runs d) h)
  exact Machine.runs_chooseQuery _ _ _ ht (fun _ =>
    Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_constantWord input [true]) ho) (fun h => by contradiction)

/-- Ascending purchase implements both the separating and the integral
answers of the price-band algorithm. -/
theorem ascending_purchase : ∃ choose ascend : Machine, ∀ (G : Graph) (g d : Guide G),
    let x := realPoint g
    let input := graphWord G ++ guideWord g ++ guideWord d
    G.context x → G.admissible d →
    (∃ p : Grid, G.grid d p ∧ choose.runs input p.word ∧
      G.excessD d p x ≤ 10^41 * (G.dot d x - G.mst d)) ∧
    ∀ p : Grid, G.grid d p →
      (∃ T w, G.hist d p T ∧ G.violates T x w ∧ ascend.runs (input ++ p.word) (false :: w)) ∨
      ∃ H, G.integral H ∧ ascend.runs (input ++ p.word) (true :: setWord H) ∧
        (G.cost d H : ℝ) ≤ 2 * G.gridWeight d p - beta / 3 * G.largeWeight d p +
          G.dot d x / 10^58 + 10^33 * G.excessD d p x / rho := by
  obtain ⟨⟨choose,hChoose⟩,_⟩ := grid_choice
  obtain ⟨select,hSelect⟩ := reset_selection
  obtain ⟨run,hRun⟩ := run_pass
  obtain ⟨repair,hRepair⟩ := complete_purchase
  let context := ascendingContext.machine
  let init := (Machine.identityWord.pairOutput context).pairOutput select
  let loop := (init.compose setupPass.machine).compose run
  let ascend := (context.pairOutput loop).compose (finishPass repair)
  refine ⟨choose,ascend,fun G g d hc hd => ⟨hChoose G g d hc hd,fun p hp => ?_⟩⟩
  let x : AscendingInput := ⟨G,g,d,p,⟨hc,hd,hp⟩⟩
  obtain ⟨r,hr,hResidue,hMin,hBound,hCost⟩ := hSelect G g d p x.valid
  let s : PassEntry := ⟨x,r,hr,hMin⟩
  have hCtx := ascendingContext.runs x
  have hInit : init.runs x.word s.word := Machine.runs_pairOutput _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord x.word) hCtx) hResidue
  have hSetup := Machine.runs_compose _ _ _ _ _ hInit (setupPass.runs s)
  rcases hRun s.initialPrefix rfl with ⟨T,w,hT,hViol,hLoop⟩ | ⟨e,hX,hI,hR,hLoop⟩
  · have hReply := Machine.runs_compose _ _ _ _ _ hSetup hLoop
    have hPacket := Machine.runs_pairOutput _ _ _ _ _ hCtx hReply
    exact Or.inl ⟨T,w,hT,hViol,Machine.runs_compose _ _ _ _ _ hPacket (finish_violation repair x w)⟩
  · have hE : e.i = e.x.p.count := by simpa only [hX] using hI
    have hHist := e.hist
    rw [hE] at hHist
    have hReset : e.x.climb.resetCost e.t e.x.p.count ≤ e.x.G.dot e.x.d e.x.climb.x/10^58 := by
      have hAux (z : AscendingInput) (t : Trace z.G) (hz : z = x) (hRes : t.residue = r)
          (h : z.climb.history t z.p.count) :
          z.climb.resetCost t z.p.count ≤ z.G.dot z.d z.climb.x/10^58 := by
        subst z
        exact (hCost t _ le_rfl hRes h).trans hBound
      exact hAux e.x e.t hX hR hHist
    obtain ⟨H,hBuy,hH,hPrice⟩ := hRepair e.x.G e.x.g e.x.d e.x.p e.t e.x.valid e.plan hHist hReset
    have hRepair' : repair.runs (frameWord (graphWord e.x.G) (frameWord (guideWord e.x.d)
        (frameWord (setWord e.B) (setWord (e.x.climb.reserve e.i e.B))))) (setWord H) := by
      unfold PrefixInput.B
      rw [hE]
      exact hBuy
    have hReply := Machine.runs_compose _ _ _ _ _ hSetup hLoop
    have hCtx' : context.runs x.word e.x.context := by rw [hX]; exact hCtx
    have hFinish := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hCtx' hReply)
      (finish_purchase repair e H hRepair')
    have hWhole : ∃ H : Edges e.x.G, e.x.G.integral H ∧ ascend.runs x.word (true :: setWord H) ∧
        (e.x.G.cost e.x.d H : ℝ) ≤ 2*e.x.G.gridWeight e.x.d e.x.p - beta/3*e.x.G.largeWeight e.x.d e.x.p +
          e.x.G.dot e.x.d e.x.climb.x/10^58 + 10^33*e.x.G.excessD e.x.d e.x.p e.x.climb.x/rho := ⟨H,hH,hFinish,hPrice⟩
    rw [hX] at hWhole
    exact Or.inr hWhole

end WeightedECSS
