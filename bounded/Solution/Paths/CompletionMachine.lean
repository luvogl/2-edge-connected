module

public import Solution.Paths.ChainLinkMachine
public import Solution.Rounding.OracleRegime
import Solution.Graph.ExteriorEncoding
import Solution.Machines.Composition
import Solution.Machines.MaskOperations
import Solution.Machines.WordTransforms
import Solution.Paths.BranchCost
import Solution.Paths.LayerStates
import Solution.Paths.ResidualMachine
import Solution.Paths.SparseMachine

/-! Prepare a path outcome with sparse and chain links, then complete the residual instance. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.OracleInput

open Graph

private abbrev PathInput := (a : OracleInput) × Edges a.G

private def pathWord (x : PathInput) : Word := frameWord (setWord x.2) x.1.word

private def graphField : WordQuery pathWord (fun x => graphWord x.1.G) :=
  (WordQuery.id pathWord).right.pipe (graph.reindex Sigma.fst)

private def pathFree : WordQuery pathWord (fun x => setWord x.1.G.free) :=
  (WordQuery.id pathWord).right.pipe (freeMask.reindex Sigma.fst)

private def pathMask : WordQuery pathWord (fun x => setWord (x.1.G.free ∪ x.2)) :=
  pathFree.unionMask (WordQuery.id pathWord).left

private def pathGraph : WordQuery pathWord (fun x => markedInput ⟨x.1.G,x.1.G.free ∪ x.2⟩) :=
  graphField.pair pathMask

private def chainInputs (t : ℕ) (ht : 0 < t) :
    WordQuery pathWord (fun x => (ChainInput.mk x.1.G (x.1.G.free ∪ x.2) (chainList (x.1.G.free ∪ x.2) t)).word) :=
  pathGraph.pair (pathGraph.mapOutput (Machine.pathChainList t ht) fun x => Machine.runs_pathChainList x.1.G _ t ht)

private def sparseInputs : WordQuery pathWord (fun x =>
    graphWord x.1.G ++ setWord (x.1.G.free ∪ x.2) ++ setWord (x.1.G.exterior (x.1.G.free ∪ x.2))) :=
  let X := pathGraph.mapOutput Machine.graphExterior fun x => Machine.runs_graphExterior x.1.G _
  (graphField.append pathMask).append X

private def preparePath (t : ℕ) (ht : 0 < t) : Machine :=
  let sparse := sparseInputs.machine.compose Machine.sparseLinks
  let chains := (chainInputs t ht).machine.compose ChainInput.selectChainLinks
  let withSparse := (pathMask.machine.pairOutput sparse).compose (Machine.zipMasks (· || ·))
  (withSparse.pairOutput chains).compose (Machine.zipMasks (· || ·))

private lemma runs_preparePath (a : OracleInput) (K : ℚ) (hx : a.G.pathContext K (realPoint a.guide))
    (M : Edges a.G) (hp : a.G.pathOutcome (a.G.free ∪ M)) (ht : 0 < layers K) :
    let P := a.G.free ∪ M
    ∃ C Y B, a.G.chainCover P C (layers K) ∧ a.G.sparse P (a.G.exterior P) Y ∧ a.G.chainLinks P C B ∧
      (preparePath (layers K) ht).runs (pathWord ⟨a,M⟩) (setWord (P ∪ Y ∪ B)) := by
  let P := a.G.free ∪ M
  let C := chainList P (layers K)
  have hCover := chainList_cover a.G K _ hx P hp _ ht
  obtain ⟨Y,hY,_,hSparse⟩ := Machine.runs_sparseLinks a.G P (a.G.exterior P) hp.2.2 Subset.rfl
  obtain ⟨B,hB,hPick⟩ := ChainInput.runs_selectChainLinks ⟨a.G,P,C⟩ hp.2.2 _ hCover
  let z : PathInput := ⟨a,M⟩
  have hChain := Machine.runs_compose _ _ _ _ _ ((chainInputs (layers K) ht).runs z) hPick
  have hYRun := Machine.runs_compose _ _ _ _ _ (sparseInputs.runs z) hY
  have hPY := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ (pathWord z) _ _ (pathMask.runs z) hYRun)
    (Machine.runs_unionSetWord P Y)
  exact ⟨C.toFinset,Y,B,hCover,hSparse,hB,
    Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ (pathWord z) _ _ hPY hChain) (Machine.runs_unionSetWord (P ∪ Y) B)⟩

private abbrev PreparedInput := (x : PathInput) × Edges x.1.G

private def preparedWord (x : PreparedInput) : Word := frameWord (setWord x.2) (pathWord x.1)

private def residualArgs : WordQuery preparedWord (fun x => graphWord x.1.1.G ++ guideWord x.1.1.guide ++ setWord x.2) :=
  let fields := WordQuery.id preparedWord
  let g := fields.right.pipe (graphField.reindex Sigma.fst)
  let guide := fields.right.right.pipe (guideVector.reindex (fun x : PreparedInput => x.1.1))
  (g.append guide).append fields.left

private def finishPath : Machine :=
  let A := Machine.keepFrameContext
  let residual := residualArgs.machine.compose Machine.completeResidual
  let H := (A.pairOutput residual).compose (Machine.zipMasks (· || ·))
  let free := ((WordQuery.id preparedWord).right.pipe (pathFree.reindex Sigma.fst)).machine
  (H.pairOutput free).compose (Machine.zipMasks (fun x y => x && !y))

def completePath (K : ℚ) (hK : 1 ≤ K) : Machine :=
  let ht := (by decide : 0 < 3).trans_le (layers_at_least_three hK)
  (((preparePath (layers K) ht).pairOutput Machine.identityWord).compose finishPath)

theorem runs_completePath (a : OracleInput) (K : ℚ) (hK : 1 ≤ K) (hx : a.G.pathContext K (realPoint a.guide))
    (M : Edges a.G) (hp : a.G.pathOutcome (a.G.free ∪ M)) :
    ∃ H, (completePath K hK).runs (frameWord (setWord M) a.word) (setWord H) ∧ a.G.purchase H ∧
      (a.G.price H : ℝ) ≤ a.G.price M + (6*(K : ℝ)*(a.G.components (a.G.free ∪ M)).card +
        (4*(K : ℝ)*a.G.k/(layers K : ℝ) + 4*(K : ℝ)*a.G.slack (realPoint a.guide) +
          2*Real.sqrt (2*(K : ℝ)*a.G.k*((layers K : ℝ)+1)*a.G.delta (realPoint a.guide)*a.G.z (realPoint a.guide)))) := by
  let P := a.G.free ∪ M
  let ht := (by decide : 0 < 3).trans_le (layers_at_least_three hK)
  obtain ⟨C,Y,B,hC,hY,hB,hPrep⟩ := runs_preparePath a K hx M hp ht
  let A := P ∪ Y ∪ B
  have hFA : a.G.free ⊆ A := hp.1.trans (subset_union_left.trans subset_union_left)
  have hn : 0 < a.G.n := Nat.zero_lt_of_lt hx.1.2.1
  obtain ⟨S,_,hComplete,hCost,hFeas⟩ := Machine.runs_completeResidual a.G hn a.guide A hx.1.2.2.2.2 hFA
  let H := (A ∪ S) \ a.G.free
  have hUnion : a.G.free ∪ H = A ∪ S := union_sdiff_of_subset (hFA.trans subset_union_left)
  have hBuy : a.G.purchase H := ⟨fun e he => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp he).2⟩,hUnion.symm ▸ hFeas⟩
  refine ⟨H,?_,hBuy,complete_path_price a.G K _ hx M Y B S C hp hC hY hB hCost⟩
  let z : PreparedInput := ⟨⟨a,M⟩,A⟩
  have hInit := Machine.runs_pairOutput _ _ (pathWord ⟨a,M⟩) _ _ hPrep (Machine.runs_identityWord _)
  have hA := Machine.runs_keepFrameContext (setWord A) (pathWord ⟨a,M⟩)
  have hS := Machine.runs_compose _ _ _ _ _ (residualArgs.runs z) hComplete
  have hAS := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ (preparedWord z) _ _ hA hS)
    (Machine.runs_unionSetWord A S)
  have hFree := ((WordQuery.id preparedWord).right.pipe (pathFree.reindex Sigma.fst)).runs z
  have hFinish := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ (preparedWord z) _ _ hAS hFree)
    (Machine.runs_subtractSetWord (A ∪ S) a.G.free)
  exact Machine.runs_compose _ _ _ _ _ hInit hFinish

end BoundedWeights.OracleInput
