module

public import Solution.Optimization.RootedSpanningTree
public import Solution.Graph.RepriceEncoding
import Solution.Graph.ForestScanMachine
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.MaskOperations
import Solution.Machines.WordTransforms

/-! Serialize and solve the unit-demand network, then project its optimum to a forest. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

private def useUnitDemand : Machine :=
  let input := Machine.identityWord
  let dimensions := Machine.keepFrameContext
  let tail := Machine.takeFramePayload
  let root := (tail.compose Machine.keepFrameContext).compose Machine.keepFrameContext
  let rows := tail.compose Machine.takeFramePayload
  let one := (WordQuery.const (fun w : Word => w) (ratWord 1)).machine
  input.compose (dimensions.pairOutput ((root.pairOutput one).pairOutput rows))

private lemma runs_useUnitDemand (N : RootedPurchaseNetwork) :
    useUnitDemand.runs N.word ({ N with demand := 1 } : RootedPurchaseNetwork).word := by
  let dims := frameWord (List.replicate N.n true) (List.replicate N.m true)
  let params := frameWord (natWord N.root.val) (ratWord N.demand)
  let rows := wordBatch (List.ofFn N.row)
  let tail := frameWord params rows
  have ht := Machine.runs_takeFramePayload dims tail
  have hp := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_keepFrameContext params rows)
  have hr := Machine.runs_compose _ _ _ _ _ hp
    (Machine.runs_keepFrameContext (natWord N.root.val) (ratWord N.demand))
  have hs := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_takeFramePayload params rows)
  have ho := (WordQuery.const (fun w : Word => w) (ratWord 1)).runs N.word
  have h := Machine.runs_pairOutput _ _ N.word _ _ (Machine.runs_keepFrameContext dims tail)
    (Machine.runs_pairOutput _ _ N.word _ _ (Machine.runs_pairOutput _ _ N.word _ _ hr ho) hs)
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_identityWord N.word) h

def Machine.projectArcs : Machine :=
  Machine.frameCountedPrefix.compose (Machine.zipMasks (· || ·))

theorem Machine.runs_projectArcs (G : Graph) (A : Arcs G) :
    Machine.projectArcs.runs (frameWord (List.replicate G.m true) (G.arcsWord A)) (setWord (A.image Prod.fst)) := by
  let L : Edges G := univ.filter fun e => (e,false) ∈ A
  let R : Edges G := univ.filter fun e => (e,true) ∈ A
  have hSplit : G.arcsWord A = setWord L ++ setWord R := rfl
  have hUnion : List.zipWith (· || ·) (setWord L) (setWord R) = setWord (A.image Prod.fst) := by
    apply zipMasks_setWord
    intro e
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq,L,R,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro (h | h)
      · exact ⟨(e,false),h,rfl⟩
      · exact ⟨(e,true),h,rfl⟩
    · rintro ⟨⟨f,b⟩,h,rfl⟩
      cases b
      · exact Or.inl h
      · exact Or.inr h
  rw [hSplit,← hUnion]
  exact Machine.runs_compose _ _ _ _ _
    (by simpa only [setWord,List.length_ofFn] using Machine.runs_frameCountedPrefix (setWord L) (setWord R))
    (Machine.runs_zipMasks _ _ _ (by simp only [setWord,List.length_ofFn]))

/-- Input fields are the graph, the new prices, the allowed edges, and the initial forest. -/
def Machine.minimumSpanning : Machine :=
  let graph := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let weights := rest.compose Machine.keepFrameContext
  let masks := rest.compose Machine.takeFramePayload
  let allowed := masks.compose Machine.keepFrameContext
  let initial := masks.compose Machine.takeFramePayload
  let allEdges := graph.compose Machine.edgeCount
  let repriced := (graph.pairOutput weights).compose Machine.repriceGraph
  let network := ((repriced.pairOutput (allowed.pairOutput allEdges)).compose
    Machine.encodeBidirectedPurchase).compose useUnitDemand
  let p := network.compose Machine.minimumRootedPurchase
  let chosen := (allEdges.pairOutput p).compose Machine.projectArcs
  (graph.pairOutput (chosen.pairOutput initial)).compose Machine.forestScan

theorem Machine.runs_minimumSpanning (G : Graph) (hn : 0 < G.n) (S F : Edges G) (w : E G → ℚ)
    (hw : ∀ e, 0 ≤ w e) (hF : G.forest F) (hFS : F ⊆ S) (hZero : ∀ e ∈ F, w e = 0)
    (hTree : ∃ T, G.tree T ∧ T ⊆ S) :
    ∃ T, Machine.minimumSpanning.runs
        (frameWord (graphWord G) (frameWord (vectorWord w) (frameWord (setWord S) (setWord F)))) (setWord T) ∧
      G.tree T ∧ F ⊆ T ∧ T ⊆ S ∧ ∀ U, G.tree U → U ⊆ S → (∑ e ∈ T, w e) ≤ ∑ e ∈ U, w e := by
  let r : V G := ⟨0,hn⟩
  let N := G.spanningNetwork S w r
  obtain ⟨U,hU,hUS⟩ := hTree
  obtain ⟨p,hp,hBinary,hOpt,hRun⟩ := Machine.runs_minimumRootedPurchase N
    ⟨G.spanningPoint U r,G.spanningPoint_feasible hU hUS w r⟩
  let A := G.spanningArcs p
  let T := G.forestScan (A.image Prod.fst) F
  refine ⟨T,?_,G.minimum_spanning_scan hF hFS hw hZero r hp hBinary hOpt⟩
  let masks := frameWord (setWord S) (setWord F)
  let rest := frameWord (vectorWord w) masks
  let input := frameWord (graphWord G) rest
  let G' := G.reprice w hw
  have hg := Machine.runs_keepFrameContext (graphWord G) rest
  have hr := Machine.runs_takeFramePayload (graphWord G) rest
  have hw' := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext (vectorWord w) masks)
  have hm := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_takeFramePayload (vectorWord w) masks)
  have hs := Machine.runs_compose _ _ _ _ _ hm (Machine.runs_keepFrameContext (setWord S) (setWord F))
  have hf := Machine.runs_compose _ _ _ _ _ hm (Machine.runs_takeFramePayload (setWord S) (setWord F))
  have hc := Machine.runs_compose _ _ _ _ _ hg
    (by simpa only [List.append_nil] using Machine.runs_edgeCount G [])
  have hall : Machine.runs (Machine.keepFrameContext.compose Machine.edgeCount) input (setWord (univ : Edges G)) := by
    simpa only [setWord,mem_univ,decide_true,List.ofFn_const] using hc
  have hreprice := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hg hw')
    (Machine.runs_repriceGraph G w hw)
  have hbid := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ hreprice (Machine.runs_pairOutput _ _ input _ _ hs hall))
    (Machine.runs_encodeBidirectedPurchase G' hn S univ)
  have hN : ({ G'.bidirectedPurchase r S univ with demand := 1 } : RootedPurchaseNetwork) = N := by
    simp only [N,Graph.spanningNetwork,Graph.bidirectedPurchase,mem_univ,ite_true]
    rfl
  have hnet := Machine.runs_compose _ _ _ _ _ hbid (runs_useUnitDemand (G'.bidirectedPurchase r S univ))
  rw [hN] at hnet
  have hPaid := Machine.runs_compose _ _ _ _ _ hnet hRun
  have hArc (i : Fin (G.m+G.m)) : (0 < p i) ↔ G.bidirectedArc i ∈ A := by
    simp only [A,Graph.spanningArcs,mem_filter,mem_univ,true_and,Equiv.symm_apply_apply]
  have hEq : (List.ofFn fun i => decide (0 < p i)) = (List.ofFn fun i => decide (G.bidirectedArc i ∈ A)) :=
    congrArg List.ofFn (funext fun i => decide_eq_decide.mpr (hArc i))
  have hSplit : (List.ofFn fun i => decide (G.bidirectedArc i ∈ A)) = G.arcsWord A := by
    change (List.ofFn ((fun a => decide (a ∈ A)) ∘ G.bidirectedArc)) = _
    rw [G.ofFn_bidirectedArc (fun a => decide (a ∈ A))]
    unfold Graph.arcsWord
    congr 1 <;> apply congrArg List.ofFn <;> funext e <;>
      exact decide_eq_decide.mpr (by simp only [mem_filter,mem_univ,true_and])
  rw [hEq,hSplit] at hPaid
  have ha := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hc hPaid) (Machine.runs_projectArcs G A)
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ hg (Machine.runs_pairOutput _ _ input _ _ ha hf))
    (Machine.runs_forestScan G (A.image Prod.fst) F)

end BoundedWeights
