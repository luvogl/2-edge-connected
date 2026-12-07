module

public import Solution.Flow.MixtureMachine
public import Solution.Optimization.BidirectedEncoding
import all Solution.Packing.Existence
import Solution.Flow.EnteringArcs
import Solution.Graph.FreeEncoding
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Read the rational capacities, root, and zero-cost flow LP used for packing. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

@[expose] def Graph.packingNetwork (G : Graph) (r : V G) : RootedPurchaseNetwork := G.bidirectedPurchase r univ ∅

@[expose] def Graph.packingCapacities (G : Graph) (g : Guide G) (i : Fin (G.m+G.m)) : ℚ :=
  if (G.bidirectedArc i).1 ∈ G.free then 1 else g (G.bidirectedArc i).1

lemma Graph.packingCapacities_feasible (G : Graph) (r : V G) (g : Guide G) (hx : G.cutFeasible (realPoint g)) :
    (G.packingNetwork r).feasible (G.packingCapacities g) := by
  constructor
  · intro a
    simpa only [Graph.packingNetwork,Graph.bidirectedPurchase,Graph.packingCapacities,mem_univ,decide_true,ite_true,guideCapacity] using
      guideCapacity_box G g hx (G.bidirectedArc a).1
  · intro U hU hr
    have hh := guideCapacity_cut G g hx U ⟨hU,fun he => hr (he.symm ▸ mem_univ r)⟩
    have he : directedCutValue (G.packingNetwork r).tail (G.packingNetwork r).head (G.packingCapacities g) U =
        ∑ e ∈ G.cut univ U, guideCapacity G g e := by
      rw [← directedCutValue_of_edge_caps G (guideCapacity G g) U]
      unfold directedCutValue
      exact Fintype.sum_equiv G.bidirectedArc _ _ (fun _ => rfl)
    rw [he]
    exact hh

private noncomputable def installRoot : Machine :=
  let root := Machine.keepFrameContext
  let network := Machine.takeFramePayload
  let dimensions := network.compose Machine.keepFrameContext
  let tail := network.compose Machine.takeFramePayload
  let params := tail.compose Machine.keepFrameContext
  let demand := params.compose Machine.takeFramePayload
  let table := tail.compose Machine.takeFramePayload
  dimensions.pairOutput ((root.pairOutput demand).pairOutput table)

private lemma runs_installRoot (N : RootedPurchaseNetwork) (r : Fin N.n) :
    installRoot.runs (frameWord (natWord r.val) N.word) ({N with root := r} : RootedPurchaseNetwork).word := by
  let R := natWord r.val
  let dims := frameWord (List.replicate N.n true) (List.replicate N.m true)
  let params := frameWord (natWord N.root.val) (ratWord N.demand)
  let rows := wordBatch (List.ofFn N.row)
  let tail := frameWord params rows
  let input := frameWord R N.word
  have hr := Machine.runs_keepFrameContext R N.word
  have hn := Machine.runs_takeFramePayload R N.word
  have hd := Machine.runs_compose _ _ _ _ _ hn (Machine.runs_keepFrameContext dims tail)
  have ht := Machine.runs_compose _ _ _ _ _ hn (Machine.runs_takeFramePayload dims tail)
  have hP := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_keepFrameContext params rows)
  have hD := Machine.runs_compose _ _ _ _ _ hP (Machine.runs_takeFramePayload (natWord N.root.val) (ratWord N.demand))
  have hRows := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_takeFramePayload params rows)
  exact Machine.runs_pairOutput _ _ input _ _ hd (Machine.runs_pairOutput _ _ input _ _
    (Machine.runs_pairOutput _ _ input _ _ hr hD) hRows)

private lemma guideWord_flat (G : Graph) (g : Guide G) : guideWord g = (List.ofFn g).flatMap ratWord := by
  simp only [guideWord,List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq]

private noncomputable def packingCapacityAt : Machine :=
  let i := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let free := args.compose Machine.keepFrameContext
  let guide := args.compose Machine.takeFramePayload
  let isFree := (i.pairOutput free).compose Machine.bitAt
  let value := (i.pairOutput guide).compose Machine.ratWordAt
  isFree.chooseQuery (Machine.mapWord (fun _ => []) (ratWord 1)) value

private lemma runs_packingCapacityAt (G : Graph) (g : Guide G) (tail : Word) (e : E G) :
    packingCapacityAt.runs (frameWord (List.replicate e.val true) (frameWord (setWord G.free) (guideWord g ++ tail)))
      (ratWord (guideCapacity G g e)) := by
  let i := List.replicate e.val true
  let free := setWord G.free
  let dataWord := guideWord g ++ tail
  let args := frameWord free dataWord
  let w := frameWord i args
  have hi := Machine.runs_keepFrameContext i args
  have ha := Machine.runs_takeFramePayload i args
  have hf := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext free dataWord)
  have hd := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload free dataWord)
  have hBit := Machine.runs_bitAt free e.val (by simp [free,setWord])
  simp only [free,setWord,List.getElem_ofFn,Fin.eta] at hBit
  have hFree := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hf) hBit
  have hVal := Machine.runs_ratWordAt (List.ofFn g) tail e.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta,← guideWord_flat G g] at hVal
  have hg := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hd) hVal
  have hOne := Machine.runs_mapWord (fun _ => []) (ratWord 1) w
  rw [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at hOne
  exact Machine.runs_chooseQuery _ _ _ hFree
    (fun h => by simpa only [guideCapacity,ite_eq_left (of_decide_eq_true h)] using hOne)
    (fun h => by simpa only [guideCapacity,ite_eq_right (of_decide_eq_false h)] using hg)

noncomputable def Machine.preparePacking : Machine :=
  let graph := Machine.graphPrefix
  let count := Machine.edgeCount
  let guide := Machine.dropGraph
  let root := (count.pairOutput guide).compose Machine.dropRatWords
  let allowed := count
  let paid := count.compose (Machine.mapWord (fun _ => [false]) [])
  let dataWord := graph.pairOutput (allowed.pairOutput paid)
  let initial := dataWord.compose Machine.encodeBidirectedPurchase
  let network := (root.pairOutput initial).compose installRoot
  let side := (count.pairOutput (Machine.graphFreeMask.pairOutput guide)).compose (Machine.indexedBatch packingCapacityAt)
  (graph.pairOutput root).pairOutput (network.pairOutput (side.concatOutput side))

theorem Machine.runs_preparePacking (G : Graph) (g : Guide G) (r : V G) :
    let N := G.packingNetwork r
    Machine.preparePacking.runs (graphWord G ++ guideWord g ++ natWord r.val)
      (frameWord (frameWord (graphWord G) (natWord r.val)) (frameWord N.word (N.capacityWord (G.packingCapacities g)))) := by
  let N := G.packingNetwork r
  let tail := natWord r.val
  let dataWord := guideWord g ++ tail
  let input := graphWord G ++ dataWord
  let m := List.replicate G.m true
  have hg := Machine.runs_graphPrefix G dataWord
  have hm := Machine.runs_edgeCount G dataWord
  have hd := Machine.runs_dropGraph G dataWord
  have hRoot := Machine.runs_dropRatWords (List.ofFn g) tail G.m (by simp)
  have hNil : (List.ofFn g).drop G.m = [] := List.drop_eq_nil_of_le (by simp)
  simp only [hNil,List.flatMap_nil,List.nil_append,← guideWord_flat G g] at hRoot
  have hr := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hm hd) hRoot
  have ht : m = setWord (univ : Edges G) := by simp [m,setWord]
  have hPaid₀ := Machine.runs_mapWord (fun _ => [false]) [] m
  simp only [m,← List.map_eq_flatMap,List.map_replicate,List.append_nil] at hPaid₀
  have hPaid : (Machine.mapWord (fun _ => [false]) []).runs m (setWord (∅ : Edges G)) := by
    simpa only [setWord,notMem_empty,decide_false,List.ofFn_const] using hPaid₀
  have hCost := Machine.runs_compose _ _ _ _ _ hm hPaid
  have hDim : Machine.edgeCount.runs input (setWord (univ : Edges G)) := ht ▸ hm
  have hInit := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hg (Machine.runs_pairOutput _ _ input _ _ hDim hCost))
    (Machine.runs_encodeBidirectedPurchase G (Nat.zero_lt_of_lt r.isLt) univ ∅)
  have hNetwork := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hr hInit)
    (runs_installRoot (G.bidirectedPurchase ⟨0,Nat.zero_lt_of_lt r.isLt⟩ univ ∅) r)
  have hNetworkEq : ({G.bidirectedPurchase ⟨0,Nat.zero_lt_of_lt r.isLt⟩ univ ∅ with root := r} :
      RootedPurchaseNetwork) = N := by rfl
  rw [hNetworkEq] at hNetwork
  have hFree := Machine.runs_graphFreeMask G dataWord
  have hBatch := Machine.runs_indexedBatch packingCapacityAt G.m (frameWord (setWord G.free) dataWord) _ (runs_packingCapacityAt G g tail)
  have hb := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hm (Machine.runs_pairOutput _ _ input _ _ hFree hd)) hBatch
  have hSide := Machine.runs_concatOutput _ _ input _ _ hb hb
  have hWord : (List.ofFn fun e : E G => ratWord (guideCapacity G g e)).flatten ++
      (List.ofFn fun e : E G => ratWord (guideCapacity G g e)).flatten = N.capacityWord (G.packingCapacities g) := by
    change _ = (List.ofFn ((guideCapacity G g ∘ Prod.fst) ∘ G.bidirectedArc)).flatMap ratWord
    rw [G.ofFn_bidirectedArc (guideCapacity G g ∘ Prod.fst)]
    simp only [List.flatMap_def,List.map_append,List.flatten_append,List.map_ofFn,Function.comp_def]
  rw [hWord] at hSide
  have h := Machine.runs_pairOutput _ _ input _ _ (Machine.runs_pairOutput _ _ input _ _ hg hr)
    (Machine.runs_pairOutput _ _ input _ _ hNetwork hSide)
  simpa only [Machine.preparePacking,input,dataWord,List.append_assoc,tail,N] using h

end BoundedWeights
