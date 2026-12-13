module

public import Solution.Paths.ChainCandidates
public import Solution.Paths.LongPurchase
public import Solution.Paths.HeavyCover
import Solution.Paths.LongInput
import Solution.Graph.Connectivity
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.MaskOperations
import Mathlib.Tactic

/-! Compute both purchases on an open chain and the additional heavy nonterminal witnesses. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

@[expose] def localChainInput (G : Graph) (g : Guide G) (F J X : Edges G) : Word :=
  frameFields [graphWord G,guideWord g,setWord F,setWord J] (setWord X)

structure LocalChainPurchases (G : Graph) (g : Guide G) (F J X H A B : Edges G) : Prop where
  ordinary_subset : H ⊆ J ∪ G.chainCandidates F J X false
  ordinary_connectors : J ⊆ H
  ordinary_bound : H.card ≤ 2*((G.components F).card-1)
  ordinary_protected : ∀ e ∈ G.chainCandidates F J X false, G.protectedLabel (F ∪ H) e
  saving_subset : A ⊆ J ∪ G.chainCandidates F J X true
  saving_connected : ∀ u v, G.joined (F ∪ A) u v
  saving_bound : (A.card : ℝ) ≤ ((G.components F).card : ℝ)-1+9*(G.components F).card/10+8
  saving_protected : ∀ e ∈ G.chainCandidates F J X true ∪ (J \ A), G.protectedLabel (F ∪ A) e
  heavy_subset : B ⊆ G.chainCandidates F J X false \ G.chainCandidates F J X true
  heavy_bound : (B.card : ℝ) ≤ (∑ e ∈ G.chainCandidates F J X false \ G.chainCandidates F J X true, realPoint g e)/tinyT
  heavy_cover : ∃ r : V G, G.ChainOrder (F ∪ J) r ∧
    ∀ p, (tinyT : ℝ) ≤ intervalMass (G.longLeft F J r false) (G.longRight F J r false)
      (G.chainCandidates F J X false \ G.chainCandidates F J X true) (realPoint g) p →
        p ∈ intervalUnion (G.longLeft F J r false) (G.longRight F J r false) B

noncomputable def Machine.localChainPurchase : Machine :=
  let graph := Machine.frameField 0
  let guide := Machine.frameField 1
  let F := Machine.frameField 2
  let J := Machine.frameField 3
  let X := Machine.dropFrameFields 4
  let base := graph.concatOutput (F.concatOutput J)
  let context := ((base.concatOutput X).compose Machine.longContext).compose Machine.keepFrameContext
  let args := context.pairOutput X
  let all := args.compose (Machine.chainCandidateMask false)
  let terminals := args.compose (Machine.chainCandidateMask true)
  let other := (all.pairOutput terminals).compose (Machine.zipMasks fun a b => a && !b)
  let ordinary := (base.concatOutput all).compose (Machine.longLabels false)
  let saving := (base.concatOutput terminals).compose (Machine.longLabels true)
  let heavy := (context.pairOutput (guide.pairOutput other)).compose Machine.heavyCover
  ordinary.pairOutput (saving.pairOutput heavy)

set_option maxHeartbeats 600000 in
theorem Machine.runs_localChainPurchase (G : Graph) (g : Guide G) (F J X : Edges G) (hT : G.tree (F ∪ J))
    (hp : G.paths (F ∪ J)) (hd : Disjoint F J) (hn : 0 < G.n) (hy : ∀ e ∈ X, 0 ≤ realPoint g e) :
    ∃ H A B, Machine.localChainPurchase.runs (localChainInput G g F J X)
      (frameFields [setWord H,setWord A] (setWord B)) ∧ LocalChainPurchases G g F J X H A B := by
  let fields := [graphWord G,guideWord g,setWord F,setWord J]
  let w := localChainInput G g F J X
  let L := G.chainCandidates F J X false
  let U := G.chainCandidates F J X true
  let V := L \ U
  have hg := Machine.runs_frameField fields (setWord X) 0 (by simp [fields])
  have hy' := Machine.runs_frameField fields (setWord X) 1 (by simp [fields])
  have hf := Machine.runs_frameField fields (setWord X) 2 (by simp [fields])
  have hj := Machine.runs_frameField fields (setWord X) 3 (by simp [fields])
  have hx := Machine.runs_dropFrameFields fields (setWord X) 4 (by simp [fields])
  change (Machine.frameField 0).runs w (graphWord G) at hg
  change (Machine.frameField 1).runs w (guideWord g) at hy'
  change (Machine.frameField 2).runs w (setWord F) at hf
  change (Machine.frameField 3).runs w (setWord J) at hj
  change (Machine.dropFrameFields 4).runs w (setWord X) at hx
  have hbase := Machine.runs_concatOutput _ _ w _ _ hg (Machine.runs_concatOutput _ _ w _ _ hf hj)
  obtain ⟨r,hO,hctx⟩ := Machine.runs_longContext G F J X hT hp hn
  let c := chainContextWord G F J r
  have hctx' := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hbase hx) (by
    simpa only [List.append_assoc] using hctx)
  have hC := Machine.runs_compose _ _ _ _ _ hctx' (Machine.runs_keepFrameContext c (setWord X))
  have hargs := Machine.runs_pairOutput _ _ w _ _ hC hx
  have hL := Machine.runs_compose _ _ _ _ _ hargs (Machine.runs_chainCandidateMask G F J X r false)
  have hU := Machine.runs_compose _ _ _ _ _ hargs (Machine.runs_chainCandidateMask G F J X r true)
  have hzip := Machine.runs_zipMasks (fun a b => a && !b) (setWord L) (setWord U) (by simp [setWord])
  rw [zipMasks_setWord (fun a b => a && !b) L U V (by simp [V,Bool.decide_and,decide_not])] at hzip
  have hV := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hL hU) hzip
  have hm : 1 ≤ (G.components F).card := card_pos.mpr ⟨G.component F r,(G.mem_components_iff _ _).mpr ⟨r,rfl⟩⟩
  have hLC (e : E G) (he : e ∈ L) := ((mem_filter.mp he).2).1
  have hUC (e : E G) (he : e ∈ U) := ((mem_filter.mp he).2).1
  have hterm (e : E G) (he : e ∈ U) := ((mem_filter.mp he).2).2 rfl
  obtain ⟨⟨H,hHs,hH,hHJ,hHb,hHp⟩,_⟩ := Machine.runs_longLabels G F J L hm hd hT hp hLC
  obtain ⟨A,hAs,hA,hAc,hAb,hAp⟩ := (Machine.runs_longLabels G F J U hm hd hT hp hUC).2 hterm
  obtain ⟨B,hBs,hB,hBc,hBb⟩ := Machine.runs_heavyCover G g V hT hO (fun e he => hy e (mem_filter.mp (mem_sdiff.mp he).1).1)
  have hO' := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hbase hL) (by simpa only [List.append_assoc] using hH)
  have hA' := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hbase hU) (by simpa only [List.append_assoc] using hA)
  have hB' := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hC
    (Machine.runs_pairOutput _ _ w _ _ hy' hV)) hB
  exact ⟨H,A,B,Machine.runs_pairOutput _ _ w _ _ hO' (Machine.runs_pairOutput _ _ w _ _ hA' hB'),
    ⟨hHs,hHJ,hHb,hHp,hAs,hAc,hAb,hAp,hBs,hBb,⟨r,hO,hBc⟩⟩⟩

end WeightedECSS
