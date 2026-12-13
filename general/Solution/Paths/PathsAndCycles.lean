module

public import Solution.Paths.OpenDeferrals
public import Solution.Paths.PieceBatch
public import Solution.Paths.PieceCosts
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.MaskOperations
import Mathlib.Tactic

/-! The two path-and-cycle purchases share a certificate between pieces. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

private noncomputable def betweenOnWorkingInput : Machine :=
  let fields := (Machine.frameField 0).pairOutput ((Machine.frameField 3).pairOutput
    ((Machine.frameField 4).pairOutput ((Machine.frameField 5).pairOutput (Machine.dropFrameFields 6))))
  fields.compose Machine.betweenPurchase

private theorem runs_betweenOnWorkingInput (G : Graph) (g : Guide G) (P J X : Edges G)
    (hD : ∀ v, G.degree (P ∪ J) v ≤ 2) (hloop : ∀ e ∈ P ∪ J, (G.ends e).1 ≠ (G.ends e).2) :
    betweenOnWorkingInput.runs (workingInput G g P J X) (setWord (G.betweenPurchase P J X)) := by
  let fields := [graphWord G,guideWord g,setWord P,setWord J,setWord (P ∪ J),pieceRowsWord G P J]
  let w := workingInput G g P J X
  have hg := Machine.runs_frameField fields (setWord X) 0 (by simp [fields])
  have hj := Machine.runs_frameField fields (setWord X) 3 (by simp [fields])
  have ht := Machine.runs_frameField fields (setWord X) 4 (by simp [fields])
  have hr := Machine.runs_frameField fields (setWord X) 5 (by simp [fields])
  have hx := Machine.runs_dropFrameFields fields (setWord X) 6 (by simp [fields])
  change (Machine.frameField 0).runs w (graphWord G) at hg
  change (Machine.frameField 3).runs w (setWord J) at hj
  change (Machine.frameField 4).runs w (setWord (P ∪ J)) at ht
  change (Machine.frameField 5).runs w (pieceRowsWord G P J) at hr
  change (Machine.dropFrameFields 6).runs w (setWord X) at hx
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hg
    (Machine.runs_pairOutput _ _ w _ _ hj (Machine.runs_pairOutput _ _ w _ _ ht
      (Machine.runs_pairOutput _ _ w _ _ hr hx)))) (Machine.runs_betweenPurchase G P J X hD hloop)

private noncomputable def combineWorkingPurchases : Machine :=
  let W := Machine.keepFrameContext
  let openParts := Machine.takeFramePayload
  let H := openParts.compose (Machine.frameField 0)
  let A := openParts.compose (Machine.frameField 1)
  let B := openParts.compose (Machine.dropFrameFields 2)
  let join (M N : Machine) := (M.pairOutput N).compose (Machine.zipMasks Bool.or)
  (join W H).concatOutput (join (join W A) B)

private theorem runs_combineWorkingPurchases (G : Graph) (W H A B : Edges G) :
    combineWorkingPurchases.runs (frameWord (setWord W) (piecePurchasesWord H A B))
      (setWord (W ∪ H) ++ setWord ((W ∪ A) ∪ B)) := by
  let rest := piecePurchasesWord H A B
  let w := frameWord (setWord W) rest
  have hW := Machine.runs_keepFrameContext (setWord W) rest
  have hrest := Machine.runs_takeFramePayload (setWord W) rest
  have hh := Machine.runs_compose _ _ _ _ _ hrest (Machine.runs_frameField [setWord H,setWord A] (setWord B) 0 (by simp))
  have ha := Machine.runs_compose _ _ _ _ _ hrest (Machine.runs_frameField [setWord H,setWord A] (setWord B) 1 (by simp))
  have hb := Machine.runs_compose _ _ _ _ _ hrest (Machine.runs_dropFrameFields [setWord H,setWord A] (setWord B) 2 (by simp))
  have hjoin (M N : Machine) (D E : Edges G) (hD : M.runs w (setWord D)) (hE : N.runs w (setWord E)) :
      ((M.pairOutput N).compose (Machine.zipMasks Bool.or)).runs w (setWord (D ∪ E)) := by
    have hz := Machine.runs_zipMasks Bool.or (setWord D) (setWord E) (by simp [setWord])
    rw [zipMasks_setWord Bool.or D E (D ∪ E) (by simp [Bool.decide_or])] at hz
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hD hE) hz
  exact Machine.runs_concatOutput _ _ w _ _ (hjoin _ _ W H hW hh) (hjoin _ _ (W ∪ A) B (hjoin _ _ W A hW ha) hb)

noncomputable def Machine.pathsAndCycles : Machine :=
  Machine.prepareWorkingInput.compose ((betweenOnWorkingInput.pairOutput Machine.openPiecePurchase).compose combineWorkingPurchases)

set_option maxHeartbeats 850000 in
theorem paths_and_cycles : ∃ M : Machine, ∀ (G : Graph) (y : Guide G)
    (F X R J : Edges G) (U : Finset (Shore G)), G.provisional F X R J U →
    (∀ e ∈ X, 0 ≤ y e) →
    let k := (G.components F).card
    let p := (G.openPieces (F \ R) J).card
    let v₂ := G.twoCycleCount (F \ R) J
    let Q := G.nonterminalMass F X U (realPoint y)
    ∃ H A, M.runs (graphWord G ++ guideWord y ++ setWord F ++ setWord X ++
        setWord R ++ setWord J ++ familyWord U) (setWord H ++ setWord A) ∧
      G.chainPurchase F X R J H ∧ G.chainPurchase F X R J A ∧
      (∀ e ∈ G.localDeferrals F X H, G.consecutive F J e) ∧
      (∀ S, (G.cut (F ∪ A) S).card = 1 →
        let D := G.openCrossings F X J A S
        D.Nonempty → (G.cut ((F \ R) ∪ J) S).card = 1 ∧ G.mass (realPoint y) D < tinyT) ∧
      H.card ≤ 2*k + 14*p ∧
      (A.card : ℝ) ≤ 2*k - ((k : ℝ) - v₂)/10 + 15*p + Q/tinyT := by
  refine ⟨Machine.pathsAndCycles,?_⟩
  intro G y F X R J U h hy
  let P := F \ R
  let I := G.usedOpenPieces P J
  let W := G.betweenPurchase P J X
  have hy' (e : E G) (he : e ∈ X) : 0 ≤ realPoint y e := by
    change (0 : ℝ) ≤ (y e : ℝ)
    exact_mod_cast hy e he
  have hD := h.2.2.2.2.2.2.2
  have hloop : ∀ f ∈ P ∪ J, (G.ends f).1 ≠ (G.ends f).2 := fun _ hf => G.provisional_loopless h hf
  obtain ⟨H,A,B,hS,hM⟩ := Machine.runs_openPiecePurchase G y F X R J U h hy'
  let H' := W ∪ I.biUnion H
  let A' := (W ∪ I.biUnion A) ∪ I.biUnion B
  have hP (C : Shore G) (hc : C ∈ I) : PieceGuarantees G y F P J X C (H C) (A C) (B C) :=
    (hS C hc).guarantees h hy' hc
  have hW := G.betweenPurchase_subset h
  have hHW : W ⊆ H' := subset_union_left
  have hAW : W ⊆ A' := (subset_union_left : W ⊆ W ∪ I.biUnion A).trans subset_union_left
  have hH (C : Shore G) (hc : C ∈ I) : H C ⊆ H' := (subset_biUnion_of_mem H hc).trans subset_union_right
  have hA (C : Shore G) (hc : C ∈ I) : A C ⊆ A' :=
    (subset_biUnion_of_mem A hc).trans ((subset_union_right : I.biUnion A ⊆ W ∪ I.biUnion A).trans subset_union_left)
  have hB (C : Shore G) (hc : C ∈ I) : B C ⊆ A' := (subset_biUnion_of_mem B hc).trans subset_union_right
  have hHX : H' ⊆ X := union_subset hW (biUnion_subset.mpr fun C hc => (hP C hc).ordinary_subset.trans (filter_subset _ _))
  have hAX : A' ⊆ X := union_subset
    (union_subset hW (biUnion_subset.mpr fun C hc => (hP C hc).saving_subset.trans (filter_subset _ _)))
    (biUnion_subset.mpr fun C hc => (hP C hc).heavy_subset.trans ((filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))))
  have liftLocal (C : Shore G) (D K : Edges G) (h : D ⊆ K) : G.internal P C ∪ D ⊆ F ∪ K :=
    union_subset ((filter_subset _ _).trans (sdiff_subset.trans subset_union_left)) (h.trans subset_union_right)
  have hHC := G.working_purchase_spec h hHW hHX (by
    intro C hc e he
    exact ((mem_sdiff.mp he).2 (hH C hc ((hP C hc).ordinary_connectors (mem_sdiff.mp he).1))).elim)
  have hAC := G.working_purchase_spec h hAW hAX (by
    intro C hc e he
    have hm : e ∈ G.internal J C \ A C := mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,fun ha => (mem_sdiff.mp he).2 (hA C hc ha)⟩
    exact G.robust_mono (liftLocal C (A C) A' (hA C hc)) ((hP C hc).saving_protected e (mem_union_right _ hm)))
  have hDef := G.ordinary_open_deferrals h hHC (by
    intro C hc e he
    exact G.robust_mono (liftLocal C (H C) H' (hH C hc)) ((hP C hc).ordinary_protected e he))
  have hCross := G.saving_open_deferrals h hy' hAC H A B hP hA hB
  have hCost := G.working_purchases_budget h hy' H A B hP
  have hw := Machine.runs_prepareWorkingInput G y F X R J U hD hloop
  have hBetween := runs_betweenOnWorkingInput G y P J X hD hloop
  have hCombined := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hBetween hM)
    (runs_combineWorkingPurchases G W (I.biUnion H) (I.biUnion A) (I.biUnion B))
  exact ⟨H',A',Machine.runs_compose _ _ _ _ _ hw hCombined,hHC,hAC,hDef,hCross,hCost.1,hCost.2⟩

end WeightedECSS
