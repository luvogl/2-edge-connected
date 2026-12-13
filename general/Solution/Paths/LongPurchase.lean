module

public import Solution.Paths.LongSavings
import Solution.Paths.ConnectorRemoval
import Solution.Paths.LongInput
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.MaskOperations
import Solution.Machines.UnaryArithmetic

/-! Return the ordinary purchase and the purchase that replaces shared connectors. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

private noncomputable def purchaseOrdinary : Machine :=
  let J := Machine.keepFrameContext.compose (Machine.frameField 3)
  (J.pairOutput Machine.takeFramePayload).compose (Machine.zipMasks Bool.or)

private theorem runs_purchaseOrdinary (G : Graph) (F J Y : Edges G) (r : V G) :
    purchaseOrdinary.runs (frameWord (chainContextWord G F J r) (setWord Y)) (setWord (J ∪ Y)) := by
  let c := chainContextWord G F J r
  let y := setWord Y
  let hFields := [List.replicate r.val true,graphWord G,setWord F,setWord J,setWord (F ∪ J)]
  have hj := Machine.runs_frameField hFields [] 3 (by simp [hFields])
  change (Machine.frameField 3).runs c (setWord J) at hj
  have hJ := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext c y) hj
  have h := Machine.runs_zipMasks Bool.or (setWord J) y (by simp [y,setWord])
  rw [zipMasks_setWord Bool.or J Y (J ∪ Y) (by simp [Bool.decide_or])] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hJ (Machine.runs_takeFramePayload c y)) h

private noncomputable def purchaseSaving : Machine :=
  let c := Machine.keepFrameContext
  let Y := Machine.takeFramePayload
  let m := c.compose Machine.longContextCount
  let width := m.compose (Machine.unaryLengthAffine 1 1)
  let nums := c.compose (Machine.chainNumbersTable true)
  let starts := (width.pairOutput (m.pairOutput (nums.pairOutput Y))).compose Machine.shortStartMask
  let pairs := (m.pairOutput starts).compose Machine.pairMask
  let removed := (c.pairOutput pairs).compose Machine.removedConnectorsMask
  let J := c.compose (Machine.frameField 3)
  let kept := (J.pairOutput removed).compose (Machine.zipMasks fun a b => a && !b)
  (kept.pairOutput Y).compose (Machine.zipMasks Bool.or)

set_option maxHeartbeats 600000 in
private theorem runs_purchaseSaving (G : Graph) {F J Y : Edges G} {r : V G} (hT : G.tree (F ∪ J))
    (hO : G.ChainOrder (F ∪ J) r) (hy : ∀ e ∈ Y, 2 ≤ (G.route (F ∪ J) e ∩ J).card) :
    purchaseSaving.runs (frameWord (chainContextWord G F J r) (setWord Y))
      (setWord ((J \ G.removedConnectors F J Y r) ∪ Y)) := by
  let c := chainContextWord G F J r
  let y := setWord Y
  let w := frameWord c y
  let R := G.removedConnectors F J Y r
  have hc := Machine.runs_keepFrameContext c y
  have hy' := Machine.runs_takeFramePayload c y
  have hm := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_longContextCount G F J r)
  have hz := Machine.runs_unaryLengthAffine 1 1 (List.replicate G.m true)
  simp only [List.length_replicate,Nat.mul_one] at hz
  have hw := Machine.runs_compose _ _ _ _ _ hm hz
  have hn := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_chainNumbersTable G hT hO true)
  have hargs := Machine.runs_pairOutput _ _ w _ _ hw (Machine.runs_pairOutput _ _ w _ _ hm
    (Machine.runs_pairOutput _ _ w _ _ hn hy'))
  have hs := Machine.runs_compose _ _ _ _ _ hargs (Machine.runs_shortStartMask G hT hO hy (G.m+1))
  have hp := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hm hs)
    (Machine.runs_pairMask G.m (J.card-1) (G.shortStarts F J Y r) (G.shortStarts_subset_range hT hO hy))
  have hR := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hc hp)
    (Machine.runs_removedConnectorsMask G hT hO hy)
  let fields := [List.replicate r.val true,graphWord G,setWord F,setWord J,setWord (F ∪ J)]
  have hJ := Machine.runs_frameField fields [] 3 (by simp [fields])
  change (Machine.frameField 3).runs c (setWord J) at hJ
  have hj := Machine.runs_compose _ _ _ _ _ hc hJ
  have hk := Machine.runs_zipMasks (fun a b => a && !b) (setWord J) (setWord R) (by simp [setWord])
  rw [zipMasks_setWord (fun a b => a && !b) J R (J \ R) (by simp [Bool.decide_and,decide_not])] at hk
  have hs := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hj hR) hk
  have hp := Machine.runs_zipMasks Bool.or (setWord (J \ R)) y (by simp [y,setWord])
  rw [zipMasks_setWord Bool.or (J \ R) Y ((J \ R) ∪ Y) (by simp [Bool.decide_or])] at hp
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hs hy') hp

noncomputable def Machine.longLabels (expanded : Bool) : Machine :=
  let cover := Machine.keepFrameContext.pairOutput (Machine.retainedIntervals expanded)
  Machine.longContext.compose (cover.compose (if expanded then purchaseSaving else purchaseOrdinary))

theorem Machine.runs_longLabels : ∀ (G : Graph) (F J X : Edges G),
    let n := (G.components F).card
    let input := graphWord G ++ setWord F ++ setWord J ++ setWord X
    1 ≤ n → Disjoint F J → G.tree (F ∪ J) → G.paths (F ∪ J) →
    (∀ e ∈ X, 2 ≤ (G.route (F ∪ J) e ∩ J).card) →
    (∃ H ⊆ J ∪ X, (Machine.longLabels false).runs input (setWord H) ∧ J ⊆ H ∧ H.card ≤ 2 * (n - 1) ∧
      ∀ e ∈ X, G.protectedLabel (F ∪ H) e) ∧
    ((∀ e ∈ X, G.localTerminals F e) →
      ∃ H ⊆ J ∪ X, (Machine.longLabels true).runs input (setWord H) ∧ (∀ v w, G.joined (F ∪ H) v w) ∧
        (H.card : ℝ) ≤ (n : ℝ) - 1 + 9 * n / 10 + 8 ∧
        ∀ e ∈ X ∪ (J \ H), G.protectedLabel (F ∪ H) e) := by
  intro G F J X n input hn hd hT hp hx
  obtain ⟨r,hO,hctx⟩ := Machine.runs_longContext G F J X hT hp (G.graph_size_of_components hn)
  let c := chainContextWord G F J r
  let w := frameWord c (setWord X)
  have hc := Machine.runs_keepFrameContext c (setWord X)
  constructor
  · let Y := G.retainedLongLabels F J X r false
    have hb := G.ordinary_long_bound hT hO hd hx
    have hcover := Machine.runs_pairOutput _ _ w _ _ hc (Machine.runs_retainedIntervals G X hT hO false)
    have h := Machine.runs_compose _ _ _ _ _ hctx (Machine.runs_compose _ _ _ _ _ hcover (runs_purchaseOrdinary G F J Y r))
    exact ⟨J ∪ Y,hb.1,h,hb.2⟩
  · intro ht
    let Y := G.retainedLongLabels F J X r true
    have hsub := (G.retainedLongLabels_spec F J X r true).1
    have hy : ∀ e ∈ Y, 2 ≤ (G.route (F ∪ J) e ∩ J).card := fun e he => hx e (hsub he)
    have hb := G.saving_long_bound hT hO hd hx ht
    have hcover := Machine.runs_pairOutput _ _ w _ _ hc (Machine.runs_retainedIntervals G X hT hO true)
    have h := Machine.runs_compose _ _ _ _ _ hctx (Machine.runs_compose _ _ _ _ _ hcover (runs_purchaseSaving G hT hO hy))
    exact ⟨G.savingLongPurchase F J X r,hb.1,h,hb.2⟩


theorem long_labels : ∃ ordinary saving : Machine, ∀ (G : Graph) (F J X : Edges G),
    let n := (G.components F).card
    let input := graphWord G ++ setWord F ++ setWord J ++ setWord X
    1 ≤ n → Disjoint F J → G.tree (F ∪ J) → G.paths (F ∪ J) →
    (∀ e ∈ X, 2 ≤ (G.route (F ∪ J) e ∩ J).card) →
    (∃ H ⊆ J ∪ X, ordinary.runs input (setWord H) ∧ J ⊆ H ∧ H.card ≤ 2 * (n - 1) ∧
      ∀ e ∈ X, G.protectedLabel (F ∪ H) e) ∧
    ((∀ e ∈ X, G.localTerminals F e) →
      ∃ H ⊆ J ∪ X, saving.runs input (setWord H) ∧ (∀ v w, G.joined (F ∪ H) v w) ∧
        (H.card : ℝ) ≤ (n : ℝ) - 1 + 9 * n / 10 + 8 ∧
        ∀ e ∈ X ∪ (J \ H), G.protectedLabel (F ∪ H) e) :=
  ⟨Machine.longLabels false,Machine.longLabels true,Machine.runs_longLabels⟩

end WeightedECSS
