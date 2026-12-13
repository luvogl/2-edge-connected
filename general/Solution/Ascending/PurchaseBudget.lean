module

public import Solution.Ascending.LargeAccounts
import all Solution.Ascending.BandAccounting
import Solution.Ascending.ResetHistory
import Solution.Ascending.SmallDeferralBudget
import Solution.Graph.ComponentRefinement
import Solution.Optimization.SpanningTree
import Solution.Relaxation.IntegralPoints
import all Solution.Parameters
import Mathlib.Tactic

/-! Sum the local purchase bounds at the upper prices of the bands. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

private theorem rho_real_pos : (0 : ℝ) < rho := by exact_mod_cast rho_pos
private theorem tiny_real_pos : (0 : ℝ) < tinyT := by exact_mod_cast tinyT_pos

private theorem rho_real_le_tiny : (rho : ℝ) ≤ tinyT := by
  have hA : (1 : ℚ) ≤ growthA := Nat.one_le_cast.mpr growthA_pos
  suffices rho ≤ tinyT by exact_mod_cast this
  change tinyT / (10^55 * (growthA : ℚ)) ≤ tinyT
  exact div_le_self tinyT_pos.le
    (le_trans (show (1 : ℚ) ≤ 10^55 by norm_num) (le_mul_of_one_le_right (by positivity) hA))

private theorem merger_error (save : Prop) :
    10^6 / (largeL : ℝ) + 2*10^6*penaltyBound periodB (¬ save) +
      (if save then 4*penaltyBound periodB (¬ save)/(tinyT : ℝ) else 0) ≤ (beta : ℝ)/6 := by
  have hPower : (growthA : ℝ) = (1 + 4*(largeL : ℝ))^periodB := by
    have he : growthA = growthAt largeL := rfl
    rw [he,growthAt,Nat.cast_pow,Nat.cast_add,Nat.cast_mul]
    norm_num
  have hAq : (0 : ℚ) < growthA := Nat.cast_pos.mpr growthA_pos
  have hA : (0 : ℝ) ≤ growthA := by positivity
  have hCancel : (growthA : ℝ) * (tinyT : ℝ) = 1 / 10^50 := by
    have he : (growthA : ℚ) * tinyT = 1 / 10^50 := by
      change (growthA : ℚ) * (1 / (10^50 * (growthA : ℚ))) = _
      field_simp [hAq.ne']
    have hc := congrArg (fun q : ℚ => (q : ℝ)) he
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast] using hc
  have hMax : penaltyBound periodB True ≤ 6 / 10^50 := by
    rw [penaltyBound,ite_true,← hPower]
    calc
      _ ≤ (growthA : ℝ) * (6 * (tinyT : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [rho_real_le_tiny]) hA
      _ = 6 / 10^50 := by rw [← mul_assoc,mul_comm (growthA : ℝ),mul_assoc,hCancel]; ring
  have hSmall : penaltyBound periodB False / (tinyT : ℝ) = 5 / 10^55 := by
    have he : (growthA : ℚ) * (5 * rho) / tinyT = 5 / 10^55 := by
      change (growthA : ℚ) * (5 * (tinyT / (10^55 * (growthA : ℚ)))) / tinyT = _
      field_simp [hAq.ne',tinyT_pos.ne']
      <;> ring
    rw [penaltyBound,ite_false,add_zero,← hPower]
    have hc := congrArg (fun q : ℚ => (q : ℝ)) he
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast] using hc
  have hh := (penalty_mono_flag periodB (f := ¬ save) (g := True) (fun _ => trivial)).trans hMax
  by_cases hs : save
  · have hnot : (¬ save) = False := propext ⟨fun h => h hs,False.elim⟩
    rw [ite_eq_left hs,hnot,mul_div_assoc,hSmall]
    rw [hnot] at hh
    norm_num [largeL,beta] at hh ⊢
    linarith only [hh]
  · rw [ite_eq_right hs]
    norm_num [largeL,beta] at hh ⊢
    linarith only [hh]

private def wholeCharge (i : ℕ) (C : Shore G) : ℝ :=
  if C = univ ∧ 2 ≤ (a.kids i C).card then 1 else 0

private theorem whole_charge_bound (ha : a.valid) (i : ℕ) :
    ∑ C ∈ a.parts (i+1), a.wholeCharge i C ≤ G.bandExcess a.d a.p a.x i := by
  let B := a.parts (i+1)
  let W := (univ : Edges G) \ a.rest i
  let P := G.crossingLabels W
  have hx := ha.1.2.2.2.1.1
  have hbd := G.bandExcess_nonneg hx i (d := a.d) (p := a.p)
  change ∑ C ∈ B, a.wholeCharge i C ≤ _
  by_cases hu : (univ : Shore G) ∈ B ∧ 2 ≤ (a.kids i univ).card
  · have hSum : (∑ C ∈ B, a.wholeCharge i C) = 1 := by
      unfold wholeCharge
      rw [show (fun C : Shore G => if C = univ ∧ 2 ≤ (a.kids i C).card then (1 : ℝ) else 0) =
        fun C => if C = univ then 1 else 0 by funext C; by_cases h : C = univ <;> simp [h,hu.2]]
      simp [hu.1]
    have hKids : a.kids i univ = G.components W := by
      change (G.components W).filter (· ⊆ univ) = _
      simp
    have hCut : ∑ v ∈ G.components W, G.mass a.x (G.cut univ v) = 2 * G.mass a.x P := by
      have h := a.sum_kid_cuts ha i univ hu.1 univ
      rw [hKids,inter_univ,show G.internal P univ = P by simp [internal],
        show G.cut (univ : Edges G) (univ : Shore G) = ∅ by simp [cut],
        show G.mass a.x ∅ = 0 by simp [mass],add_zero] at h
      exact h
    have hCard : 2 * ((G.components W).card : ℝ) ≤ ∑ v ∈ G.components W, G.mass a.x (G.cut univ v) := by
      rw [show 2*((G.components W).card : ℝ) = ∑ _ ∈ G.components W, (2 : ℝ) by simp [mul_comm]]
      exact sum_le_sum fun v hv => hx.2 v (a.kid_proper i univ hu.2 v (hKids.symm ▸ hv))
    have hP : P ⊆ a.rest i := by
      intro e he
      by_contra hn
      exact (G.mem_crossingLabels W e).mp he (G.joined_of_mem (mem_sdiff.mpr ⟨mem_univ _,hn⟩))
    have hm := sum_le_sum_of_subset_of_nonneg hP (f := a.x) fun e _ _ => (hx.1 e).1
    change G.mass a.x P ≤ G.mass a.x (a.rest i) at hm
    rw [hSum]
    change 1 ≤ G.mass a.x (a.rest i) - ((G.components W).card : ℝ) + 1
    linarith only [hCard,hCut,hm]
  · have hZero : ∀ C ∈ B, a.wholeCharge i C = 0 := by
      intro C hC
      apply ite_eq_right
      rintro ⟨rfl,h⟩
      exact hu ⟨hC,h⟩
    rw [sum_eq_zero hZero]
    exact hbd

private def baseline (i : ℕ) (C : Shore G) : ℝ := ((a.kids i C).card - 1 : ℕ)
private def largeBaseline (i : ℕ) (C : Shore G) : ℝ :=
  if a.large i C then a.baseline i C else 0
private def savingBaseline (t : Trace G) (i : ℕ) (C : Shore G) : ℝ :=
  if C ∈ t.saving i then a.baseline i C else 0
private def purchaseFactor : ℝ := 10^32 / (rho : ℝ)

private theorem local_price_bound (ha : a.valid) {t : Trace G} (hPlan : a.plan t) {i : ℕ}
    (hi : i < a.p.count) (hStep : a.bandStep t i) {C : Shore G} (hC : C ∈ a.parts (i+1)) :
    ((G.internal (t.bought (i+1) \ t.entry i) C).card : ℝ) ≤
      2*a.baseline i C + (beta : ℝ)/6*a.largeBaseline i C - (beta : ℝ)*a.savingBaseline t i C +
      purchaseFactor*(a.U i C + a.account (i+1) C + a.wholeCharge i C) := by
  let r := (a.kids i C).card
  let Y := G.internal (t.bought (i+1) \ t.entry i) C
  let U := a.U i C
  let V := a.account (i+1) C
  let W := a.wholeCharge i C
  let B := a.baseline i C
  have hU : 0 ≤ U := a.total_account_nonnegative ha i C
  have hV : 0 ≤ V := a.account_nonnegative ha hC
  have hW : 0 ≤ W := by unfold W wholeCharge; split <;> norm_num
  have hB : 0 ≤ B := by exact Nat.cast_nonneg _
  have hP : 0 ≤ purchaseFactor := div_nonneg (by norm_num) rho_real_pos.le
  have hR : (rho : ℝ) ≤ 1 := by exact_mod_cast rho_le_one
  have hNon : 0 ≤ purchaseFactor*(U+V+W) := mul_nonneg hP (by linarith only [hU,hV,hW])
  have hs := hStep.2.2.2.2 C hC
  by_cases hL : a.large i C
  · rw [ite_eq_left hL] at hs
    rw [largeBaseline,ite_eq_left hL]
    change (Y.card : ℝ) ≤ 2*B + (beta : ℝ)/6*B - (beta : ℝ)*a.savingBaseline t i C +
      purchaseFactor*(U+V+W)
    let b := penaltyBound periodB (C ∉ t.saving i)
    have hb : 0 ≤ b := rho_real_pos.le.trans (rho_le_penalty _ _)
    have hR1 : largeL ≤ r-1 := by have := hL.2; omega
    have h1 : (largeL : ℝ) ≤ B := by
      change (largeL : ℝ) ≤ ((r-1 : ℕ) : ℝ)
      exact_mod_cast hR1
    have hR2 : (r : ℝ) ≤ 2*B := by
      have hL2 : 2 ≤ r := by have := hL.2; norm_num [largeL] at this; omega
      change (r : ℝ) ≤ 2*((r-1 : ℕ) : ℝ)
      exact_mod_cast (show r ≤ 2*(r-1) by omega)
    have hLpos : (0 : ℝ) < largeL := by norm_num [largeL]
    have he : 10^6 ≤ (10^6/(largeL : ℝ))*B := by
      calc
        _ = (10^6/(largeL : ℝ))*(largeL : ℝ) := (div_mul_cancel₀ _ hLpos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num) hLpos.le)
    have her : b*(r : ℝ) ≤ 2*b*B := by
      have h := mul_le_mul_of_nonneg_left hR2 hb
      linarith only [h]
    have hMain := hs.2.2
    unfold largeBudget F at hMain
    have hErr := mul_le_mul_of_nonneg_right (merger_error (C ∈ t.saving i)) hB
    have hUV : 10^6*(U / (rho : ℝ)+V) + 2*U / (tinyT : ℝ) ≤ purchaseFactor*(U+V+W) := by
      have hT := div_le_div_of_nonneg_left (show 0 ≤ 2*U by positivity) rho_real_pos rho_real_le_tiny
      have hV' : V ≤ V / (rho : ℝ) := (le_div_iff₀ rho_real_pos).mpr
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hR hV)
      have hk : 10^6*(U / (rho : ℝ)+V / (rho : ℝ)) + 2*U/(rho : ℝ) ≤ purchaseFactor*(U+V+W) := by
        apply sub_nonneg.mp
        unfold purchaseFactor
        have he : 10^32/(rho : ℝ)*(U+V+W) - (10^6*(U/(rho : ℝ)+V/(rho : ℝ))+2*U/(rho : ℝ)) =
            ((10^32-10^6-2)*U+(10^32-10^6)*V+10^32*W)/(rho : ℝ) := by ring
        rw [he]
        apply div_nonneg _ rho_real_pos.le
        exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) hU) (mul_nonneg (by norm_num) hV))
          (mul_nonneg (by norm_num) hW)
      linarith only [hT,hV',hk]
    have hBR : (r : ℝ)-1 = B := by
      change (r : ℝ)-1 = ((r-1 : ℕ) : ℝ)
      have hRpos : 1 ≤ r := by
        have hNat : 1 ≤ largeL := by norm_num [largeL]
        omega
      simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) hRpos).symm
    by_cases hSave : C ∈ t.saving i
    · rw [savingBaseline,ite_eq_left hSave]
      simp only [ite_eq_left hSave,add_div] at hMain
      change (Y.card : ℝ) ≤ (2-(beta : ℝ))*((r : ℝ)-1) +
        10^6*(b*r+(1+U/(rho : ℝ)+V)) + (2*b*r/(tinyT : ℝ) + 2*U/(tinyT : ℝ)) at hMain
      rw [hBR] at hMain
      rw [ite_eq_left hSave,add_mul,add_mul] at hErr
      change 10^6/(largeL : ℝ)*B + 2*10^6*b*B + (4*b/(tinyT : ℝ))*B ≤ (beta : ℝ)/6*B at hErr
      have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left her (show (0 : ℝ) ≤ 2 by norm_num)) tiny_real_pos.le
      change (Y.card : ℝ) ≤ 2*B + (beta : ℝ)/6*B - (beta : ℝ)*B + purchaseFactor*(U+V+W)
      simp only [div_eq_mul_inv] at he hErr hMain hUV h ⊢
      nlinarith only [h,he,her,hErr,hMain,hUV]
    · rw [savingBaseline,ite_eq_right hSave,mul_zero,sub_zero]
      simp only [ite_eq_right hSave,add_zero] at hMain
      change (Y.card : ℝ) ≤ 2*((r : ℝ)-1) +
        10^6*(b*r+(1+U/(rho : ℝ)+V)) at hMain
      rw [hBR] at hMain
      rw [ite_eq_right hSave,add_zero,add_mul] at hErr
      have h : 0 ≤ 2*U/(tinyT : ℝ) := div_nonneg (by positivity) tiny_real_pos.le
      nlinarith only [he,her,hErr,hMain,hUV,h]
  · have hn : C ∉ t.saving i := fun h => hL (hPlan.2.1 i hi C h)
    rw [largeBaseline,savingBaseline,ite_eq_right hL,ite_eq_right hn,mul_zero,mul_zero,add_zero,sub_zero]
    rw [ite_eq_right hL] at hs
    change (Y.card : ℝ) ≤ 2*B + purchaseFactor*(U+V+W)
    by_cases hf : r < 2
    · rw [ite_eq_left hf] at hs
      have hY : (Y.card : ℝ) = 0 := by
        change ((G.internal (t.bought (i+1) \ t.entry i) C).card : ℝ) = 0
        simp only [hs.2.1,card_empty,Nat.cast_zero]
      rw [hY]
      linarith only [hB,hNon]
    · rw [ite_eq_right hf] at hs
      have hsmall := hs.2
      unfold smallRule at hsmall
      let exceptional := (rho : ℝ) < U ∨ (rho : ℝ) < G.halfSlack a.x C ∨ C = univ
      by_cases hX : exceptional
      · have hh := hsmall.2.2
        change (if exceptional then _ else _) at hh
        rw [ite_eq_left hX] at hh
        have hY : (Y.card : ℝ) ≤ 4*((r : ℝ)+4*U) := hh.2.2
        have hBR : (r : ℝ)-1 = B := by
          change (r : ℝ)-1 = ((r-1 : ℕ) : ℝ)
          simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (show 1 ≤ r by omega)).symm
        have hRmax : (r : ℝ) ≤ largeL := by
          exact_mod_cast le_of_not_gt (fun h => hL ⟨hC,h⟩)
        have hPay : (rho : ℝ) ≤ U+V+W := by
          rcases hX with h | h | h
          · linarith only [h,hV,hW]
          · have hIn : 0 ≤ a.insideMass (i+1) C := G.mass_nonneg
              (fun e => (ha.1.2.2.2.1.1.1 e).1) _
            have hEq : V = G.halfSlack a.x C + a.insideMass (i+1) C := rfl
            linarith only [h,hIn,hEq,hU,hW]
          · have hW1 : W = 1 := ite_eq_left ⟨h,by omega⟩
            linarith only [hR,hW1,hU,hV]
        have hConst : (6*(largeL : ℝ)) ≤ (6*(largeL : ℝ)/(rho : ℝ))*(U+V+W) := by
          have h := mul_le_mul_of_nonneg_left hPay
            (div_nonneg (show 0 ≤ 6*(largeL : ℝ) by positivity) rho_real_pos.le)
          rwa [div_mul_cancel₀ _ rho_real_pos.ne'] at h
        have hAcc : 16*U ≤ (16/(rho : ℝ))*(U+V+W) := by
          have hpay : (rho : ℝ)*U ≤ U+V+W := by
            have h := mul_le_mul_of_nonneg_right hR hU
            linarith only [h,hV,hW]
          have h := mul_le_mul_of_nonneg_left hpay
            (div_nonneg (show (0 : ℝ) ≤ 16 by norm_num) rho_real_pos.le)
          rw [← mul_assoc,div_mul_cancel₀ _ rho_real_pos.ne'] at h
          exact h
        have hCap : (6*(largeL : ℝ)/(rho : ℝ)+16/(rho : ℝ))*(U+V+W) ≤ purchaseFactor*(U+V+W) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith only [hU,hV,hW])
          rw [← add_div,purchaseFactor]
          exact div_le_div_of_nonneg_right (by norm_num [largeL]) rho_real_pos.le
        rw [add_mul] at hCap
        have hBig : (4 : ℝ) ≤ 4*(largeL : ℝ) := by norm_num [largeL]
        linarith only [hY,hBR,hConst,hAcc,hCap,hRmax,hBig]
      · have hh := hsmall.2.2
        change (if exceptional then _ else _) at hh
        rw [ite_eq_right hX] at hh
        have hCard : (Y.card : ℝ) ≤ 2*B := by
          change (Y.card : ℝ) ≤ 2*((r-1 : ℕ) : ℝ)
          exact_mod_cast hh.1
        exact hCard.trans (le_add_of_nonneg_right hNon)

private theorem component_price_totals (ha : a.valid) (i : ℕ) :
    (∑ C ∈ a.parts (i+1), a.baseline i C) =
        ((a.parts i).card - (a.parts (i+1)).card : ℕ) ∧
      (∑ C ∈ a.parts (i+1), (a.U i C + a.account (i+1) C + a.wholeCharge i C)) ≤
        2*G.bandExcess a.d a.p a.x i + G.bandExcess a.d a.p a.x (i+1) := by
  let W := (univ : Edges G) \ a.rest i
  let W' := (univ : Edges G) \ a.rest (i+1)
  have hsub : W ⊆ W' := sdiff_subset_sdiff_right _ (a.rest_succ_subset ha i)
  have hb : (∑ C ∈ G.components W', ((G.subcomponents W C).card - 1)) =
      (G.components W).card - (G.components W').card := G.sum_subcomponents_excess hsub
  constructor
  · change (∑ C ∈ G.components W', (((G.subcomponents W C).card - 1 : ℕ) : ℝ)) = _
    rw [← Nat.cast_sum,hb]
    rfl
  · have hU : (∑ C ∈ a.parts (i+1), a.U i C) = ∑ v ∈ a.parts i, a.account i v := by
      change (∑ C ∈ G.components W', ∑ v ∈ G.subcomponents W C, a.account i v) =
        ∑ v ∈ G.components W, a.account i v
      rw [← sum_biUnion (G.subcomponents_disjoint W W'),G.subcomponents_partition hsub]
    rw [sum_add_distrib,sum_add_distrib,hU]
    linarith only [a.sum_accounts_le_excess i,a.sum_accounts_le_excess (i+1),a.whole_charge_bound ha i]

private theorem band_prices (ha : a.valid) {t : Trace G} (hPlan : a.plan t) {i : ℕ}
    (hi : i < a.p.count) (hStep : a.bandStep t i) :
    (G.cost a.d (t.bought (i+1) \ t.entry i) : ℝ) ≤
      2 * ((a.p.top i : ℝ) * ((a.parts i).card - (a.parts (i+1)).card : ℕ)) +
      (beta : ℝ)/6 * (∑ C ∈ a.parts (i+1), (a.p.top i : ℝ) * a.largeBaseline i C) -
      (beta : ℝ) * (∑ C ∈ t.saving i, (a.p.top i : ℝ) * a.baseline i C) +
      purchaseFactor * ((a.p.top i : ℝ) *
        (2*G.bandExcess a.d a.p a.x i + G.bandExcess a.d a.p a.x (i+1))) := by
  let Y := t.bought (i+1) \ t.entry i
  let P := a.parts (i+1)
  let w (e : E G) := (a.d e : ℝ)
  let b := (a.p.top i : ℝ)
  have hb : 0 ≤ b := Rat.cast_nonneg.mpr (a.p.top_pos ha.2.2.1.1 i).le
  have hw (e : E G) : 0 ≤ w e := by
    change (0 : ℝ) ≤ a.d e
    apply Rat.cast_nonneg.mpr
    by_cases h : e ∈ G.free
    · rw [ha.2.1.1 e h]
    · exact (G.nonneg e).trans (ha.2.1.2 e (mem_sdiff.mpr ⟨mem_univ _,h⟩)).1
  have hExternal : Y ⊆ P.biUnion (a.external i) := hStep.2.1
  have hSub : Y ⊆ P.biUnion (G.internal Y) := by
    intro e he
    obtain ⟨C,hC,h⟩ := mem_biUnion.mp (hExternal he)
    have hh := (mem_filter.mp (mem_filter.mp h).1).2
    exact mem_biUnion.mpr ⟨C,hC,mem_filter.mpr ⟨he,hh⟩⟩
  have hNow : Y ⊆ a.now i := by
    intro e he
    obtain ⟨C,_,h⟩ := mem_biUnion.mp (hExternal he)
    exact (mem_filter.mp (mem_filter.mp h).1).1
  have hPrice : (G.cost a.d Y : ℝ) ≤ b * ∑ C ∈ P, ((G.internal Y C).card : ℝ) := by
    change (↑(∑ e ∈ Y, a.d e) : ℝ) ≤ _
    rw [Rat.cast_sum]
    calc
      _ ≤ G.mass w (P.biUnion (G.internal Y)) := sum_le_sum_of_subset_of_nonneg hSub fun e _ _ => hw e
      _ ≤ ∑ C ∈ P, G.mass w (G.internal Y C) := G.mass_biUnion_le hw _ _
      _ ≤ ∑ C ∈ P, b * ((G.internal Y C).card : ℝ) := by
        apply sum_le_sum
        intro C _
        rw [show b*((G.internal Y C).card : ℝ) = ∑ _ ∈ G.internal Y C, b by simp [mul_comm]]
        exact sum_le_sum fun e he => Rat.cast_le.mpr (mem_filter.mp (hNow (mem_filter.mp he).1)).2.2
      _ = _ := (mul_sum _ _ _).symm
  have hs : t.saving i ⊆ P := fun C hC => (hPlan.2.1 i hi C hC).1
  have hSavingSum : (∑ C ∈ P, b*a.savingBaseline t i C) =
      ∑ C ∈ t.saving i, b*a.baseline i C := by
    simp only [savingBaseline,mul_ite,mul_zero,← sum_filter]
    rw [filter_mem_eq_inter,inter_eq_right.mpr hs]
  obtain ⟨hBase,hCharge⟩ := a.component_price_totals ha i
  have hSum := sum_le_sum (s := P) fun C hC => a.local_price_bound ha hPlan hi hStep hC
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at hSum
  change (∑ C ∈ P, ((G.internal Y C).card : ℝ)) ≤
    2*(∑ C ∈ a.parts (i+1), a.baseline i C) +
    (beta : ℝ)/6*(∑ C ∈ P,a.largeBaseline i C) -
    (beta : ℝ)*(∑ C ∈ P,a.savingBaseline t i C) +
    purchaseFactor*((∑ C ∈ P,a.U i C) + (∑ C ∈ P,a.account (i+1) C) + (∑ C ∈ P,a.wholeCharge i C)) at hSum
  rw [hBase] at hSum
  simp only [sum_add_distrib] at hCharge
  have hSum' := mul_le_mul_of_nonneg_left hSum hb
  have hP : 0 ≤ purchaseFactor := div_nonneg (by norm_num) rho_real_pos.le
  have hc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCharge hb) hP
  simp only [← mul_sum] at hSavingSum ⊢
  have he : b * (∑ C ∈ P, a.savingBaseline t i C) =
      b * ∑ C ∈ t.saving i, a.baseline i C := hSavingSum
  change _ ≤ 2*(b*((a.parts i).card - (a.parts (i+1)).card : ℕ)) +
    (beta : ℝ)/6*(b*∑ C ∈ P,a.largeBaseline i C) -
    (beta : ℝ)*(b*∑ C ∈ t.saving i,a.baseline i C) +
    purchaseFactor*(b*(2*G.bandExcess a.d a.p a.x i+G.bandExcess a.d a.p a.x (i+1)))
  nlinarith only [hPrice,hSum',he,hc,
    congrArg (fun z : ℝ => (beta : ℝ)*z) he]

private theorem sum_band_prices (ha : a.valid) {t : Trace G} (hPlan : a.plan t) (h : a.history t a.p.count) :
    (∑ i ∈ range a.p.count, (G.cost a.d (t.bought (i+1) \ t.entry i) : ℝ)) ≤
      2*G.gridWeight a.d a.p - (beta : ℝ)/3*G.largeWeight a.d a.p +
      3*purchaseFactor*G.excessD a.d a.p a.x := by
  let b (i : ℕ) := (a.p.top i : ℝ)
  let v := G.bandExcess a.d a.p a.x
  have hb : ∀ i, 0 ≤ b i := fun i => Rat.cast_nonneg.mpr (a.p.top_pos ha.2.2.1.1 i).le
  have hm : Monotone b := fun i j hij => Rat.cast_le.mpr ((a.p.top_strictMono ha.2.2.1.1).monotone hij)
  have hv := G.bandExcess_nonneg ha.1.2.2.2.1.1 (d := a.d) (p := a.p)
  have hFinal : v a.p.count = 0 := G.bandExcess_final_zero ha.1 ha.2.1 ha.2.2.1
  have hNext := weighted_excess_bound b v hm hb hv a.p.count
  rw [hFinal,mul_zero,add_zero] at hNext
  simp only [mul_sub,sum_sub_distrib,sub_nonneg] at hNext
  have hLarge : (∑ i ∈ range a.p.count, ∑ C ∈ a.parts (i+1), b i * a.largeBaseline i C) =
      G.largeWeight a.d a.p := by
    unfold largeWeight
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro C hC
    have hL : a.large i C ↔ largeL < (a.kids i C).card := and_iff_right hC
    simp only [largeBaseline,mul_ite,mul_zero,hL]
    rfl
  have hSave := hPlan.2.2.2
  change G.largeWeight a.d a.p / 2 ≤ ∑ i ∈ range a.p.count, ∑ C ∈ t.saving i, b i*a.baseline i C at hSave
  have hCosts := sum_le_sum (s := range a.p.count) fun i hi =>
    a.band_prices ha hPlan (mem_range.mp hi) (h.2.2.2 i (mem_range.mp hi)).2.2.2.2
  change (∑ i ∈ range a.p.count, (G.cost a.d (t.bought (i+1) \ t.entry i) : ℝ)) ≤
    ∑ i ∈ range a.p.count,
      (2*(b i * ((a.parts i).card - (a.parts (i+1)).card : ℕ)) +
       (beta : ℝ)/6 * (∑ C ∈ a.parts (i+1), b i*a.largeBaseline i C) -
       (beta : ℝ) * (∑ C ∈ t.saving i, b i*a.baseline i C) +
       purchaseFactor*(b i*(2*v i+v (i+1)))) at hCosts
  have hCharge : (∑ i ∈ range a.p.count, b i*(2*v i+v (i+1))) ≤ 3*G.excessD a.d a.p a.x := by
    change _ ≤ 3*∑ i ∈ range a.p.count,b i*v i
    calc
      _ = 2*(∑ i ∈ range a.p.count,b i*v i) + ∑ i ∈ range a.p.count,b i*v (i+1) := by
        rw [mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        ring
      _ ≤ _ := by linarith only [hNext]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at hCosts
  simp only [← mul_sum] at hLarge hSave
  rw [hLarge] at hCosts
  have hBase : (∑ i ∈ range a.p.count, b i * ((a.parts i).card - (a.parts (i+1)).card : ℕ)) =
      G.gridWeight a.d a.p := rfl
  rw [hBase] at hCosts
  have hP : 0 ≤ purchaseFactor := div_nonneg (by norm_num) rho_real_pos.le
  have hBeta : (0 : ℝ) ≤ beta := by norm_num [beta]
  have h1 := mul_le_mul_of_nonneg_left hCharge hP
  have h2 := mul_le_mul_of_nonneg_left hSave hBeta
  nlinarith only [hCosts,h1,h2]

theorem bought_price_bound (ha : a.valid) {t : Trace G} (hPlan : a.plan t) (h : a.history t a.p.count) :
    (G.cost a.d (t.bought a.p.count) : ℝ) ≤
      2*G.gridWeight a.d a.p - (beta : ℝ)/3*G.largeWeight a.d a.p +
      a.resetCost t a.p.count + (3*10^32)*G.excessD a.d a.p a.x/(rho : ℝ) := by
  have hSum (n : ℕ) (hn : n ≤ a.p.count) :
      (G.cost a.d (t.bought n) : ℝ) =
        a.resetCost t n + ∑ i ∈ range n, (G.cost a.d (t.bought (i+1) \ t.entry i) : ℝ) := by
    induction n with
    | zero =>
      have hFree : G.cost a.d G.free = 0 := sum_eq_zero ha.2.1.1
      simp [h.2.1,hFree,resetCost]
    | succ n ih =>
      have hi := Nat.lt_of_succ_le hn
      have hs := h.2.2.2 n hi
      have hReset : G.cost a.d (t.entry n \ t.bought n) + G.cost a.d (t.bought n) =
          G.cost a.d (t.entry n) := sum_sdiff (a.reset_bought_subset hs.1)
      have hStep : G.cost a.d (t.bought (n+1) \ t.entry n) + G.cost a.d (t.entry n) =
          G.cost a.d (t.bought (n+1)) := sum_sdiff hs.2.2.2.2.1
      have hReset' := congrArg (fun q : ℚ => (q : ℝ)) hReset
      have hStep' := congrArg (fun q : ℚ => (q : ℝ)) hStep
      simp only [Rat.cast_add] at hReset' hStep'
      rw [resetCost,sum_range_succ,sum_range_succ]
      change (G.cost a.d (t.bought (n+1)) : ℝ) =
        (a.resetCost t n + (G.cost a.d (t.entry n \ t.bought n) : ℝ)) +
          ((∑ i ∈ range n, (G.cost a.d (t.bought (i+1) \ t.entry i) : ℝ)) +
            (G.cost a.d (t.bought (n+1) \ t.entry n) : ℝ))
      linarith only [hReset',hStep',ih hi.le]
  rw [hSum _ le_rfl]
  have hBand := a.sum_band_prices ha hPlan h
  unfold purchaseFactor at hBand
  simp only [div_eq_mul_inv] at hBand ⊢
  nlinarith only [hBand]

end WeightedECSS.Graph.Climb
