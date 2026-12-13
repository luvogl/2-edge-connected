module

public import Solution.Ascending.MergerBankRule
import Solution.Ascending.MergerBankBudget
import all Solution.Ascending.MergerScopeEncoding
import all Solution.Ascending.SplitEncoding
import all Solution.Ascending.MergerTables
import all Solution.Ascending.MergerSelectors
import all Solution.Banks.ComplementaryBanks
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.Input
import all Solution.Banks.PairEncoding
import Solution.Optimization.RationalQueries
import Solution.Machines.Composition
import Solution.Parameters
import Mathlib.Tactic

/-! Select the complementary-bank branch when the rational mass test reaches the saving threshold. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

private def mergerBank (x : WireInput) : Bank.Input :=
  ⟨x.c.Q,rho,x.guide,x.c.old,x.c.X,x.c.discard,x.c.scope,x.c.eligible,x.c.G.componentRoots_pos x.c.inside x.c.n_pos⟩

private def mergerBankData (x : WireInput) : Bank.Data := ⟨mergerBank x,x.c.external_between⟩

private def bankPacket : WordQuery WireInput.working (fun x => (mergerBank x).parsed) :=
  let ratio := WordQuery.const WireInput.working (ratWord rho)
  let guide : WordQuery WireInput.working (fun x => vectorWord (mergerBank x).x) := mergerGuide.castOutput (fun x => by
    change guideWord x.guide = vectorWord x.guide
    simp only [guideWord,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def])
  mergerWorkingGraph.pair (guide.pair (ratio.pair (oldMask.pair (mergerExternal.pair (mergerSplits.pair (mergerScope.pair mergerEligible))))))

private def bankInputQuery : WordQuery WireInput.working (fun x => (mergerBank x).word) :=
  let ratio := WordQuery.const WireInput.working (ratWord rho)
  ratio.append (mergerWorkingGraph.append (mergerGuide.append (oldMask.append (mergerExternal.append
    (mergerSplits.append (mergerScope.append mergerEligible))))))

private def complementMassQuery : WordQuery WireInput.working (fun x => ratWord (x.c.Q.cost x.guide x.c.complementary)) :=
  let data := bankPacket.pipe (Bank.prepareData.reindex mergerBankData)
  let labels := (data.pipe (Bank.prepareLabelData.reindex mergerBankData)).pipe (Bank.complementaryMask.reindex mergerBankData)
  labels.guideSum (G := fun x : WireInput => x.c.Q) mergerGuide

private def bankMassThreshold (c : Merger) : Prop := (1-(10^12)⁻¹)*(c.kids.card : ℝ) ≤ c.complementaryMass

private def bankDecision : WordQuery WireInput.working (fun x => [decide (x.c.save ∧ bankMassThreshold x.c)]) :=
  let base := WordQuery.const WireInput.working (ratWord (1-(10^12)⁻¹))
  let threshold := base.mulRat mergerChildCount.ratNaturals
  (mergerSave.andBit (complementMassQuery.lessRat threshold).notBit).castOutput fun x => by
    have hMass : (x.c.Q.cost x.guide x.c.complementary : ℝ) = x.c.complementaryMass := by
      simp [Graph.cost,Graph.mass,realPoint,x.realGuide,Rat.cast_sum]
    simp only [← Bool.decide_and,← decide_not,not_lt,bankMassThreshold]
    congr 1
    apply decide_eq_decide.mpr
    have hCast := Rat.cast_le (K := ℝ) (p := (1-(10^12)⁻¹)*(x.c.kids.card : ℚ)) (q := x.c.Q.cost x.guide x.c.complementary)
    apply and_congr_right
    intro _
    simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,hMass] using hCast.symm

private theorem bank_branch : ∃ M : Machine, ∀ x : WireInput, x.c.save → bankMassThreshold x.c →
    ∃ H K, M.runs x.working (true :: (setWord H ++ setWord K)) ∧ x.c.a.largeRule x.c.i x.c.A x.c.C x.c.save H K ∧
      (H.card : ℝ) ≤ x.c.a.largeBudget x.c.i x.c.C x.c.save := by
  obtain ⟨M,hM⟩ := complementary_banks
  refine ⟨(Machine.constantWord [true]).concatOutput (bankInputQuery.machine.compose M),?_⟩
  intro x hs hm
  let c := x.c
  have hr : rho < 1/4 := rho_le_small.trans_lt (by norm_num)
  have hB := c.bank_instance c.discard_splits
  rw [x.realGuide] at hB
  obtain ⟨H,hH,K,hRun,hCost,hConn,hChain,hDef⟩ := hM rho c.Q x.guide c.old c.X c.discard c.scope c.eligible rho_pos hr hB
  have hRun' := Machine.runs_compose _ _ _ _ _ (bankInputQuery.runs x) (by
    simpa only [mergerBank,Bank.Input.word,Bank.Input.body,Bank.Input.tail,List.append_assoc,c] using hRun)
  have h := c.bank_rule hH hConn hChain (fun e he => by
    obtain ⟨j,hj,hBank,hU⟩ := hDef e he
    exact ⟨j,hj,hBank,fun D hD hC => (hU D hD hC).1⟩)
  have hCost' := c.bank_purchase_budget (H := H) c.discard_splits hm (by
    have he : c.a.x = (realPoint (G := c.G) x.guide) := x.realGuide
    unfold Merger.bankSlack
    rw [he]
    exact hCost)
  refine ⟨H,K,Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_constantWord _ [true]) hRun',h,?_⟩
  have hp := rho_le_penalty periodB (¬ c.save)
  have hb : 0 ≤ Graph.penaltyBound periodB (¬ c.save) := (Rat.cast_pos.mpr rho_pos).le.trans hp
  have hu := c.a.total_account_nonnegative c.ready.1 c.i c.C
  have hN : 0 ≤ Graph.penaltyBound periodB (¬ c.save) * (c.kids.card : ℝ) := mul_nonneg hb (Nat.cast_nonneg _)
  have hExtra : 0 ≤ (2*Graph.penaltyBound periodB (¬ c.save)*(c.kids.card : ℝ)+2*c.a.U c.i c.C)/(tinyT : ℝ) :=
    div_nonneg (by linarith only [hN,hu]) (Rat.cast_pos.mpr tinyT_pos).le
  change (H.card : ℝ) ≤ c.a.largeBudget c.i c.C c.save
  unfold Climb.largeBudget
  dsimp only
  rw [ite_eq_left (show c.save from hs),ite_eq_left (show c.save from hs)]
  linarith only [hCost',hN,hExtra]

end WeightedECSS.Graph.Climb.Merger
