module

public import Solution.Banks.ChainPurchaseEncoding
public import Solution.Banks.BlockBudget
import all Solution.Banks.ChainPurchaseEncoding
import all Solution.Banks.ChainTriplePlan
import all Solution.Banks.ChainDoubleCounts
import all Solution.Banks.ChainOutcome
import all Solution.Banks.SecondChainPurchase
import all Solution.Banks.PathPurchaseData
import all Solution.Banks.ChainCertificate
import all Solution.Banks.BankPacking
import all Solution.Banks.CyclePurchaseCore
import all Solution.Banks.BankWeights
import all Solution.Banks.BankLeaders
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import all Solution.Banks.ResidualBudget
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.CountedWords
import Solution.Machines.FlagCounts
import Solution.Machines.MaskRanks
import Solution.Machines.NaturalComparison
import Mathlib.Tactic

/-! Compare the two complementary-bank strategies on the same input. -/

public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def packedLabelTicks : WordQuery PackedBankInput.word (fun a => List.replicate a.problem.G.m true) :=
  (WordQuery.id PackedBankInput.word).left.left.pipe (dataLabelTicks.reindex fun a : PackedBankInput => a.problem.data)

private def purchaseCount (m : Machine) : Machine :=
  (packedLabelTicks.machine.pairOutput m).compose (Machine.takeCountedPrefix.compose Machine.countFlags)

private theorem runs_purchaseCount (m : Machine) (p : PackedBankInput) (H J : Edges p.problem.G)
    (h : m.runs p.word (setWord H ++ setWord J)) :
    (purchaseCount m).runs p.word (natWord H.card) := by
  have hp := Machine.runs_takeCountedPrefix (setWord H) (setWord J)
  simp only [setWord,List.length_ofFn] at hp
  change Machine.takeCountedPrefix.runs
    (frameWord (List.replicate p.problem.G.m true) (setWord H ++ setWord J)) (setWord H) at hp
  have hf := Machine.runs_countFlags (setWord H)
  rw [setWord_countP] at hf
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ (packedLabelTicks.runs p) h)
    (Machine.runs_compose _ _ _ _ _ hp hf)

private structure PurchaseResult (a : PackedBankInput) (H J : Edges a.problem.G) : Prop where
  subset : H ⊆ a.problem.X
  cost : (H.card : ℝ) ≤ (2-25/10^8)*a.problem.children.card + 1500*a.problem.error +
    2*a.problem.totalSlack/(a.problem.data.input.ratio : ℝ)
  connected : ∀ u ∈ a.problem.C, ∀ v ∈ a.problem.C, a.problem.G.joined (a.problem.F ∪ H) u v
  chains : a.problem.G.bankChains a.problem.F a.problem.X H J a.problem.U
  deferrals : ∀ e ∈ a.problem.G.localDeferrals a.problem.F a.problem.X H, ∃ j ∈ J,
    H.filter (a.problem.G.sameLocalBank a.problem.F e) = {j} ∧
    ∀ D ∈ a.problem.children, e ∈ a.problem.G.cut a.problem.X D →
      D ∈ a.problem.U ∧ a.problem.G.childSlack a.problem.x D ≤ a.problem.data.input.ratio

private theorem packed_bank_purchase : ∃ M : Machine, ∀ a : PackedBankInput,
    0 < a.problem.data.input.ratio → ∃ H J, M.runs a.word (setWord H ++ setWord J) ∧ PurchaseResult a H J := by
  obtain ⟨L,hL⟩ := packed_cycle_branch
  obtain ⟨R,hR⟩ := chain_purchase
  let R' := packedChainInput.machine.compose R
  let cmp := ((purchaseCount L).pairOutput (purchaseCount R')).compose Machine.lessNat
  refine ⟨cmp.chooseQuery L R',?_⟩
  intro a hr
  let p := a.problem
  let c := a.forChains
  obtain ⟨H,hHX,hLrun,hLcost,hLjoined,hLchains,hLprotect⟩ := hL a
  obtain ⟨b,hRrun,hRproof,hRcost⟩ := hR c hr
  let K := c.best b
  let J := c.J
  have hRrun' : R'.runs a.word (setWord K ++ setWord J) :=
    Machine.runs_compose _ _ _ _ _ (packedChainInput.runs a) hRrun
  have hLcount := runs_purchaseCount L a H ∅ hLrun
  have hRcount := runs_purchaseCount R' a K J hRrun'
  have test := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hLcount hRcount)
    (Machine.runs_lessNat H.card K.card)
  let k : ℝ := p.children.card
  let m : ℝ := (a.unusedᶜ : Shore p.Q).card
  let r : ℝ := p.data.input.ratio
  let E := p.error
  let w := 2*p.totalSlack/r
  let limit := (2-25/10^8)*k+1500*E+w
  have hR' : 0 < r := by change (0 : ℝ) < (a.problem.data.input.ratio : ℝ); exact_mod_cast hr
  have hw : 0 ≤ w := div_nonneg (mul_nonneg (by norm_num) p.total_slack_nonneg) hR'.le
  have hE : 0 ≤ E := by
    unfold E Problem.error
    linarith only [p.total_deficit_nonneg p.data.complementary,p.total_slack_nonneg,Nat.cast_nonneg (α := ℝ) p.R.card]
  have hKl : min (H.card : ℝ) (K.card : ℝ) ≤ limit := by
    by_cases h : k/10^6 ≤ m
    · have hh := cycle_purchase_budget k m E H.card hE h hLcost
      exact (min_le_left _ _).trans (hh.trans (by unfold limit; linarith only [hw]))
    · let n : ℝ := (p.G.bankChildren (workingChains p J) p.C).card
      let t : ℝ := c.centers.card
      have hn : n ≤ 250*(E+m) := c.chain_count
      have hk : 0 ≤ k := Nat.cast_nonneg _
      have hh := chain_purchase_budget k m E n t (2*k-t+6*n) (k+18*t+6*n+w) w
        hk (le_of_not_ge h) hn hw le_rfl le_rfl
      exact (min_le_right _ _).trans (hRcost.trans hh)
  by_cases hCompare : H.card < K.card
  · have hLt : (H.card : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hCompare.le
    rw [min_eq_left hLt] at hKl
    refine ⟨H,∅,Machine.runs_chooseQuery _ _ _ test (fun _ => hLrun) (fun h => ?_),
      ⟨hHX,hKl,hLjoined,hLchains,?_⟩⟩
    · exact (of_decide_eq_false h hCompare).elim
    · simp [hLprotect]
  · have hLe : (K.card : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast Nat.le_of_not_gt hCompare
    rw [min_eq_right hLe] at hKl
    refine ⟨K,J,Machine.runs_chooseQuery _ _ _ test (fun h => ?_) (fun _ => hRrun'),
      ⟨hRproof.candidates,hKl,hRproof.connects,hRproof.chains,hRproof.deferrals⟩⟩
    exact (hCompare (of_decide_eq_true h)).elim

private def parseProblem : WordQuery (Input.word ∘ Data.input ∘ Problem.data) Problem.input :=
  let raw := parse.reindex (fun p : Problem => p.data.input)
  let data := raw.pipe (prepareData.reindex Problem.data)
  data.pipe (prepareLabelData.reindex Problem.data)

end WeightedECSS.Bank

namespace WeightedECSS

/-- Purchase a complementary-bank forest and protect every remaining omission outside a low-slack chain bank. -/
theorem complementary_banks : ∃ M : Machine, ∀ (r : ℚ) (G : Graph) (y : Guide G)
    (F X R : Edges G) (C : Shore G) (U : Finset (Shore G)), 0 < r → r < 1/4 →
    let x := realPoint y
    G.bankInstance F X R C U x →
    let B := G.bankChildren F C
    let Y := G.complementaryLabels F X U
    let d := ∑ D ∈ B, G.childSlack x D
    let err := 1 + (∑ D ∈ B, (G.bankDeficit Y x D + G.childSlack x D)) + R.card
    ∃ H ⊆ X, ∃ J, M.runs (ratWord r ++ graphWord G ++ guideWord y ++ setWord F ++
        setWord X ++ setWord R ++ setWord C ++ familyWord U) (setWord H ++ setWord J) ∧
      (H.card : ℝ) ≤ (2 - 25/10^8) * B.card + 1500*err + 2*d/r ∧
      (∀ v ∈ C, ∀ w ∈ C, G.joined (F ∪ H) v w) ∧ G.bankChains F X H J U ∧
      ∀ e ∈ G.localDeferrals F X H, ∃ j ∈ J,
        H.filter (G.sameLocalBank F e) = {j} ∧
        ∀ D ∈ B, e ∈ G.cut X D → D ∈ U ∧ G.childSlack x D ≤ r := by
  obtain ⟨M,hM⟩ := Bank.packed_bank_purchase
  refine ⟨Bank.parseProblem.machine.compose (Bank.packBankCycles.compose M),?_⟩
  intro r G y F X R C U hr _ x h
  have hN : 0 < G.n := by
    have hh := h.2.2.1
    obtain ⟨D,hD⟩ := card_pos.mp (by omega : 0 < (G.bankChildren F C).card)
    obtain ⟨v,_⟩ := G.components_nonempty F (mem_filter.mp hD).1
    exact v.isLt.pos
  let p : Bank.Problem := ⟨⟨⟨G,r,y,F,X,R,C,U,hN⟩,h.2.2.2.1⟩,h⟩
  obtain ⟨a,ha,hRun⟩ := Bank.runs_packBankCycles p
  rcases a with ⟨problem,unused,cycleLabels,opened,noLong⟩
  change problem = p at ha
  subst problem
  let a : Bank.PackedBankInput := ⟨p,unused,cycleLabels,opened,noLong⟩
  obtain ⟨H,J,hBuy,⟨hSub,hCost,hConn,hChains,hDeferrals⟩⟩ := hM a hr
  have hOut := Machine.runs_compose _ _ _ _ _ (Bank.parseProblem.runs p)
    (Machine.runs_compose _ _ _ _ _ hRun hBuy)
  refine ⟨H,hSub,J,?_,?_,hConn,hChains,hDeferrals⟩
  · simpa only [Bank.Input.word,Bank.Input.body,Bank.Input.tail,List.append_assoc,Function.comp_def] using hOut
  · simpa only [Bank.Problem.error,Bank.Problem.totalDeficit,Bank.Problem.totalSlack,← sum_add_distrib,
      Bank.Problem.children,Bank.Data.complementary] using hCost

end WeightedECSS
