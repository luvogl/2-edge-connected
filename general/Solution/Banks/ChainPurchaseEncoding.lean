module

public import Solution.Banks.SelectedWitnessEncoding
public import Solution.Banks.BankPacking
import all Solution.Banks.SelectedWitnessEncoding
import all Solution.Banks.ChainDoubleEncoding
import all Solution.Banks.ChainWitnessEncoding
import all Solution.Banks.FirstChainPurchase
import all Solution.Banks.SecondChainPurchase
import all Solution.Banks.ChainTriplePlan
import all Solution.Banks.ChainCertificate
import all Solution.Banks.BankPacking
import all Solution.Banks.PathPurchaseData
import all Solution.Banks.PathConnectorEncoding
import all Solution.Banks.PathOrientationEncoding
import all Solution.Banks.PathConnectors
import all Solution.Banks.DoublingEncoding
import all Solution.Banks.CyclePurchaseEncoding
import all Solution.Banks.CycleSelection
import all Solution.Banks.PruningEncoding
import all Solution.Banks.BankWeights
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import all Solution.Banks.ResidualBudget
import Solution.Machines.Composition
import Solution.Machines.FlagCounts
import Solution.Machines.FrameOperations
import Solution.Machines.MaskRanks
import Mathlib.Tactic

/-! Compare the two purchases for the residual path forest. -/

public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def packedChainInput : WordQuery PackedBankInput.word (ChainPurchaseInput.word ∘ PackedBankInput.forChains) :=
  let raw := WordQuery.id PackedBankInput.word
  let residual := raw.right.pipe (residualInput.reindex PackedBankInput.cycleState)
  raw.left.pair (raw.right.left.left.pair (residual.pipe (pruneToPaths.reindex fun a : PackedBankInput => a.cycleState.residual)))

private def chainConnectors : WordQuery ChainPurchaseInput.word (fun c => setWord c.J) :=
  let raw := WordQuery.id ChainPurchaseInput.word
  (raw.left.pair raw.right.right).pipe ((preparePathChoices.pipe connectorsQuery).reindex ChainPurchaseInput.chains)

private def chainPlan : WordQuery ChainPurchaseInput.word ChainPurchaseInput.planWord :=
  prepareCenterWitnesses.pipe centerSelection

private def chainCertWord : WordQuery ChainPurchaseInput.word (fun c => certInputWord ⟨c.p,c.J⟩) :=
  (WordQuery.id ChainPurchaseInput.word).left.left.pair chainConnectors

private def chainExtras (c : ChainPurchaseInput) : Word :=
  frameWord c.planWord (setWord c.J)

private def chainExtrasQuery : WordQuery ChainPurchaseInput.word chainExtras :=
  chainPlan.pair chainConnectors

private abbrev ChainFinish := (c : ChainPurchaseInput) × ChainCertificateResult c

private def chainFinishWord (q : ChainFinish) : Word :=
  frameWord (chainExtras q.1) (setWord q.2.bought)

private def finishFirstDoubles : WordQuery chainFinishWord (fun a =>
    setWord (a.1.p.data.doubleBanks a.1.firstDoubles)) :=
  let raw := WordQuery.id chainFinishWord
  let mask := raw.left.left.pipe (firstDoublesQuery.reindex Sigma.fst)
  let data := raw.left.left.left.left.left
  (data.pair mask).pipe (doubleBanksQuery.reindex fun a : ChainFinish =>
    ⟨a.1.p.data,a.1.firstDoubles,a.1.firstDoubles_subset.trans a.1.banks_leaders⟩)

private def finishSecondDoubles : WordQuery chainFinishWord (fun a =>
    setWord (a.1.p.data.doubleBanks a.1.secondDoubles)) :=
  let raw := WordQuery.id chainFinishWord
  let mask := raw.left.left.pipe (secondDoublesQuery.reindex Sigma.fst)
  let data := raw.left.left.left.left.left
  (data.pair mask).pipe (doubleBanksQuery.reindex fun a : ChainFinish =>
    ⟨a.1.p.data,a.1.secondDoubles,a.1.secondDoubles_subset.trans a.1.banks_leaders⟩)

private def finishFirst : WordQuery chainFinishWord (fun a => setWord (a.1.firstPurchase a.2)) :=
  let raw := WordQuery.id chainFinishWord
  let witnesses := raw.left.left.pipe (witnessesQuery.reindex Sigma.fst)
  mergeMasks (mergeMasks (mergeMasks raw.left.right finishFirstDoubles) witnesses) raw.right

private def finishSecond : WordQuery chainFinishWord (fun a => setWord (a.1.secondPurchase a.2)) :=
  let raw := WordQuery.id chainFinishWord
  mergeMasks (mergeMasks raw.left.right finishSecondDoubles) raw.right

private def labelCountQuery {D : Type} {word : D → Word} {n : D → ℕ} {S : (d : D) → Finset (Fin (n d))}
    (q : WordQuery word (fun d => setWord (S d))) : WordQuery word (fun d => natWord ((S d).card)) :=
  q.mapOutput Machine.countFlags (fun d => by
    simpa only [setWord_countP] using Machine.runs_countFlags (setWord (S d)))

private def ChainPurchaseInput.best (c : ChainPurchaseInput) (b : ChainCertificateResult c) : Edges c.p.G :=
  if (c.firstPurchase b).card < (c.secondPurchase b).card then c.firstPurchase b else c.secondPurchase b

private def finishChains : WordQuery chainFinishWord (fun a => setWord (a.1.best a.2) ++ setWord a.1.J) :=
  let cmp := (labelCountQuery finishFirst).compareNat (labelCountQuery finishSecond)
  let best := (cmp.choose finishFirst finishSecond).castOutput
    (right := fun a => setWord (a.1.best a.2)) (fun a => by simp [ChainPurchaseInput.best,apply_ite setWord])
  best.append (WordQuery.id chainFinishWord).left.right

private theorem ChainPurchaseInput.best_result (c : ChainPurchaseInput) (b : ChainCertificateResult c) :
    ChainResult c (c.best b) := by
  unfold ChainPurchaseInput.best
  split
  · exact c.first_result b
  · exact c.second_result b

private theorem ChainPurchaseInput.best_count (c : ChainPurchaseInput) (b : ChainCertificateResult c) :
    (c.best b).card = min (c.firstPurchase b).card (c.secondPurchase b).card := by
  unfold ChainPurchaseInput.best
  split <;> omega

private theorem chain_purchase : ∃ M : Machine, ∀ c : ChainPurchaseInput, 0 < c.p.data.input.ratio →
    ∃ b : ChainCertificateResult c,
    M.runs c.word (setWord (c.best b) ++ setWord c.J) ∧ ChainResult c (c.best b) ∧
    ((c.best b).card : ℝ) ≤
      min (2*(c.p.children.card : ℝ) - c.centers.card + 6*(c.p.G.bankChildren (workingChains c.p c.J) c.p.C).card)
        ((c.p.children.card : ℝ) + 18*c.centers.card + 6*(c.p.G.bankChildren (workingChains c.p c.J) c.p.C).card +
          2*c.p.totalSlack/(c.p.data.input.ratio : ℝ)) := by
  obtain ⟨M,hM⟩ := chain_certificate
  let runCert := chainCertWord.machine.compose M
  refine ⟨(chainExtrasQuery.machine.pairOutput runCert).compose finishChains.machine,?_⟩
  intro c hr
  obtain ⟨B,hRun,hBX,hCost,hProtect⟩ := hM c.p c.J c.J_eligible c.J_forest c.J_degree
  let b : ChainCertificateResult c := ⟨B,hBX,hCost,hProtect⟩
  refine ⟨b,?_,c.best_result b,?_⟩
  · have hCert := Machine.runs_compose _ _ _ _ _ (chainCertWord.runs c) hRun
    have hh := Machine.runs_pairOutput _ _ c.word _ _ (chainExtrasQuery.runs c) hCert
    exact Machine.runs_compose _ _ _ _ _ hh (finishChains.runs ⟨c,b⟩)
  · rw [c.best_count]
    push_cast
    exact le_min ((min_le_left _ _).trans (c.first_budget b)) ((min_le_right _ _).trans (c.second_budget b hr))

end WeightedECSS.Bank
