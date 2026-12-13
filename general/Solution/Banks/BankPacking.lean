module

public import Solution.Banks.CyclePurchaseEncoding
public import Solution.Banks.PathPurchaseData
import all Solution.Banks.CyclePurchaseEncoding
import all Solution.Banks.CyclePurchaseCore
import all Solution.Banks.CycleSeams
import all Solution.Banks.CycleSelection
import all Solution.Banks.SeedEncoding
import all Solution.Banks.PathPurchaseData
import all Solution.Banks.PathConnectors
import all Solution.Banks.BankWeights
import all Solution.Banks.BankLeaders
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import all Solution.Banks.ResidualBudget
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Share one cycle packing between the cycle and residual-path purchases. -/

public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def Problem.seed (p : Problem) : SeedData := ⟨p.Q,p.data.leaders⟩

private def Problem.input (p : Problem) : Word := p.data.labelWord

private def prepareBankPacking : WordQuery Problem.input (SeedData.word ∘ Problem.seed) :=
  let raw := WordQuery.id Problem.input
  let G := raw.left.pipe (quotientGraph.reindex Problem.data)
  let A := raw.pipe (leaderMask.reindex Problem.data)
  G.pair A

private structure PackedBankInput where
  problem : Problem
  unused : Shore problem.Q
  cycleLabels : Edges problem.Q
  opened : OpenedCycles problem.Q problem.data.leaders unused cycleLabels
  noLong : NoLongCycles (problem.Q.simpleMask (problem.Q.induceEdges problem.data.leaders unused))

private def PackedBankInput.cycleState (p : PackedBankInput) : CycleState :=
  ⟨p.problem.seed,p.unused,p.cycleLabels⟩

private def PackedBankInput.word (p : PackedBankInput) : Word :=
  frameWord p.problem.input p.cycleState.word

private def PackedBankInput.forCycles (p : PackedBankInput) : CyclePurchaseInput :=
  ⟨p.problem,p.unused,p.cycleLabels,p.opened⟩

private def PackedBankInput.forChains (p : PackedBankInput) : ChainPurchaseInput :=
  ⟨p.problem,p.unused,p.noLong⟩

private def packBankCycles : Machine :=
  Machine.identityWord.pairOutput (prepareBankPacking.machine.compose packCycles)

private theorem runs_packBankCycles (p : Problem) :
    ∃ a : PackedBankInput, a.problem = p ∧ packBankCycles.runs p.input a.word := by
  obtain ⟨s,hEq,hRun,hColl,hShort⟩ := runs_packCycles p.seed p.data.quotient_leaders_injective
    (fun e he => p.label_ends_ne (p.data.leader_candidate he))
  rcases s with ⟨d,U,K⟩
  change d = p.seed at hEq
  subst d
  let a : PackedBankInput := ⟨p,U,K,cycles_opened p.seed U K p.data.quotient_leaders_injective hColl,hShort⟩
  refine ⟨a,rfl,?_⟩
  exact Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord p.input)
    (Machine.runs_compose _ _ _ _ _ (prepareBankPacking.runs p) hRun)

private def cycleBranchInput : WordQuery PackedBankInput.word (CyclePurchaseInput.word ∘ PackedBankInput.forCycles) :=
  let raw := WordQuery.id PackedBankInput.word
  raw.left.pair (raw.right.left.left.pair raw.right.right.right)

private def emptyConnectorsQuery : WordQuery PackedBankInput.word (fun p => setWord (∅ : Edges p.problem.G)) :=
  let raw := WordQuery.id PackedBankInput.word
  raw.left.right.mapOutput (Machine.mapWord (fun _ => [false]) []) fun p => by
    simpa only [List.append_nil,← List.map_eq_flatMap,List.map_const',setWord,List.length_ofFn,
      notMem_empty,decide_false,List.ofFn_const] using
      Machine.runs_mapWord (fun _ => [false]) [] (setWord p.problem.data.options)

private theorem empty_bank_chains (p : Problem) {H : Edges p.G} :
    p.G.bankChains p.F p.X H ∅ p.U := by
  let B : PathChoices :=
    ⟨p.data,∅,empty_subset _,by simp [paths,forest,degree,cut]⟩
  have hh : B.connectors = ∅ := by simp [PathChoices.connectors,B]
  refine ⟨empty_subset _,empty_subset _,?_,?_,?_⟩
  · rw [union_empty]
    exact p.valid.1
  · intro v hv
    have h := B.connectors_degree p.valid hv
    rw [hh] at h
    exact h
  · simp

private theorem packed_cycle_branch : ∃ M : Machine, ∀ p : PackedBankInput, ∃ H ⊆ p.problem.X,
    M.runs p.word (setWord H ++ setWord (∅ : Edges p.problem.G)) ∧
      (H.card : ℝ) ≤ 2*p.problem.children.card - (p.unusedᶜ : Shore p.problem.Q).card/4 + 4*p.problem.error ∧
      (∀ u ∈ p.problem.C, ∀ v ∈ p.problem.C, p.problem.G.joined (p.problem.F ∪ H) u v) ∧
      p.problem.G.bankChains p.problem.F p.problem.X H ∅ p.problem.U ∧
      p.problem.G.localDeferrals p.problem.F p.problem.X H = ∅ := by
  obtain ⟨M,hM⟩ := cycle_purchase
  refine ⟨(cycleBranchInput.machine.compose M).concatOutput emptyConnectorsQuery.machine,?_⟩
  intro p
  obtain ⟨H,hSub,hRun,hBudget,hJoin,hProt⟩ := hM p.forCycles
  exact ⟨H,hSub,Machine.runs_concatOutput _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ (cycleBranchInput.runs p) hRun) (emptyConnectorsQuery.runs p),
    hBudget,hJoin,empty_bank_chains p.problem,hProt⟩

end WeightedECSS.Bank
