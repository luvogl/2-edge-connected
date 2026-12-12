module

public import Solution.Flow.RootedCutRounding
public import Solution.Flow.TightCuts
public import Solution.Machines.Batch
public import Solution.Machines.Framing
import Solution.Optimization.ExactLPBridge
import all Solution.Optimization.ExactLP.Rounding.RootedCutLPEncoding
import all Solution.Optimization.ExactLP.Rounding.RootedCutFlows
import all Solution.Optimization.ExactLP.Rounding.RootedCutNetworkEncoding
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.WordEncoding

/-! A bounded-weights interface to the exact rooted cut optimizer. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

structure RootedPurchaseNetwork where
  n : ℕ
  m : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n
  root : Fin n
  demand : ℤ
  enabled : Fin m → Bool
  price : Fin m → ℚ

@[expose] def RootedPurchaseNetwork.feasible (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) : Prop :=
  (∀ a, 0 ≤ p a ∧ p a ≤ if N.enabled a then 1 else 0) ∧
  ∀ U : Finset (Fin N.n), U.Nonempty → N.root ∉ U → (N.demand : ℚ) ≤ directedCutValue N.tail N.head p U

@[expose] def RootedPurchaseNetwork.row (N : RootedPurchaseNetwork) (a : Fin N.m) : Word :=
  frameWord (natWord (N.tail a).val) (frameWord (natWord (N.head a).val) (frameWord [N.enabled a] (ratWord (N.price a))))

@[expose] def RootedPurchaseNetwork.word (N : RootedPurchaseNetwork) : Word :=
  frameWord (frameWord (List.replicate N.n true) (List.replicate N.m true))
    (frameWord (frameWord (natWord N.root.val) (ratWord N.demand)) (wordBatch (List.ofFn N.row)))

noncomputable def Machine.minimumRootedPurchase : Machine := ExactLP.rootedNetworkMaskMachine.toBoundedMachine

private lemma rootedNetworkWord_eq (N : RootedPurchaseNetwork) :
    ExactLP.rootedNetworkWord N.tail N.head N.root N.demand N.enabled N.price = N.word := by
  have hr : ExactLP.rootedArcWord N.tail N.head N.enabled N.price = N.row := by
    funext a
    unfold ExactLP.rootedArcWord RootedPurchaseNetwork.row
    rw [ExactLP.ratWord_eq]
    rfl
  simp only [ExactLP.rootedNetworkWord,RootedPurchaseNetwork.word,ExactLP.rootedArcWords,hr,ExactLP.ratWord_eq]
  rfl

theorem Machine.runs_minimumRootedPurchase (N : RootedPurchaseNetwork) (hN : ∃ p, N.feasible p) :
    ∃ p : Fin N.m → ℚ, N.feasible p ∧ (∀ a, p a = 0 ∨ p a = 1) ∧
      (∀ q, N.feasible q → (∑ a, N.price a * p a) ≤ ∑ a, N.price a * q a) ∧
      Machine.minimumRootedPurchase.runs N.word (List.ofFn (fun a => decide (0 < p a))) := by
  obtain ⟨p,hp,hBinary,hOpt,hRun⟩ :=
    ExactLP.rooted_network_mask_machine_computes N.tail N.head N.root N.demand N.enabled N.price hN
  rw [rootedNetworkWord_eq N] at hRun
  exact ⟨p,hp,hBinary,hOpt,ExactLP.rootedNetworkMaskMachine.runs_toBoundedMachine hRun⟩

end BoundedWeights
