module

public import Solution.Optimization.LinearProgram
public import Solution.Optimization.RootedPurchase
import all Solution.Optimization.RootedPurchase
import all Solution.Optimization.LinearProgram
import Solution.Optimization.ExactLPBridge
import all Solution.Optimization.ExactLP.Rounding.RootedCutLPEncoding
import all Solution.Optimization.ExactLP.Rounding.RootedCutFlows
import all Solution.Optimization.ExactLP.Rounding.RootedCutLP
import all Solution.Optimization.ExactLP.Rounding.RootedCutIntegralOptimizer

/-! The explicit flow formulation of rooted cut feasibility. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

def RootedPurchaseNetwork.lp (N : RootedPurchaseNetwork) : RationalLP :=
  ExactLP.rootedFlowLP N.tail N.head N.root N.demand N.enabled N.price

lemma RootedPurchaseNetwork.lp_columns (N : RootedPurchaseNetwork) :
    N.lp.1.length = (N.n+1)*N.m := by
  simp only [RootedPurchaseNetwork.lp,ExactLP.rootedFlowLP,ExactLP.rootedFlowVector,List.length_ofFn]

lemma RootedPurchaseNetwork.capacityColumns_le (N : RootedPurchaseNetwork) : N.m ≤ N.lp.1.length := by
  rw [N.lp_columns]
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

lemma RootedPurchaseNetwork.lp_zeroObjective (N : RootedPurchaseNetwork) (hN : ∀ a, N.price a = 0) :
    N.lp.1 = List.replicate N.lp.1.length 0 := by
  rw [N.lp_columns]
  simp only [RootedPurchaseNetwork.lp,ExactLP.rootedFlowLP,ExactLP.rootedFlowVector,Function.comp_def,hN,neg_zero,ite_self,
    List.ofFn_const]

lemma RootedPurchaseNetwork.lp_rectangular (N : RootedPurchaseNetwork) :
    ∀ row ∈ N.lp.2, row.2.length = N.lp.1.length :=
  ExactLP.rooted_flow_lp_rectangular N.tail N.head N.root N.demand N.enabled N.price

lemma RootedPurchaseNetwork.lp_bounded (N : RootedPurchaseNetwork) : N.lp.bounded :=
  ExactLP.rooted_flow_lp_bounded N.tail N.head N.root N.demand N.enabled N.price

lemma RootedPurchaseNetwork.lp_feasible_iff (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) :
    N.feasible p ↔ ∃ point, N.lp.feasible point ∧ (∀ a : Fin N.m, point[a.val]?.getD 0 = p a) := by
  constructor
  · intro hp
    obtain ⟨f,hf⟩ := (ExactLP.rooted_flow_feasible_projection N.tail N.head N.root N.demand N.enabled p).mp hp
    exact ⟨_,(ExactLP.rooted_flow_lp_feasible_iff N.tail N.head N.root N.demand N.enabled N.price p f).mpr hf,
      fun a => ExactLP.rooted_flow_capacity_at p f a⟩
  · rintro ⟨point,hPoint,hCapacity⟩
    obtain ⟨q,f,hEq,hf⟩ := ExactLP.rooted_flow_lp_vectorize N.tail N.head N.root N.demand N.enabled N.price point hPoint
    have he : p = q := by
      funext a
      rw [hEq] at hCapacity
      exact (hCapacity a).symm.trans (ExactLP.rooted_flow_capacity_at q f a)
    rw [he]
    exact (ExactLP.rooted_flow_feasible_projection N.tail N.head N.root N.demand N.enabled q).mpr ⟨f,hf⟩

lemma RootedPurchaseNetwork.lp_price (N : RootedPurchaseNetwork) {point : List ℚ}
    (h : N.lp.feasible point) :
    lpDot N.lp.1 point = -∑ a : Fin N.m, N.price a * point[a.val]?.getD 0 := by
  obtain ⟨p,f,he,_⟩ :=
    ExactLP.rooted_flow_lp_vectorize N.tail N.head N.root N.demand N.enabled N.price point h
  rw [he]
  change ExactLP.listedDot _ _ = _
  rw [RootedPurchaseNetwork.lp,ExactLP.rooted_flow_lp_objective N.tail N.head N.root N.demand N.enabled N.price p f]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (N.price a * ·) (ExactLP.rooted_flow_capacity_at p f a).symm

noncomputable def Machine.encodeRootedFlowLP : Machine := ExactLP.rootedFlowLPEncoder.toMachine

theorem Machine.runs_encodeRootedFlowLP (N : RootedPurchaseNetwork) :
    Machine.encodeRootedFlowLP.runs N.word N.lp.word := by
  have h := ExactLP.rootedFlowLPEncoder.runs_toMachine
    (ExactLP.rooted_flow_lp_encoder_computes N.tail N.head N.root N.demand N.enabled N.price)
  have hIn : ExactLP.rootedNetworkWord N.tail N.head N.root N.demand N.enabled N.price = N.word :=
    rootedNetworkWord_eq N
  change ExactLP.rootedFlowLPEncoder.toMachine.runs _ (ExactLP.listedLPWord N.lp) at h
  rw [hIn,lp_word_eq] at h
  exact h

end WeightedECSS
