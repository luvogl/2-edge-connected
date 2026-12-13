module

public import Solution.Frontier.RoutePurchase
public import Solution.Frontier.IntervalCover
import Mathlib.Tactic

/-! The interval search remembers the latest bypass. A transition visits
one stop, pays its local fractional charge, and pays for a new bypass
only when the symbol changes. A final fallback makes the request total. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier

structure SegmentRoutes where
  width : ℕ
  stops : ℕ
  labels : ℕ
  start : Fin stops → Fin (width+1)
  finish : Fin stops → Fin (width+1)
  available : Fin stops → Bool
  advances : ∀ i, available i = true → start i < finish i
  demand : Fin stops → Bool
  works : Fin stops → Fin (labels+1) → Bool
  no_empty : ∀ i, works i (Fin.last labels) = false
  base : Fin stops → ℚ
  label : Fin (labels+1) → ℚ
  base_nonneg : ∀ i, 0 ≤ base i
  label_nonneg : ∀ e, 0 ≤ label e

namespace SegmentRoutes
variable (a : SegmentRoutes)

abbrev LeafPos := Fin (a.width+1)
abbrev StopId := Fin a.stops
abbrev Memory := Fin (a.labels+1)
abbrev Node := Fin ((a.width+1)*(a.labels+1)+1)
abbrev Job := a.StopId × (a.Memory × a.Memory)
abbrev Ways := Sum a.Job (Sum a.Memory (Fin 1))
abbrev Transition := Fin (a.stops*((a.labels+1)*(a.labels+1))+(a.labels+1+1))

@[expose] def code : a.Ways ≃ a.Transition :=
  (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv |>.trans finProdFinEquiv)
    finSumFinEquiv).trans finSumFinEquiv

@[expose] def node (j : a.LeafPos) (e : a.Memory) : a.Node :=
  (finProdFinEquiv (j,e)).castSucc

@[expose] def sink : a.Node := Fin.last _
@[expose] def source : a.Node := a.node 0 (Fin.last a.labels)
@[expose] def fallback : a.Transition := a.code (.inr (.inr 0))

@[expose] def stepEnabled (j : a.Job) : Bool :=
  a.available j.1 && (if a.demand j.1 then a.works j.1 j.2.2 else decide (j.2.1 = j.2.2))

@[expose] def increment (e f : a.Memory) : ℚ := if e = f then 0 else 2500*a.label f

@[expose] def stepCharge (j : a.Job) : ℚ := a.base j.1 + a.increment j.2.1 j.2.2

lemma stepCharge_nonneg (j : a.Job) : 0 ≤ a.stepCharge j := by
  apply add_nonneg (a.base_nonneg _)
  unfold increment
  split
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (a.label_nonneg _)

@[expose] def rawTail : a.Ways → a.Node
  | .inl j => a.node (a.start j.1) j.2.1
  | .inr (.inl e) => a.node (Fin.last a.width) e
  | .inr (.inr _) => a.source

@[expose] def rawHead : a.Ways → a.Node
  | .inl j => a.node (a.finish j.1) j.2.2
  | .inr _ => a.sink

@[expose] def rawEnabled : a.Ways → Bool
  | .inl j => a.stepEnabled j
  | .inr _ => true

@[expose] def rawPrice : a.Ways → ℚ
  | .inl j => a.stepCharge j
  | .inr (.inl _) => 0
  | .inr (.inr _) => 1 + ∑ j : a.Job,a.stepCharge j

@[reducible, expose] def network : RouteNetwork where
  n := (a.width+1)*(a.labels+1)+1
  m := a.stops*((a.labels+1)*(a.labels+1))+(a.labels+1+1)
  tail := a.rawTail ∘ a.code.symm
  head := a.rawHead ∘ a.code.symm
  source := a.source
  target := a.sink
  enabled := a.rawEnabled ∘ a.code.symm
  spend := a.rawPrice ∘ a.code.symm
  nonneg i := by
    change 0 ≤ a.rawPrice (a.code.symm i)
    rcases a.code.symm i with j | (e | t)
    · exact a.stepCharge_nonneg j
    · exact le_rfl
    · exact add_nonneg (by norm_num) (sum_nonneg (fun j _ => a.stepCharge_nonneg j))

lemma node_injective : Function.Injective (fun p : a.LeafPos × a.Memory => a.node p.1 p.2) :=
  Fin.castSucc_injective _ |>.comp finProdFinEquiv.injective

lemma node_ne_sink (p : a.LeafPos) (e : a.Memory) : a.node p e ≠ a.sink := by
  intro h
  have hh := congrArg Fin.val h
  exact (finProdFinEquiv (p,e)).isLt.ne hh

lemma fallback_run : a.network.Walk {a.fallback} a.source a.sink [a.fallback] := by
  have ht : a.network.tail a.fallback = a.source := by simp [network,fallback,rawTail,Function.comp_apply]
  have hh : a.network.head a.fallback = a.sink := by simp [network,fallback,rawHead,Function.comp_apply]
  have h : a.network.Walk {a.fallback} a.source (a.network.head a.fallback) ([] ++ [a.fallback]) :=
    RouteNetwork.Walk.snoc (a := a.network) a.fallback (.nil _) ht (mem_singleton_self _)
  rw [← hh]
  exact h

lemma fallback_exists : ∃ U l, a.network.Walk U a.source a.sink l ∧ ∀ i ∈ U, a.network.enabled i = true := by
  refine ⟨{a.fallback},[a.fallback],a.fallback_run,?_⟩
  intro i hi
  rw [mem_singleton.mp hi]
  simp [network,fallback,rawEnabled,Function.comp_apply]

lemma nonfallback_price {U : Finset a.Transition} (h : a.fallback ∉ U) :
    (∑ i ∈ U,a.network.spend i) ≤ ∑ j : a.Job,a.stepCharge j := by
  let V := (univ : Finset a.Job).image (fun j => a.code (.inl j))
  have hZero : ∀ i ∈ U \ V, a.network.spend i = 0 := by
    intro i hi
    have hCode : a.code (a.code.symm i) = i := a.code.apply_symm_apply i
    change a.rawPrice (a.code.symm i) = 0
    rcases hType : a.code.symm i with j | (e | t)
    · exact ((mem_sdiff.mp hi).2 (mem_image.mpr ⟨j,mem_univ _,hType ▸ hCode⟩)).elim
    · rfl
    · have hEq : a.fallback = i := by
        rw [hType,show t = 0 from Subsingleton.elim _ _] at hCode
        exact hCode
      exact (h (hEq.symm ▸ (mem_sdiff.mp hi).1)).elim
  have hFun : Function.Injective (fun j : a.Job => a.code (.inl j)) :=
    a.code.injective.comp Sum.inl_injective
  have hSum : (∑ i ∈ V,a.network.spend i) = ∑ j : a.Job,a.stepCharge j := by
    rw [sum_image hFun.injOn]
    apply sum_congr rfl
    intro i _
    simp [network,rawPrice,Function.comp_apply]
  rw [← hSum]
  have hSplit := sum_sdiff (s₁ := U ∩ V) (s₂ := U) (f := a.network.spend) inter_subset_left
  have hDiff : U \ (U ∩ V) = U \ V := by ext i; simp only [mem_sdiff,mem_inter]; tauto
  rw [hDiff,sum_eq_zero hZero,zero_add] at hSplit
  rw [← hSplit]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => a.network.nonneg i)

theorem choose_route : ∃ U, MachineRoute.runs a.network.word (setWord U) ∧
    (∃ l, a.network.Walk U a.source a.sink l ∧ l.toFinset = U) ∧ (∀ i ∈ U, a.network.enabled i = true) ∧
    (a.fallback ∈ U → ¬ ∃ B l, a.fallback ∉ B ∧ a.network.Walk B a.source a.sink l ∧ ∀ i ∈ B, a.network.enabled i = true) ∧
    ∀ B l, a.network.Walk B a.source a.sink l → (∀ i ∈ B, a.network.enabled i = true) →
      (∑ i ∈ U,a.network.spend i) ≤ ∑ i ∈ B,a.network.spend i := by
  obtain ⟨U,hRun,hWalk,hOK,hMin⟩ := cheapest_route a.network a.fallback_exists
  refine ⟨U,hRun,hWalk,hOK,?_,hMin⟩
  rintro hU ⟨B,l,hB,hW,hOn⟩
  have hBound := a.nonfallback_price hB
  have hCost := single_le_sum (f := a.network.spend) (fun i _ => a.network.nonneg i) hU
  have hF : a.network.spend a.fallback = 1 + ∑ i : a.Job,a.stepCharge i := by simp [network,fallback,rawPrice,Function.comp_apply]
  rw [hF] at hCost
  linarith only [hCost,hBound,hMin B l hW hOn]

end SegmentRoutes
end WeightedECSS.Frontier
