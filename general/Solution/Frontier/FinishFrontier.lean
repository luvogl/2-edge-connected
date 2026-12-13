module

public import Solution.Frontier.CanonicalQuotient
public import Solution.Frontier.ExpandedHierarchy
public import Solution.Frontier.BoundaryPrices
import Mathlib.Tactic

/-! Finish a chosen frontier. The quotient purchase and stored state masks
combine to a state purchase whose price is bounded by the route charge. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

structure ChosenFrontier where
  a : FrontierInput
  members : Finset (Shore a.G)
  front : a.G.frontier a.d a.C a.X a.table members
  boughtBypasses : Edges a.G

namespace ChosenFrontier
variable (f : ChosenFrontier)

abbrev aG := f.a.G

lemma partition : Partition f.a.C f.members := frontier_partition _ _ _ f.front

lemma enough : 2 ≤ f.members.card :=
  at_least_two_members f.partition f.a.cluster_nonempty (fun F hF => (f.front.2.2 F hF).1)

@[reducible, expose] def quotient : QuotientData :=
  f.a.canonicalQuotient f.members f.partition f.enough

abbrev qGraph := f.quotient.graph f.a.d f.boughtBypasses f.a.hD

@[expose] def request : Word := frameWord (graphWord f.qGraph) (setWord f.quotient.terminalMask)

@[expose] def physicalPurchase (B : Finset f.quotient.Label) : Edges f.aG :=
  (f.a.toStopData.stored f.a.stateTable f.front).combine (f.quotient.bought B)

@[expose] def stopScore (F : Shore f.aG) : ℚ :=
  if F.card = 1 then 0 else (f.a.toStopData.best F).elim 0 f.a.toStopData.score

lemma stopScore_real {F : Shore f.aG} (hF : F ∈ f.members) :
    (f.stopScore F : ℝ) = f.a.G.stopPrice f.a.d f.a.C f.a.X f.a.table F := by
  by_cases h : F.card = 1
  · simp [stopScore,stopPrice,h]
  · obtain ⟨i,hi⟩ := f.a.toStopData.best_of_available ((f.front.2.2 F hF).2.2.resolve_left h)
    rw [f.a.toStopData.stopPrice_eq h hi]
    simp [stopScore,h,hi]

@[expose] def fractionalCost (F : Shore f.aG) : ℚ :=
  ∑ e ∈ f.a.G.cut (f.a.G.internal univ f.a.C) F, f.a.d e * f.a.g e

@[expose] def budget : ℚ :=
  (∑ F ∈ f.members, (f.stopScore F + 200*f.fractionalCost F)) + 2500 * f.a.G.cost f.a.d f.boughtBypasses

lemma budget_real :
    (f.budget : ℝ) =
      (∑ F ∈ f.members, f.a.G.stopPrice f.a.d f.a.C f.a.X f.a.table F) +
        400 * (∑ e ∈ f.quotient.inter, (f.a.d e : ℝ) * (f.a.g e : ℝ)) +
        2500 * f.a.G.cost f.a.d f.boughtBypasses := by
  unfold budget
  rw [sum_add_distrib,← mul_sum]
  have hD : (∑ F ∈ f.members,f.fractionalCost F) =
      2 * ∑ e ∈ f.quotient.inter, f.a.d e * f.a.g e :=
    sum_boundaries f.quotient (fun e => f.a.d e * f.a.g e)
  rw [hD]
  push_cast
  have hEq : (∑ F ∈ f.members, (f.stopScore F : ℝ)) = ∑ F ∈ f.members, f.a.G.stopPrice f.a.d f.a.C f.a.X f.a.table F :=
    sum_congr rfl fun _ h => f.stopScore_real h
  rw [hEq]
  ring

theorem finish (hI : f.boughtBypasses ⊆ f.quotient.inter)
    (hHeavy : ∀ e, ∀ h : e ∈ f.quotient.heavy f.a.g, e ∈ f.quotient.inter → ∀ A,
      f.quotient.supplied f.a.g f.boughtBypasses (.subdivision e h) A)
    (hDelete : ∀ v ∈ f.quotient.terminalMask, ∀ A,
      f.quotient.supplied f.a.g f.boughtBypasses (.cluster (f.quotient.member v)) A) :
    ∃ B, MachineSelective.runs f.request (setWord B) ∧
      f.a.G.statePurchase f.a.C f.a.X (f.physicalPurchase B) ∧
      f.a.G.cost f.a.d (f.physicalPurchase B) ≤ f.budget := by
  obtain ⟨B,hB,hJ,hCost⟩ := f.quotient.round_quotient f.a.d f.a.g f.boughtBypasses f.a.hD
    f.a.boxed f.a.cluster_border hI hHeavy hDelete
  have hX : f.a.X = ∅ ∨ f.a.X.card = 2 := by
    by_cases h : f.a.X = ∅
    · exact Or.inl h
    · exact Or.inr (f.a.exits_two h)
  refine ⟨B,hB,assemble_state f.partition hJ (f.a.toStopData.stored f.a.stateTable f.front) f.a.exits_cut hX,?_⟩
  apply (Rat.cast_le (K := ℝ)).mp
  have hPack := f.a.toStopData.combined_cost f.a.stateTable f.front f.a.hD (f.quotient.bought B)
  have hD : 0 ≤ (f.a.G.cost f.a.d f.boughtBypasses : ℝ) := Rat.cast_nonneg.mpr (sum_nonneg (fun e _ => f.a.hD e))
  rw [f.budget_real]
  change ((f.a.G.cost f.a.d (f.physicalPurchase B) : ℚ) : ℝ) ≤ _
  change (f.a.G.cost f.a.d (f.physicalPurchase B) : ℝ) ≤ _ at hPack
  linarith only [hCost,hPack,hD]

end ChosenFrontier
end WeightedECSS.Frontier
