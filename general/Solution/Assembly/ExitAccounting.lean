module

public import Solution.Assembly.PartitionAccounting
public import Solution.Assembly.ComparisonQuotient
import Solution.Frontier.BoundaryPrices
import Solution.Frontier.StopStates
import Mathlib.Tactic

/-! A comparison's internal exits are paid at their two incident
frontier members, at most twice per joining label. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph Frontier

variable {G : Graph} {C F : Shore G} {O : Edges G}

lemma internal_exit_cut : G.internal (G.cut O F) C = G.cut (G.internal O C) F := by
  ext e
  simp only [internal,mem_filter,Graph.mem_cut_iff]
  tauto

namespace FrontierInputQuotient
variable (a : FrontierInput) (F : Finset (Shore a.G)) (O : Edges a.G)
variable (p : Partition a.C F) (hTwo : 2 ≤ F.card)

include p hTwo in
lemma exit_cost :
    (∑ D ∈ F,a.G.cost a.d (a.G.internal (a.G.cut O D) a.C)) =
      2 * a.G.cost a.d (O ∩ a.G.interCluster a.C F) := by
  let q := model a F p hTwo
  let w (e : E a.G) : ℚ := if e ∈ O then a.d e else 0
  have hw (D : Shore a.G) :
      a.G.cost a.d (a.G.internal (a.G.cut O D) a.C) =
        ∑ e ∈ a.G.cut (a.G.internal univ a.C) D,w e := by
    rw [internal_exit_cut,cost,← sum_filter]
    congr 1
    ext e
    simp only [internal,mem_filter,a.G.mem_cut_iff,mem_univ,true_and]
    tauto
  have hB : a.G.cost a.d (O ∩ a.G.interCluster a.C F) = ∑ e ∈ q.inter,w e := by
    rw [cost,← sum_filter]
    congr 1
    ext e
    simp only [mem_inter,mem_filter,QuotientData.inter,q,and_comm]
  change (∑ D ∈ q.members,a.G.cost a.d (a.G.internal (a.G.cut O D) a.C)) = _
  rw [sum_congr rfl fun D _ => hw D,hB]
  exact sum_boundaries q w

end FrontierInputQuotient

lemma stop_price_upper (a : FrontierInput) {F : Shore a.G}
    {t : State a.G} (ht : t ∈ a.table) (hStop : a.G.canStop a.C a.X F t) :
    a.G.stopPrice a.d a.C a.X a.table F ≤
      (a.G.cost a.d t.bought + a.G.cost a.d (a.G.internal t.exits a.C) : ℚ) := by
  by_cases h : F.card = 1
  · rw [stopPrice,ite_eq_left h]
    exact Rat.cast_nonneg.mpr (add_nonneg (sum_nonneg fun e _ => a.hD e) (sum_nonneg fun e _ => a.hD e))
  · obtain ⟨i,hi⟩ := a.toStopData.best_of_available ⟨t,ht,hStop⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp ht
    have hJ : a.toStopData.valid F j := by
      change a.G.canStop a.C a.X F (a.table.get j)
      rwa [hj]
    rw [a.toStopData.stopPrice_eq h hi]
    have hComp := (a.toStopData.best_spec hi).2 j hJ
    change a.toStopData.score i ≤ _ at hComp
    unfold StopData.score at hComp
    rw [hj] at hComp
    exact Rat.cast_le.mpr hComp

end WeightedECSS.Assembly
