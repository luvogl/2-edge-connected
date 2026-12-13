module

public import Solution.Ascending.MergerMatchingData
public import Solution.Ascending.MergerBankBudget
public import Solution.Ascending.TerminalPenaltyBudget
import Solution.Paths.ProvisionalCounts
import Solution.Ascending.SmallDeferralBudget
import Solution.Graph.Connectivity
import Solution.Graph.PathComponents
import Solution.Optimization.Mean
import Solution.Parameters
import Mathlib.Tactic

/-! Bound the open-chain count, nonterminal incidence, and two-cycle count of the provisional matching. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

variable (c : Merger)

abbrev pieces (R J : Edges c.G) := (c.scopedGraph.openPieces (c.scopedForest \ R) J).card
abbrev twoCycles (R J : Edges c.G) := c.scopedGraph.twoCycleCount (c.scopedForest \ R) J
abbrev smallError := penaltyBound periodB (¬ c.save)*c.kids.card + c.a.F c.i c.C

theorem small_error_lower : 1 ≤ c.smallError := by
  have h := c.a.merger_F_lower c.ready.1 c.large.1
  have hU := c.a.total_account_nonnegative c.ready.1 c.i c.C
  have hb : 0 ≤ penaltyBound periodB (¬ c.save) * (c.kids.card : ℝ) :=
    mul_nonneg (large_budget_b_nonnegative c.save) (Nat.cast_nonneg _)
  change 1 ≤ penaltyBound periodB (¬ c.save)*c.kids.card + c.a.F c.i c.C
  linarith only [h,hU,hb]

theorem mean_open_pieces {R : Edges c.G} (hR : c.Splits R) (w : Mix (Edges c.G)) (hw : distribution w)
    (hMatch : ∀ a ∈ w, c.Matching a.1) (hMean : (c.kids.card : ℝ)-271*c.smallError ≤ mean w (fun J => J.card)) :
    mean w (fun J => c.pieces R J) ≤ 275*c.smallError := by
  have hM : mean w (fun J => (c.pieces R J : ℝ)+(J.card : ℝ)) = mean w (fun _ => (c.kids.card : ℝ)+(R.card : ℝ)) := by
    apply mean_congr_support
    intro a ha
    have h := c.scopedGraph.openPieces_count (c.provisional (hMatch a ha) hR)
    rw [c.scoped_count] at h
    exact_mod_cast h
  rw [mean_add,mean_const,hw.2,Rat.cast_one,one_mul] at hM
  have hF := c.a.merger_F_lower c.ready.1 c.large.1
  have hNon : 0 ≤ penaltyBound periodB (¬ c.save)*(c.kids.card : ℝ) :=
    mul_nonneg (large_budget_b_nonnegative c.save) (Nat.cast_nonneg _)
  have hU : c.a.U c.i c.C ≤ c.smallError := by
    change _ ≤ penaltyBound periodB (¬ c.save)*(c.kids.card : ℝ) + c.a.F c.i c.C
    linarith only [hF,hNon]
  linarith only [hM,hMean,hR.count,hU]

theorem scoped_same_bank {e f : E c.G} (he : e ∈ c.X) (hf : f ∈ c.X) :
    c.scopedGraph.sameLocalBank c.scopedForest e f ↔ c.Q.sameLocalBank c.old e f := by
  obtain ⟨he₀,he₁⟩ := (mem_filter.mp (c.external_supported he)).2
  obtain ⟨hf₀,hf₁⟩ := (mem_filter.mp (c.external_supported hf)).2
  have hr {u v : V c.Q} (hu : u ∈ c.scope) (hv : v ∈ c.scope) :
      c.scopedGraph.component c.scopedForest (c.projectVertex u) = c.scopedGraph.component c.scopedForest (c.projectVertex v) ↔
        c.Q.component c.old u = c.Q.component c.old v := by
    rw [c.scopedGraph.component_eq_iff,c.Q.component_eq_iff,
      c.Q.shoreGraph_joined c.scope c.scope_pos c.scopedForest_supported hu hv,c.scope_child_joined hu]
  rw [c.scopedGraph.sameLocalBank_iff_endpoints (c.scoped_between e he) (c.scoped_between f hf),
    c.Q.sameLocalBank_iff_endpoints (c.external_between e he) (c.external_between f hf)]
  simp only [bankEndpoint,arcEnds,Bool.false_eq_true,ite_true,ite_false,Prod.fst_swap]
  exact or_congr (and_congr (hr he₀ hf₀) (hr he₁ hf₁)) (and_congr (hr he₀ hf₁) (hr he₁ hf₀))

theorem scoped_complementary_subset : c.scopedGraph.complementaryLabels c.scopedForest c.X c.scopedEligible ⊆ c.complementary := by
  intro e he
  obtain ⟨he, a,ha,b,hb,hBank,hOpp⟩ := mem_filter.mp he
  obtain ⟨heX,he₀,he₁⟩ := mem_filter.mp he
  obtain ⟨he₀',he₁'⟩ := (mem_filter.mp (c.external_supported heX)).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨heX,(c.scoped_eligible_vertex _ he₀').mp he₀,
    (c.scoped_eligible_vertex _ he₁').mp he₁⟩,
    a,ha,b,hb,(c.scoped_same_bank heX ha).mp hBank,⟨hOpp.1,(c.scoped_same_bank ha hb).mp hOpp.2.1,?_⟩⟩
  intro q hq
  have hSub : ({a,b} : Edges c.G) ⊆ c.Q.internal univ c.scope :=
    (insert_subset ha (singleton_subset_iff.mpr hb)).trans c.external_supported
  obtain ⟨f,hf,hqF⟩ := c.Q.incident_of_positive_degree hq
  have hscope : q ∈ c.scope := hqF.elim (fun h => h ▸ (mem_filter.mp (hSub hf)).2.1)
    (fun h => h ▸ (mem_filter.mp (hSub hf)).2.2)
  have hScopeUnion := union_subset c.scopedForest_supported hSub
  have hqd : 0 < c.scopedGraph.degree {a,b} (c.projectVertex q) := by
    rw [c.Q.shoreGraph_degree c.scope c.scope_pos hSub hscope]
    exact hq
  have hD := hOpp.2.2 (c.projectVertex q) hqd
  rw [c.Q.shoreGraph_degree c.scope c.scope_pos hScopeUnion hscope] at hD
  have hCut : c.Q.cut c.old {q} = c.Q.cut c.scopedForest {q} := by
    apply eq_of_superset_of_card_ge (c.Q.cut_mono (filter_subset _ _) _)
    exact (c.scope_degree q hscope).ge
  change (c.Q.cut (c.old ∪ {a,b}) {q}).card ≤ 2
  rw [c.Q.cut_union,hCut,← c.Q.cut_union]
  exact hD

theorem mean_two_cycle_count {R : Edges c.G} (hR : c.Splits R) (w : Mix (Edges c.G)) (hw : distribution w)
    (hMatch : ∀ a ∈ w, c.Matching a.1) (hMarg : ∀ e, mean w (fun J => c.G.incidence J e) ≤ c.a.x e) :
    mean w (fun J => c.twoCycles R J) ≤ c.complementaryMass := by
  let Z := c.complementary
  have hOn (a : Edges c.G × ℚ) (ha : a ∈ w) :
      (c.twoCycles R a.1 : ℝ) ≤ ∑ e ∈ Z, c.G.incidence a.1 e := by
    let L := c.scopedGraph.twoCycleLabels (c.scopedForest \ R) a.1
    have hL : L ⊆ Z ∩ a.1 := subset_inter
      ((c.scopedGraph.twoCycle_complementary (c.provisional (hMatch a ha) hR)).trans c.scoped_complementary_subset)
      (c.scopedGraph.twoCycleLabels_subset _ _)
    have hh := card_le_card hL
    have hEq : (c.twoCycles R a.1 : ℝ) = L.card := by rw [c.scopedGraph.twoCycleLabels_count]
    rw [hEq]
    simp only [incidence,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [filter_mem_eq_inter]
    exact_mod_cast hh
  calc
    _ ≤ mean w (fun J => ∑ e ∈ Z, c.G.incidence J e) := mean_mono_support w hw.1 hOn
    _ = ∑ e ∈ Z, mean w (fun J => c.G.incidence J e) := mean_finset_sum w Z _
    _ ≤ _ := sum_le_sum fun e _ => hMarg e

end WeightedECSS.Graph.Climb.Merger
