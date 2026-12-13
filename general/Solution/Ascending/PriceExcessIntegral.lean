module

public import Solution.Ascending.PriceExcess
public import Solution.Ascending.PhaseAverage
import Solution.Optimization.SpanningTree
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic

/-! A minimum spanning tree realizes the remaining rank at every price.
The excess is therefore a finite sum of constant-weight price intervals. -/

public section
noncomputable section
open Finset MeasureTheory Set intervalIntegral
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

private theorem minTree_excess_formula {d : Guide G} {x : Point G} {T : Edges G}
    (htail : ∀ t : ℝ, (T.filter (fun e => t < (d e : ℝ))).card =
      (G.components (univ.filter fun e => (d e : ℝ) ≤ t)).card - 1) (t : ℝ) :
    G.priceExcess d x t = ∑ e, (Iio (d e : ℝ)).indicator (fun _ => x e - G.incidence T e) t := by
  have hmass : G.mass (G.incidence T) (univ.filter (fun e => t < (d e : ℝ))) =
      ((T.filter (fun e => t < (d e : ℝ))).card : ℝ) := by
    rw [G.mass_incidence]
    have he : ((Finset.univ : Edges G).filter (fun e => t < (d e : ℝ))) ∩ T =
        T.filter (fun e => t < (d e : ℝ)) := by ext e; simp [and_comm]
    rw [he]
  unfold priceExcess
  rw [← htail,← hmass]
  simp only [mass,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases he : t < (d e : ℝ) <;> simp [indicator,he]

private theorem exists_minTree_excess_formula {d : Guide G} {x : Point G} (hx : G.boxed x)
    (hn : 0 < G.n) (hd : ∀ e, 0 ≤ d e) :
    ∃ T : Edges G, G.mst d = G.mass (realPoint d) T ∧
      ∀ t : ℝ, G.priceExcess d x t = ∑ e, (Iio (d e : ℝ)).indicator (fun _ => x e - G.incidence T e) t := by
  have hd' (e : E G) : 0 ≤ realPoint d e := by change (0 : ℝ) ≤ d e; exact_mod_cast hd e
  obtain ⟨T,_,hT,hmin,htail⟩ := G.exists_minimum_price_tree univ (realPoint d) hd' hn (G.joined_univ_of_boxed hx)
  have hcost (T : Edges G) : G.mass (realPoint d) T = (G.cost d T : ℝ) := by
    simp only [mass,realPoint,cost,Rat.cast_sum]
  let C := {v | ∃ T, G.tree T ∧ v = (G.cost d T : ℝ)}
  have hm : G.mass (realPoint d) T ∈ C := ⟨T,hT,hcost T⟩
  have hlow : ∀ z ∈ C, G.mass (realPoint d) T ≤ z := by
    intro z hz
    obtain ⟨S,hS,rfl⟩ := hz
    rw [← hcost]
    exact hmin S (subset_univ _) hS
  have hM : sInf C = G.mass (realPoint d) T :=
    le_antisymm (csInf_le ⟨_,hlow⟩ hm) (le_csInf ⟨_,hm⟩ hlow)
  exact ⟨T,hM,G.minTree_excess_formula htail⟩

private theorem price_indicator_integrable (w s a b : ℝ) :
    IntervalIntegrable ((Iio w).indicator (fun _ => s)) volume a b := by
  have h : IntervalIntegrable (fun _ : ℝ => s) volume a b := intervalIntegrable_const
  exact ⟨h.1.indicator measurableSet_Iio,h.2.indicator measurableSet_Iio⟩

private theorem integral_price_indicator (s w M : ℝ) (hw : 0 ≤ w) (hM : w ≤ M) :
    (∫ t in (0 : ℝ)..M, (Iio w).indicator (fun _ => s) t) = w*s := by
  have he : (∫ t in (0 : ℝ)..M, (Iio w).indicator (fun _ => s) t) =
      (∫ t in (0 : ℝ)..M, (Iic w).indicator (fun _ => s) t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne w] with t hn _
    have he : t < w ↔ t ≤ w := ⟨le_of_lt,fun h => lt_of_le_of_ne h hn⟩
    simp only [indicator,Set.mem_Iio,Set.mem_Iic,he]
  rw [he]
  change (∫ t in (0 : ℝ)..M, {t : ℝ | t ≤ w}.indicator (fun _ => s) t) = _
  rw [intervalIntegral.integral_indicator ⟨hw,hM⟩,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem priceExcess_integrable {d : Guide G} {x : Point G} (hx : G.boxed x)
    (hn : 0 < G.n) (hd : ∀ e, 0 ≤ d e) (a b : ℝ) :
    IntervalIntegrable (G.priceExcess d x) volume a b := by
  obtain ⟨T,_,hT⟩ := G.exists_minTree_excess_formula hx hn hd
  have hfun : G.priceExcess d x = ∑ e : E G, (Iio (d e : ℝ)).indicator (fun _ => x e - G.incidence T e) := by
    funext t
    rw [hT,Finset.sum_apply]
  rw [hfun]
  exact IntervalIntegrable.sum _ (fun e _ => price_indicator_integrable _ _ a b)

theorem integral_priceExcess_eq {d : Guide G} {x : Point G} (hx : G.boxed x)
    (hn : 0 < G.n) (hd : ∀ e, 0 ≤ d e) {M : ℝ} (hM : ∀ e, (d e : ℝ) ≤ M) :
    (∫ t in (0 : ℝ)..M, G.priceExcess d x t) = G.dot d x - G.mst d := by
  obtain ⟨T,hm,hT⟩ := G.exists_minTree_excess_formula hx hn hd
  simp only [hT]
  rw [integral_finsetSum (fun e _ => price_indicator_integrable _ _ _ _),hm]
  have he : (∑ e, ((d e : ℝ) * G.incidence T e)) = G.mass (realPoint d) T := by
    simp only [incidence,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,Finset.univ_inter,mass,realPoint]
  rw [← he,dot,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  rw [integral_price_indicator _ _ _ (by exact_mod_cast hd e) (hM e),mul_sub]

end WeightedECSS.Graph
