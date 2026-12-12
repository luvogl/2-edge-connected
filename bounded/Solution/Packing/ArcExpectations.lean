module

public import Model
import Solution.Probability.FiniteMean

/-! Arc marginals bound the expected price of an arborescence pair. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

theorem mean_arc_weight_le {x : Point G} {r : V G} {w : Mix (Pair G)}
    (hw : G.packing x r w) {c : Arc G → ℝ} (hc : ∀ a, 0 ≤ c a) :
    mean w (fun D => ∑ a ∈ D.1 ∪ D.2, c a) ≤
      ∑ a : Arc G, c a * (if a.1 ∈ G.free then 1 else x a.1) := by
  classical
  let used := fun (a : Arc G) (D : Pair G) => if a ∈ D.1 ∪ D.2 then (1 : ℝ) else 0
  have hpoint (D : Pair G) : (∑ a ∈ D.1 ∪ D.2, c a) = ∑ a : Arc G, c a * used a D := by
    simp only [used, mul_ite, mul_one, mul_zero, ← sum_filter]
    congr 1
    ext a
    simp
  calc
    _ = mean w (fun D => ∑ a : Arc G, c a * used a D) := mean_congr w fun d _ => hpoint d.1
    _ = ∑ a : Arc G, c a * mean w (used a) := by rw [mean_sum]; simp_rw [mean_mul_left]
    _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hw.2.2 a) (hc a)

theorem mean_arcPrice_le {x : Point G} {r : V G} {w : Mix (Pair G)} (hw : G.packing x r w) :
    mean w G.arcPrice ≤ 2 * G.z x := by
  classical
  apply (mean_arc_weight_le G hw (c := fun a => (G.c a.1 : ℝ)) (fun a => by exact_mod_cast G.nonneg a.1)).trans_eq
  rw [Fintype.sum_prod_type]
  have hzero (e : E G) (he : e ∈ G.free) : (G.c e : ℝ) = 0 := by
    exact_mod_cast (show G.c e = 0 by simpa [free] using he)
  have hterm (e : E G) :
      (G.c e : ℝ) * (if e ∈ G.free then 1 else x e) = if e ∈ G.links then G.c e * x e else 0 := by
    have hl : e ∈ G.links ↔ e ∉ G.free := by simp [links]
    by_cases he : e ∈ G.free <;> simp [he, hl, hzero]
  simp only [hterm, Fintype.sum_bool, ← two_mul, ← mul_sum]
  unfold z spend
  congr 1
  rw [← sum_filter]
  congr 1
  ext e
  simp

end BoundedWeights
