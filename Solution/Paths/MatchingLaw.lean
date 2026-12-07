module

public import Solution.Paths.MatchingLoads
import Solution.Paths.MatchingDecomposition
import Solution.Probability.FiniteMean

/-! Turn matching marginals into a list distribution with linear price and size means. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

variable (G : Graph) {l : ℕ} {s : G.levelState l} {x : Point G}

lemma exists_matching_law (u : Arc G → ℚ)
    (hu : ∀ a, 0 ≤ u a ∧ (u a : ℝ) ≤ G.y s x a)
    (hout : ∀ C, matchingLoad (fun a => G.comp (G.arcEnds a).1) u C ≤ 1)
    (hin : ∀ C, matchingLoad (fun a => G.comp (G.arcEnds a).2) u C ≤ 1) :
    ∃ w : Mix (Arcs G), distribution w ∧ (∀ d ∈ w, G.matching s x d.1) ∧
      ∀ a : Arc G, mean w (fun M => if a ∈ M then 1 else 0) = u a := by
  obtain ⟨w,hw,hM,hm⟩ := exists_bipartite_matching_mix
    (fun a => G.comp (G.arcEnds a).1) (fun a => G.comp (G.arcEnds a).2) u (fun a => (hu a).1) hout hin
  refine ⟨w,hw,?_,?_⟩
  · intro d hd
    exact ⟨fun a ha => (by exact_mod_cast (hM d hd).1 a ha : (0:ℝ) < u a).trans_le (hu a).2,(hM d hd).2⟩
  · intro a
    convert hm a using 3 with M
    by_cases h : a ∈ M <;> simp [h]

lemma mean_matching_weight {u : Arc G → ℚ} {w : Mix (Arcs G)}
    (hm : ∀ a : Arc G, mean w (fun M => if a ∈ M then 1 else 0) = u a)
    (c : Arc G → ℝ) :
    mean w (fun M => ∑ a ∈ M, c a) = ∑ a : Arc G, c a * (u a : ℝ) := by
  classical
  have hh (M : Arcs G) : (∑ a ∈ M, c a) = ∑ a : Arc G, c a * if a ∈ M then 1 else 0 := by
    simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [mean_congr w (g := fun M => ∑ a : Arc G, c a * if a ∈ M then 1 else 0)
    (fun d _ => hh d.1),mean_sum]
  simp only [mean_mul_left,hm]

end BoundedWeights
