module

public import Solution.Ascending.PriceExcessIntegral
import Mathlib.Tactic

/-! Moving a real phase to its preceding rational breakpoint preserves
all band assignments and weakly decreases the weighted excess. -/

public section
noncomputable section
open Finset Set
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def phaseBreakpoints (d : Guide G) (scales : Finset ℚ) : Finset ℚ :=
  let phases := ((univ : Edges G) ×ˢ scales).image (fun et => d et.1 / et.2)
  insert 1 (phases.filter (fun x => 1 ≤ x ∧ x < qGrid))

theorem phaseBreakpoints_mem {d : Guide G} {scales : Finset ℚ} {q : ℚ}
    (hq : q ∈ G.phaseBreakpoints d scales) : 1 ≤ q ∧ q < qGrid ∧
      (q = 1 ∨ ∃ e : E G, ∃ t ∈ scales, q = d e/t) := by
  rcases mem_insert.mp hq with h | h
  · subst q
    exact ⟨le_rfl,qGrid_gt_one,Or.inl rfl⟩
  · obtain ⟨himage,hlo,hhi⟩ := mem_filter.mp h
    obtain ⟨⟨e,t⟩,he,heq⟩ := mem_image.mp himage
    exact ⟨hlo,hhi,Or.inr ⟨e,t,(mem_product.mp he).2,heq.symm⟩⟩

theorem phaseSnap {d : Guide G} {scales : Finset ℚ} (hsc : ∀ t ∈ scales, 0 < t)
    {θ : ℝ} (hθ : θ ∈ Ico 1 (qGrid : ℝ)) :
    ∃ b ∈ G.phaseBreakpoints d scales, (b : ℝ) ≤ θ ∧
      ∀ e : E G, ∀ t ∈ scales, (d e : ℝ) ≤ (b : ℝ)*(t : ℝ) ↔ (d e : ℝ) ≤ θ*(t : ℝ) := by
  let S := (G.phaseBreakpoints d scales).filter (fun b : ℚ => (b : ℝ) ≤ θ)
  have hs : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_insert_self _ _,by exact_mod_cast hθ.1⟩⟩
  let b := S.max' hs
  have hb : b ∈ S := max'_mem _ _
  have hb0 := G.phaseBreakpoints_mem (mem_filter.mp hb).1
  have hbθ : (b : ℝ) ≤ θ := (mem_filter.mp hb).2
  refine ⟨b,(mem_filter.mp hb).1,hbθ,fun e t ht => ⟨?_,?_⟩⟩
  · intro h
    exact h.trans (mul_le_mul_of_nonneg_right hbθ (by exact_mod_cast (hsc t ht).le))
  · intro h
    by_contra! hbad
    let z := d e / t
    have htR : (0 : ℝ) < t := by exact_mod_cast hsc t ht
    have hzlo : (b : ℝ) < z := by rw [show (z : ℝ) = (d e : ℝ)/(t : ℝ) by simp [z]]; exact (lt_div_iff₀ htR).mpr hbad
    have hzhi : (z : ℝ) ≤ θ := by rw [show (z : ℝ) = (d e : ℝ)/(t : ℝ) by simp [z]]; exact (div_le_iff₀ htR).mpr h
    have h₁ : 1 ≤ z := by
      have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb0.1
      exact_mod_cast hb₁.trans hzlo.le
    have h₂ : z < qGrid := by exact_mod_cast hzhi.trans_lt hθ.2
    have hz : z ∈ S := mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mpr
      ⟨mem_image.mpr ⟨(e,t),mem_product.mpr ⟨mem_univ _,ht⟩,rfl⟩,h₁,h₂⟩),hzhi⟩
    exact (not_lt_of_ge (by exact_mod_cast le_max' S z hz)) hzlo

theorem priceExcess_mul_snap {d : Guide G} {x : Point G} {b t : ℚ} {θ : ℝ}
    (h : ∀ e : E G, (d e : ℝ) ≤ (b : ℝ)*(t : ℝ) ↔ (d e : ℝ) ≤ θ*(t : ℝ)) :
    G.priceExcess d x ((b : ℝ)*(t : ℝ)) = G.priceExcess d x (θ*(t : ℝ)) := by
  have h₁ : (univ : Edges G).filter (fun e => (d e : ℝ) ≤ (b : ℝ)*(t : ℝ)) =
      univ.filter (fun e => (d e : ℝ) ≤ θ*(t : ℝ)) := by
    ext e
    simp only [mem_filter,h]
  have h₂ : (univ : Edges G).filter (fun e => (b : ℝ)*(t : ℝ) < (d e : ℝ)) =
      univ.filter (fun e => θ*(t : ℝ) < (d e : ℝ)) := by
    ext e
    simp only [mem_filter,← not_le,h]
  rw [priceExcess,h₁,h₂,priceExcess]

end WeightedECSS.Graph
