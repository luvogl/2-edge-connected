module

public import Solution.Ascending.Hierarchy
import Mathlib.Tactic

/-! Rounding to the upper ends of the bands produces spaced prices. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

namespace Grid

theorem top_strictMono (p : Grid) (hp : 1 ≤ p.phase) : StrictMono p.top := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [p.top_succ]
  exact lt_mul_of_one_lt_right (p.top_pos hp i) WeightedECSS.qGrid_gt_one

theorem top_ratio (p : Grid) (hp : 1 ≤ p.phase) {i j : ℕ} (h : i < j) :
    p.top i * qGrid ≤ p.top j := by
  rw [← p.top_succ]
  exact (p.top_strictMono hp).monotone (by omega)

end Grid

variable (G : Graph)

theorem band_index_eq {p : Grid} (hp : 1 ≤ p.phase) {d : Guide G} {e : E G} {i j : ℕ}
    (hi : e ∈ G.band d p i) (hj : e ∈ G.band d p j) : i = j := by
  have hq : (0 : ℚ) < qGrid := zero_lt_one.trans WeightedECSS.qGrid_gt_one
  have cmp (i j : ℕ) (hi : e ∈ G.band d p i) (hj : e ∈ G.band d p j) : ¬ i < j := by
    intro h
    have hlim := (le_div_iff₀ hq).mpr (p.top_ratio hp h)
    exact ((mem_filter.mp hj).2.1.not_ge ((mem_filter.mp hi).2.2.trans hlim))
  exact le_antisymm (le_of_not_gt (cmp j i hj hi)) (le_of_not_gt (cmp i j hi hj))

theorem upper_eq_top {d : Guide G} {p : Grid} (hp : 1 ≤ p.phase) {i : ℕ} {e : E G}
    (hi : i < p.count) (he : e ∈ G.band d p i) :
    G.upper d p e = p.top i := by
  unfold upper
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · exact ite_eq_left he
  · intro j _ hj
    exact ite_eq_right (fun hj' => hj (G.band_index_eq hp hj' he))

theorem upper_eq_zero_of_free {d : Guide G} {p : Grid} (hp : 1 ≤ p.phase)
    (hd : G.admissible d) {e : E G} (he : e ∈ G.free) : G.upper d p e = 0 := by
  have hnot (i : ℕ) : e ∉ G.band d p i := by
    intro hi
    have h := (mem_filter.mp hi).2.1
    rw [hd.1 e he] at h
    exact (not_lt_of_ge (div_pos (p.top_pos hp i) (zero_lt_one.trans WeightedECSS.qGrid_gt_one)).le) h
  simp [upper,hnot]

/-- Upper prices have the same zero labels as the original input and positive
price levels separated by at least the grid ratio. -/
theorem upper_spaced {d : Guide G} {p : Grid} (hd : G.admissible d) (hp : G.bands d p) :
    G.spaced (G.upper d p) qGrid := by
  have cases (e : E G) : (e ∈ G.free ∧ G.upper d p e = 0) ∨
      ∃ i < p.count, e ∉ G.free ∧ G.upper d p e = p.top i := by
    by_cases he : e ∈ G.free
    · exact Or.inl ⟨he,G.upper_eq_zero_of_free hp.1 hd he⟩
    · obtain ⟨i,hi,hie⟩ := hp.2.2.2.2.2 e (mem_sdiff.mpr ⟨mem_univ _,he⟩)
      exact Or.inr ⟨i,hi,he,G.upper_eq_top hp.1 hi hie⟩
  constructor
  · intro e
    rcases cases e with ⟨he,hz⟩ | ⟨i,hi,he,hp'⟩
    · exact ⟨hz.ge, iff_of_true hz he⟩
    · have hpos := p.top_pos hp.1 i
      rw [hp']
      exact ⟨hpos.le, iff_of_false hpos.ne' he⟩
  · intro e f he hf
    rcases cases e with ⟨_,hz⟩ | ⟨i,_,_,hp'⟩
    · exact (he.ne' hz).elim
    rcases cases f with ⟨_,hz⟩ | ⟨j,_,_,hq'⟩
    · exact ((hz ▸ hf).not_ge he.le).elim
    rw [hp',hq'] at hf ⊢
    rw [mul_comm]
    exact_mod_cast p.top_ratio hp.1 ((p.top_strictMono hp.1).lt_iff_lt.mp hf)

end WeightedECSS.Graph
