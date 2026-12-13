module

public import Solution.Exchanges.RankDefect
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

/-! Normalize each outgoing packing direction to the same positive mass outside the base packing. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def moveSize (D N : Arcs G) : ℕ := (N \ D).card

@[expose] def movePoint (D N : Arcs G) : Arc G → ℝ :=
  fun a => (G.arcIndicator N a - G.arcIndicator D a)/(2*(G.moveSize D N : ℝ))

@[expose] def movePointSet (r : V G) (D : Arcs G) : Set (Arc G → ℝ) :=
  G.movePoint D '' {N | G.packing r N ∧ N ≠ D}

@[expose] def moveSlice (r : V G) (D : Arcs G) : Set (Arc G → ℝ) :=
  convexHull ℝ (G.movePointSet r D)

theorem moveSize_pos {r : V G} {D N : Arcs G} (hD : G.packing r D) (hN : G.packing r N) (hne : N ≠ D) :
    0 < G.moveSize D N := by
  by_contra! h
  have he : N \ D = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have hsub := sdiff_eq_empty_iff_subset.mp he
  have hC : N.card = D.card := (G.packing_card hN).trans (G.packing_card hD).symm
  exact hne (eq_of_subset_of_card_le hsub hC.ge)

theorem moveSize_le {r : V G} {D N : Arcs G} (hN : G.packing r N) : G.moveSize D N ≤ 2*(G.n-1) := by
  rw [← G.packing_card hN]
  exact card_le_card sdiff_subset

theorem moveIndicator_sum (D N : Arcs G) :
    (∑ e ∈ (univ : Arcs G) \ D, (G.arcIndicator N e - G.arcIndicator D e)) = G.moveSize D N := by
  simp only [moveSize,arcIndicator,sum_sub_distrib,← sum_filter]
  have he : ((univ : Arcs G) \ D).filter (· ∈ N) = N \ D := by ext a; simp [and_comm]
  have hz : ((univ : Arcs G) \ D).filter (· ∈ D) = ∅ := by ext a; simp
  rw [he,hz,sum_empty,sub_zero]
  simp

theorem movePoint_sum {D N : Arcs G} (hn : 0 < G.moveSize D N) :
    (∑ e ∈ (univ : Arcs G) \ D, G.movePoint D N e) = 1/2 := by
  unfold movePoint
  rw [← sum_div,G.moveIndicator_sum]
  have h : (0 : ℝ) < G.moveSize D N := by exact_mod_cast hn
  field_simp

theorem movePoint_inj {r : V G} {D N Y : Arcs G} (hD : G.packing r D)
    (hN : G.packing r N) (hY : G.packing r Y) (hn : N ≠ D) (hy : Y ≠ D)
    (h : G.movePoint D N = G.movePoint D Y) : N = Y := by
  have hN0 : (0 : ℝ) < G.moveSize D N := by exact_mod_cast G.moveSize_pos hD hN hn
  have hY0 : (0 : ℝ) < G.moveSize D Y := by exact_mod_cast G.moveSize_pos hD hY hy
  ext e
  have he := congrFun h e
  unfold movePoint arcIndicator at he
  by_cases hd : e ∈ D <;> by_cases heN : e ∈ N <;> by_cases heY : e ∈ Y <;>
    simp_all [div_eq_zero_iff, hN0.ne', hY0.ne']
  field_simp at he
  linarith

theorem moveSlice_convex (r : V G) (D : Arcs G) : Convex ℝ (G.moveSlice r D) :=
  convex_convexHull ℝ _

theorem movePoint_mem {r : V G} {D N : Arcs G} (hN : G.packing r N) (hne : N ≠ D) :
    G.movePoint D N ∈ G.moveSlice r D := subset_convexHull ℝ _ ⟨N,⟨hN,hne⟩,rfl⟩

theorem moveSlice_extreme_is_move {r : V G} {D : Arcs G} {v : Arc G → ℝ}
    (hv : v ∈ (G.moveSlice r D).extremePoints ℝ) :
    ∃ N, G.packing r N ∧ N ≠ D ∧ G.movePoint D N = v := by
  obtain ⟨N,⟨hN,hd⟩,h⟩ := extremePoints_convexHull_subset hv
  exact ⟨N,hN,hd,h⟩

private theorem score_difference (f : (Arc G → ℝ) →L[ℝ] ℝ) (D N : Arcs G) :
    f (fun a => G.arcIndicator N a - G.arcIndicator D a) =
      (∑ a ∈ N, f (Pi.single a 1)) - ∑ a ∈ D, f (Pi.single a 1) := by
  have hI (M : Arcs G) : G.arcIndicator M = ∑ a ∈ M, Pi.single a (1 : ℝ) := by
    funext a
    simp only [arcIndicator,Finset.sum_apply,Pi.single_apply,← Finset.sum_filter]
    by_cases h : a ∈ M
    · have he : M.filter (a = ·) = {a} := by ext e; simp only [mem_filter,mem_singleton]; aesop
      rw [he,Finset.sum_singleton,ite_eq_left h]
    · have he : M.filter (a = ·) = ∅ := by ext e; simp only [mem_filter,notMem_empty,iff_false]; aesop
      rw [he,sum_empty,ite_eq_right h]
  change f (G.arcIndicator N - G.arcIndicator D) = _
  rw [map_sub,hI N,hI D,map_sum,map_sum]

set_option maxHeartbeats 440000 in
theorem moveSlice_vertex_is_neighbor {r : V G} {D N : Arcs G} (hD : G.packing r D)
    (hN : G.packing r N) (hn : N ≠ D)
    (h : G.movePoint D N ∈ (G.moveSlice r D).extremePoints ℝ) : G.neighbor r D N := by
  let P := G.movePointSet r D
  let v := G.movePoint D N
  let others := P \ {v}
  have hP : P.Finite := (Set.toFinite {N : Arcs G | G.packing r N ∧ N ≠ D}).image (G.movePoint D)
  have hf : others.Finite := hP.subset Set.sdiff_subset
  have hno : v ∉ convexHull ℝ others := by
    have hc : Convex ℝ (G.moveSlice r D \ {v}) :=
      ((G.moveSlice_convex r D).mem_extremePoints_iff_convex_sdiff.mp h).2
    have hsub : others ⊆ G.moveSlice r D \ {v} :=
      fun x hx => ⟨subset_convexHull ℝ P hx.1,hx.2⟩
    have hHull : convexHull ℝ others ⊆ G.moveSlice r D \ {v} := convexHull_min hsub hc
    exact fun hv' => (hHull hv').2 (Set.mem_singleton v)
  have hClosed : IsClosed (convexHull ℝ others) := hf.isClosed_convexHull ℝ
  obtain ⟨f,s,hf,hv⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ others) hClosed hno
  let g (a : Arc G) := f (Pi.single a 1) - (if a ∈ D then 0 else 2*f v)
  have hScore (Y : Arcs G) (hY : G.packing r Y) (hy : Y ≠ D) :
      (∑ a ∈ Y,g a) - ∑ a ∈ D,g a = 2*(G.moveSize D Y : ℝ)*(f (G.movePoint D Y)-f v) := by
    have hsize : (0 : ℝ) < G.moveSize D Y := by exact_mod_cast G.moveSize_pos hD hY hy
    have hScale : (fun a => G.arcIndicator Y a - G.arcIndicator D a) =
        (2*(G.moveSize D Y : ℝ)) • G.movePoint D Y := by
      funext a
      simp only [movePoint,Pi.smul_apply,smul_eq_mul]
      field_simp
    have hd := G.score_difference f D Y
    rw [hScale,map_smul,smul_eq_mul] at hd
    have hDzero : (∑ a ∈ D, if a ∈ D then (0 : ℝ) else 2*f v) = 0 := sum_eq_zero fun j hj => ite_eq_left hj
    have hYsum : (∑ a ∈ Y, if a ∈ D then (0 : ℝ) else 2*f v) = 2*(G.moveSize D Y : ℝ)*f v := by
      calc
        _ = ∑ a ∈ Y, if a ∉ D then (2*f v : ℝ) else 0 := by
          apply sum_congr rfl
          intro a _
          by_cases h : a ∈ D <;> simp [h]
        _ = ∑ _ ∈ Y \ D, (2*f v : ℝ) := by rw [← sum_filter,sdiff_eq_filter]
        _ = _ := by simp only [sum_const,nsmul_eq_mul,moveSize]; ring
    simp only [g,sum_sub_distrib,hDzero,sub_zero,hYsum]
    linarith only [hd]
  refine ⟨hD,hN,Ne.symm hn,⟨g,?_,?_⟩⟩
  · have hh := hScore N hN hn
    simp only [v,sub_self,mul_zero] at hh
    linarith
  · intro Y hY hy hy'
    have hY' : G.movePoint D Y ∈ others := by
      refine ⟨⟨Y,⟨hY,hy⟩,rfl⟩,?_⟩
      intro he
      exact hy' (G.movePoint_inj hD hY hN hy hn he)
    have hYlt := (hf _ (subset_convexHull ℝ _ hY')).trans hv
    have hs := hScore Y hY hy
    have hsize : (0 : ℝ) < G.moveSize D Y := by exact_mod_cast G.moveSize_pos hD hY hy
    have hneg := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℝ) < 2) hsize) (sub_neg.mpr hYlt)
    linarith only [hs,hneg]

end WeightedECSS.Graph
