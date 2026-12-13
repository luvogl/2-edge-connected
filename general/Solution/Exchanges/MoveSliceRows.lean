module

public import Solution.Exchanges.MoveSlice
public import Solution.Packing.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-! The normalized direction slice has the packing rows, translated by the base incidence vector. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def moveSliceRows (r : V G) (D : Arcs G) (u : Arc G → ℝ) : Prop :=
  G.packingRows r (G.arcIndicator D + u) ∧ (∑ e ∈ (univ : Arcs G) \ D, u e) = 1/2

theorem packingRows_convex (r : V G) : Convex ℝ {y | G.packingRows r y} := by
  intro x hx y hy a b ha hb he
  change G.packingRows r (a • x + b • y)
  refine ⟨?_,?_,?_⟩
  · intro j
    have hx' := hx.1 j
    have hy' := hy.1 j
    simp only [Set.mem_Icc] at hx' hy' ⊢
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha hx'.1) (mul_nonneg hb hy'.1), by
      have h := add_le_add (mul_le_mul_of_nonneg_left hx'.2 ha) (mul_le_mul_of_nonneg_left hy'.2 hb)
      simpa only [mul_one,he] using h⟩
  · intro v
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,hx.2.1,hy.2.1,← add_mul,he,one_mul]
  · intro S hs
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx.2.2 S hs) ha) (mul_le_mul_of_nonneg_left (hy.2.2 S hs) hb)).trans_eq
      (by rw [← add_mul,he,one_mul])

theorem moveSliceRows_convex (r : V G) (D : Arcs G) : Convex ℝ {u | G.moveSliceRows r D u} := by
  intro x hx y hy a b ha hb he
  have hh := G.packingRows_convex r hx.1 hy.1 ha hb he
  have hlin : a • (G.arcIndicator D + x) + b • (G.arcIndicator D + y) = G.arcIndicator D + (a • x + b • y) := by
    funext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    calc
      _ = (a+b)*G.arcIndicator D j+(a*x j+b*y j) := by ring
      _ = _ := by rw [he,one_mul]
  change G.moveSliceRows r D (a • x + b • y)
  refine ⟨hlin ▸ hh,?_⟩
  have hx' := hx.2
  have hy' := hy.2
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,hx',hy',← add_mul,he,one_mul]

theorem movePoint_rows {r : V G} {D N : Arcs G} (hD : G.packing r D) (hN : G.packing r N) (hn : N ≠ D) :
    G.moveSliceRows r D (G.movePoint D N) := by
  have hm := G.moveSize_pos hD hN hn
  let k := (G.moveSize D N : ℝ)
  let t := 1/(2*k)
  have hk : 1 ≤ k := by dsimp only [k]; exact_mod_cast hm
  have ht0 : 0 ≤ t := div_nonneg zero_le_one (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith : 0 < 2*k)).mpr (by linarith)
  have h := G.packingRows_convex r (G.packing_rows_indicator hD) (G.packing_rows_indicator hN)
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel _ _)
  have hlin : (1-t) • G.arcIndicator D + t • G.arcIndicator N = G.arcIndicator D + G.movePoint D N := by
    funext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,movePoint,t,k]
    have hn' : (G.moveSize D N : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  exact ⟨hlin ▸ h,G.movePoint_sum hm⟩

theorem moveSlice_iff_rows {r : V G} {D : Arcs G} (hD : G.packing r D) (u : Arc G → ℝ) :
    u ∈ G.moveSlice r D ↔ G.moveSliceRows r D u := by
  constructor
  · apply convexHull_min _ (G.moveSliceRows_convex r D)
    rintro _ ⟨N,⟨hN,hd⟩,rfl⟩
    exact G.movePoint_rows hD hN hd
  · intro hu
    obtain ⟨p,hp,hpsum,hpack,hrep⟩ := (G.packing_hull_iff_rows r _).mpr hu.1
    let B : Finset (Arcs G) := univ.filter (fun N => G.packing r N ∧ N ≠ D)
    let w (N : Arcs G) : ℝ := (2*(G.moveSize D N : ℝ))*p N
    have hlo (N : Arcs G) : 0 ≤ w N := mul_nonneg (by positivity) (hp N)
    have hzero (N : Arcs G) (hN : N ∉ B) : w N = 0 := by
      by_cases h : N = D
      · subst N
        simp [w,moveSize]
      · have hpz : p N = 0 := by_contra (fun hP => hN (mem_filter.mpr ⟨mem_univ _,hpack N hP,h⟩))
        simp only [w,hpz,mul_zero]
    have hcoord (i : Arc G) :
        u i = ∑ N, p N * (G.arcIndicator N i - G.arcIndicator D i) := by
      have h := hrep i
      simp only [Pi.add_apply] at h
      simp only [mul_sub,sum_sub_distrib]
      rw [← sum_mul,hpsum,one_mul]
      simp only [arcIndicator,mul_ite,mul_one,mul_zero] at h ⊢
      linarith only [h]
    have hsum : ∑ N ∈ B, w N = 1 := by
      have h := hu.2
      simp only [hcoord,sum_comm (s := (univ : Arcs G) \ D),← mul_sum,G.moveIndicator_sum] at h
      rw [sum_subset (subset_univ B) (fun N _ hN => hzero N hN),show (∑ N, w N) =
        2*∑ N, p N*(G.moveSize D N : ℝ) by simp only [w,mul_sum]; exact sum_congr rfl fun _ _ => by ring,h]
      norm_num
    have hmean : ∑ N ∈ B, w N • G.movePoint D N = u := by
      funext i
      rw [Finset.sum_apply,hcoord]
      simp only [Pi.smul_apply,smul_eq_mul]
      have hremove : (∑ N ∈ B,p N * (G.arcIndicator N i - G.arcIndicator D i)) =
          ∑ N,p N * (G.arcIndicator N i - G.arcIndicator D i) := by
        apply sum_subset (subset_univ B)
        intro N _ hN
        by_cases h : N = D
        · simp [h]
        · have hz : p N = 0 := by_contra (fun hp => hN (mem_filter.mpr ⟨mem_univ _,hpack N hp,h⟩))
          simp [hz]
      rw [← hremove]
      apply sum_congr rfl
      intro N hN
      obtain ⟨_,hNP,hn⟩ := mem_filter.mp hN
      have hM : (0 : ℝ) < G.moveSize D N := by exact_mod_cast G.moveSize_pos hD hNP hn
      simp only [w,movePoint]
      field_simp
    change u ∈ convexHull ℝ (G.movePointSet r D)
    rw [← hmean,← centerMass_eq_of_sum_1 _ _ hsum]
    exact B.centerMass_mem_convexHull (fun N _ => hlo N) (hsum.symm ▸ zero_lt_one) (fun N hN =>
      ⟨N,(mem_filter.mp hN).2,rfl⟩)

end WeightedECSS.Graph
