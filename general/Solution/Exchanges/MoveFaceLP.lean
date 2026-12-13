module

public import Solution.Exchanges.MoveCapacities
public import Solution.Flow.FacePrecision
import Solution.Optimization.LPProduct
import Mathlib.Tactic

/-! Add head and slice equalities to the coupled rooted-flow programs. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

open Flow
variable (G : Graph)

@[expose] def moveEquation (k : ℕ) (mask : Fin (G.m+G.m) → Bool) (rhs : ℚ) : List (ℚ × List ℚ) :=
  [⟨rhs,(List.ofFn fun e => if mask e then (1:ℚ) else 0) ++ List.replicate (k-(G.m+G.m)) 0⟩,
   ⟨-rhs,(List.ofFn fun e => if mask e then (-1:ℚ) else 0) ++ List.replicate (k-(G.m+G.m)) 0⟩]

@[expose] def moveFaceRows (r : V G) (D : Arcs G) : List (ℚ × List ℚ) :=
  let n := (G.packingNetwork r).lp.1.length
  let k := n+n
  (List.finRange G.n).flatMap (fun v =>
    G.moveEquation k (fun e => decide ((G.arcEnds (G.bidirectedArc e)).2 = v)) (if v = r then 0 else 2)) ++
    G.moveEquation k (fun e => decide (G.bidirectedArc e ∉ D)) (1/2)

@[expose] def moveFaceLP (r : V G) (D : Arcs G) (p : Fin (G.m+G.m) → ℚ) (w t : ℚ) : RationalLP :=
  ((G.packingNetwork r).faceLP p w t).appendRows (G.moveFaceRows r D)

private theorem moveEquation_rectangular {k : ℕ} (hk : G.m+G.m ≤ k) (mask : Fin (G.m+G.m) → Bool) (rhs : ℚ)
    (row : ℚ × List ℚ) (hr : row ∈ G.moveEquation k mask rhs) : row.2.length = k := by
  simp only [moveEquation,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl <;> simp only [List.length_append,List.length_ofFn,List.length_replicate] <;> omega

private theorem lpDot_padded_prefix (k : ℕ) (mask : Fin (G.m+G.m) → Bool) (sign : ℚ)
    (point : List ℚ) (hpoint : point.length = k) (hk : G.m+G.m ≤ k) :
    lpDot ((List.ofFn fun e => if mask e then sign else 0) ++ List.replicate (k-(G.m+G.m)) 0) point =
      sign * ∑ e, if mask e then point[e.val]?.getD 0 else 0 := by
  let m := G.m+G.m
  let p := point.take m
  let tail := point.drop m
  have hp : p.length = m := List.length_take_of_le (hpoint.symm ▸ hk)
  have h0 := lpDot_append (List.ofFn fun e : Fin m => if mask e then sign else 0)
    (List.replicate (k-m) 0) p tail (by simp only [List.length_ofFn,hp])
  rw [show p ++ tail = point from List.take_append_drop _ _,lpDot_zero,add_zero] at h0
  have h1 := lpDot_ofFn (fun e : Fin m => if mask e then sign else 0) (fun e => p[e.val]?.getD 0)
  rw [point_ofFn p hp] at h1
  rw [h0,h1,mul_sum]
  apply sum_congr rfl
  intro e _
  have hev : e.val < p.length := hp.symm ▸ e.isLt
  have hew : e.val < point.length := by omega
  rw [List.getElem?_eq_getElem hev,List.getElem?_eq_getElem hew]
  have hEq : p[e.val] = point[e.val] := by simp only [p,List.getElem_take]
  simp only [hEq,Option.getD_some]
  split <;> simp

private theorem moveEquation_holds {k : ℕ} (mask : Fin (G.m+G.m) → Bool) (rhs : ℚ) (point : List ℚ)
    (hpoint : point.length = k) (hk : G.m+G.m ≤ k) :
    (∀ row ∈ G.moveEquation k mask rhs, row.1 ≤ lpDot row.2 point) ↔
      (∑ e, if mask e then point[e.val]?.getD 0 else 0) = rhs := by
  simp only [moveEquation,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq]
  rw [G.lpDot_padded_prefix k mask 1 point hpoint hk,G.lpDot_padded_prefix k mask (-1) point hpoint hk,
    one_mul,neg_mul,one_mul,neg_le_neg_iff]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩

theorem moveFaceRows_rectangular (r : V G) (D : Arcs G) (p : Fin (G.m+G.m) → ℚ) (w t : ℚ) :
    ∀ row ∈ (G.moveFaceLP r D p w t).2, row.2.length = (G.moveFaceLP r D p w t).1.length := by
  let N := G.packingNetwork r
  apply RationalLP.appendRows_rectangular _ _ (N.faceLP_rectangular p w t)
  intro row h
  have hk : G.m+G.m ≤ N.lp.1.length+N.lp.1.length :=
    N.capacityColumns_le.trans (Nat.le_add_right _ _)
  refine (show row.2.length = N.lp.1.length+N.lp.1.length from ?_).trans (N.faceLP_columns p w t).symm
  rcases List.mem_append.mp h with h | h
  · obtain ⟨v,_,h⟩ := List.mem_flatMap.mp h
    exact G.moveEquation_rectangular hk _ _ row h
  · exact G.moveEquation_rectangular hk _ _ row h

theorem moveFaceLP_bounded (r : V G) (D : Arcs G) (p : Fin (G.m+G.m) → ℚ) (w t : ℚ) :
    (G.moveFaceLP r D p w t).bounded :=
  RationalLP.appendRows_bounded _ _ ((G.packingNetwork r).faceLP_bounded p w t)

private theorem moveFaceRows_holds (r : V G) (D : Arcs G) (point : List ℚ)
    (hpoint : point.length = (G.packingNetwork r).lp.1.length+(G.packingNetwork r).lp.1.length) :
    (∀ row ∈ G.moveFaceRows r D, row.1 ≤ lpDot row.2 point) ↔
      G.moveEqualities r D 1 (fun e => point[e.val]?.getD 0) := by
  let N := G.packingNetwork r
  have hk : G.m+G.m ≤ N.lp.1.length+N.lp.1.length :=
    N.capacityColumns_le.trans (Nat.le_add_right _ _)
  have he := G.moveEquation_holds (fun e => decide (G.bidirectedArc e ∉ D)) (1/2) point hpoint hk
  have hv (v : V G) := G.moveEquation_holds (fun e => decide ((G.arcEnds (G.bidirectedArc e)).2 = v))
    (if v = r then 0 else 2) point hpoint hk
  constructor
  · intro hn
    refine ⟨fun v => ?_,?_⟩
    · have h := (hv v).mp (fun row hr => hn row (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,List.mem_finRange v,hr⟩)))
      simpa only [moveHeadSum,decide_eq_true_eq,mul_one] using h
    · have h := he.mp (fun row hr => hn row (List.mem_append_right _ hr))
      simpa only [moveOutsideSum,decide_eq_true_eq] using h
  · intro h row hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v,_,hr⟩ := List.mem_flatMap.mp hr
      exact (hv v).mpr (by simpa only [moveHeadSum,decide_eq_true_eq,mul_one] using h.1 v) row hr
    · exact he.mpr (by simpa only [moveOutsideSum,decide_eq_true_eq] using h.2) row hr

theorem moveFaceLP_lifts (r : V G) (D : Arcs G) (p y z : Fin (G.m+G.m) → ℚ) (w t : ℚ)
    (hy : (G.packingNetwork r).feasible y) (hz : (G.packingNetwork r).feasible z)
    (he : G.moveEqualities r D 1 y) (hc : ∀ a, t*y a+(w-t)*z a = p a) :
    ∃ point, (G.moveFaceLP r D p w t).feasible point ∧ ∀ a : Fin (G.m+G.m), point[a.val]?.getD 0 = y a := by
  let N := G.packingNetwork r
  obtain ⟨point,hpt,ha⟩ := N.faceLP_lifts p w t y z hy hz hc
  have hlen : point.length = N.lp.1.length+N.lp.1.length := hpt.1.trans (N.faceLP_columns p w t)
  refine ⟨point,((N.faceLP p w t).appendRows_feasible _ _).mpr ⟨hpt,(G.moveFaceRows_holds r D point hlen).mpr ?_⟩,ha⟩
  rw [show (fun e : Fin (G.m+G.m) => point[e.val]?.getD 0) = y from funext ha]
  exact he

theorem moveFaceLP_projects (r : V G) (D : Arcs G) (p : Fin (G.m+G.m) → ℚ) (w t : ℚ)
    (point : List ℚ) (hpt : (G.moveFaceLP r D p w t).feasible point) :
    let N := G.packingNetwork r
    ∃ y z : Fin (G.m+G.m) → ℚ, N.feasible y ∧ N.feasible z ∧ G.moveEqualities r D 1 y ∧
      (∀ a, point[a.val]?.getD 0 = y a) ∧ (∀ a, t*y a+(w-t)*z a = p a) := by
  let N := G.packingNetwork r
  obtain ⟨hOld,hNew⟩ := ((N.faceLP p w t).appendRows_feasible _ _).mp hpt
  obtain ⟨y,z,hy,hz,hCoord,hR⟩ := N.faceLP_projects p w t point hOld
  have hlen : point.length = N.lp.1.length+N.lp.1.length := hOld.1.trans (N.faceLP_columns p w t)
  have he := (G.moveFaceRows_holds r D point hlen).mp hNew
  rw [show (fun e : Fin (G.m+G.m) => point[e.val]?.getD 0) = y from funext hCoord] at he
  exact ⟨y,z,hy,hz,he,hCoord,hR⟩

end WeightedECSS.Graph
