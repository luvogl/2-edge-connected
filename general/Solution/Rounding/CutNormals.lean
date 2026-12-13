module

public import Solution.Rounding.SearchRegion
public import Mathlib.Data.Matrix.Mul
import Solution.Ascending.Hierarchy
import Mathlib.Tactic

/-! Convert a violated row to the outward normal of a central cut.
Fixed coordinates contribute the same constant on both sides. -/

public section
noncomputable section
open Finset
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Rounding
open Graph

variable (G : Graph)

@[expose] def liftNormal (d : Guide G) : Fin (Dimension G) → ℚ :=
  Fin.addCases (fun e => if e ∈ G.fixedEdges then 0 else d e) (fun _ => 0)

@[expose] def dotAt (d : Fin (Dimension G) → ℚ) (v : Fin (Dimension G) → ℝ) : ℝ :=
  (fun i => (d i : ℝ)) ⬝ᵥ v

lemma dot_liftNormal (d : Guide G) (v : Fin (Dimension G) → ℝ) :
    dotAt G (liftNormal G d) v + (G.cost d G.fixedEdges : ℝ) = G.dot d (project G v) := by
  unfold dotAt dotProduct liftNormal project cost Graph.dot
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,Rat.cast_zero,zero_mul,sum_const_zero,add_zero,Rat.cast_sum]
  have h : (G.fixedEdges : Edges G) = univ.filter (· ∈ G.fixedEdges) := by ext; simp
  have hSum : (∑ e ∈ G.fixedEdges, (d e : ℝ)) = ∑ e, if e ∈ G.fixedEdges then (d e : ℝ) else 0 := by
    calc
      _ = ∑ e ∈ univ.filter (· ∈ G.fixedEdges), (d e : ℝ) := congrArg (fun A : Edges G => ∑ e ∈ A, (d e : ℝ)) h
      _ = _ := sum_filter (fun e => e ∈ G.fixedEdges) (fun e => (d e : ℝ))
  rw [hSum]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ G.fixedEdges <;> simp [he]

lemma liftNormal_lt {d : Guide G} {u v : Fin (Dimension G) → ℝ}
    (h : G.dot d (project G u) < G.dot d (project G v)) :
    dotAt G (liftNormal G d) u < dotAt G (liftNormal G d) v := by
  linarith only [h,dot_liftNormal G d u,dot_liftNormal G d v]

lemma liftNormal_le {d : Guide G} {u v : Fin (Dimension G) → ℝ}
    (h : G.dot d (project G u) ≤ G.dot d (project G v)) :
    dotAt G (liftNormal G d) u ≤ dotAt G (liftNormal G d) v := by
  linarith only [h,dot_liftNormal G d u,dot_liftNormal G d v]

lemma dot_neg (d : Guide G) (x : Point G) :
    G.dot (fun e => -d e) x = -G.dot d x := by
  simp only [Graph.dot,Rat.cast_neg,neg_mul,sum_neg_distrib]

lemma thin_normal {assembly : Machine} {x y : Point G} {w : Word}
    (hv : G.thinViolation kappa x w) (hy : G.diamond assembly y) :
    G.dot (fun e => -G.c e) y < G.dot (fun e => -G.c e) x := by
  obtain ⟨T,r,U,hT,hU,hFail,_⟩ := hv
  have hh := hy.2.1 T hT r U hU
  unfold thinRow at hh hFail
  simp only [dot_neg,G.z_eq_dot] at hh hFail ⊢
  linarith only [hh,lt_of_not_ge hFail]

lemma terminal_normal {assembly : Machine} {x y : Point G} {d : Guide G} {p : Grid} {T : Terminal G}
    (hd : G.admissible d) (hp : G.grid d p) (hT : G.hist d p T)
    {U : Finset (Shore G)} {J : Edges G} (hJ : G.rowIndex T U J) (hv : ¬ G.terminalRow T U J x)
    (hy : G.diamond assembly y) :
    G.dot (fun e => -G.terminalNormal T U J e) y < G.dot (fun e => -G.terminalNormal T U J e) x := by
  have hh := (hy.2.2 d hd p hp).1 T hT U J hJ
  unfold terminalRow at hh hv
  simp only [dot_neg,G.dot_terminal]
  linarith only [hh,lt_of_not_ge hv]

lemma upper_normal {assembly : Machine} {x y : Point G} {d : Guide G} {p : Grid} {H : Edges G}
    (hd : G.admissible d) (hp : G.grid d p) (hk : 1 < G.k)
    (hRun : assembly.runs (graphWord G ++ guideWord (G.upper d p)) (setWord H))
    (hv : ¬ G.priceRow qGrid largeL (G.upper d p) H x) (hy : G.diamond assembly y) :
    G.dot (fun e => -G.upper d p e) y < G.dot (fun e => -G.upper d p e) x := by
  have hh := (hy.2.2 d hd p hp).2 hk H hRun
  let a : ℝ := 10^7*(largeL : ℝ)/((qGrid : ℝ)-1)
  have ha : 0 ≤ a := by
    have hq : (0 : ℝ) < (qGrid : ℝ)-1 := sub_pos.mpr (by exact_mod_cast qGrid_gt_one)
    exact div_nonneg (by positivity) hq.le
  rw [dot_neg,dot_neg,neg_lt_neg_iff]
  apply lt_of_not_ge
  intro h
  have h' := mul_le_mul_of_nonneg_left (sub_le_sub_right h (G.mst (G.upper d p))) (show 0 ≤ 2*a by positivity)
  apply hv
  unfold priceRow at ⊢ hh
  change _ ≤ G.dot (G.upper d p) x + _ + 2*a*(G.dot (G.upper d p) x - G.mst (G.upper d p))
  change _ ≤ G.dot (G.upper d p) y + _ + 2*a*(G.dot (G.upper d p) y - G.mst (G.upper d p)) at hh
  linarith only [hh,h,h']

lemma unit_single_eq (e : E G) (x : Point G) : G.dot (G.unitMask {e}) x = x e := by
  rw [G.dot_unitMask,mass,sum_singleton]

lemma normal_nonzero {d : Fin (Dimension G) → ℚ} {u v : Fin (Dimension G) → ℝ}
    (h : dotAt G d u < dotAt G d v) : d ≠ 0 := by
  rintro rfl
  simp [dotAt,dotProduct] at h

end WeightedECSS.Rounding
