module

public import Solution.Exchanges.MoveSliceRows
public import Solution.Packing.InputEncoding
public import Solution.Flow.RootedFaceLP
import Solution.Packing.HeadCounts
import Solution.Packing.Hull
import Solution.Graph.BidirectedIndex
import Mathlib.Tactic

/-! Express the packing slice as rooted cut capacities with head and slice equalities. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

open Flow
variable (G : Graph)

@[expose] def moveCapPoint (p : Fin (G.m+G.m) → ℚ) (a : Arc G) : ℝ := p (G.bidirectedArc.symm a)

@[expose] def moveHeadSum (p : Fin (G.m+G.m) → ℚ) (v : V G) : ℚ :=
  ∑ e, if (G.arcEnds (G.bidirectedArc e)).2 = v then p e else 0

@[expose] def moveOutsideSum (D : Arcs G) (p : Fin (G.m+G.m) → ℚ) : ℚ :=
  ∑ e, if G.bidirectedArc e ∉ D then p e else 0

@[expose] def moveEqualities (r : V G) (D : Arcs G) (w : ℚ) (p : Fin (G.m+G.m) → ℚ) : Prop :=
  (∀ v, G.moveHeadSum p v = (if v = r then 0 else 2)*w) ∧ G.moveOutsideSum D p = w/2

@[reducible, expose] def moveCuts (r : V G) : RootedCuts (V G) (Fin (G.m+G.m)) :=
  ⟨fun a => (G.arcEnds (G.bidirectedArc a)).1,fun a => (G.arcEnds (G.bidirectedArc a)).2,r,2⟩

@[expose] def moveScaled (r : V G) (D : Arcs G) (w : ℚ) (p : Fin (G.m+G.m) → ℚ) : Prop :=
  (G.moveCuts r).scaledFeasible w p ∧ G.moveEqualities r D w p

theorem moveHeadSum_cast (p : Fin (G.m+G.m) → ℚ) (v : V G) :
    (G.moveHeadSum p v : ℝ) = ∑ a ∈ G.heads v, G.moveCapPoint p a := by
  rw [moveHeadSum,Rat.cast_sum,heads,sum_filter]
  apply Fintype.sum_equiv G.bidirectedArc
  intro e
  simp only [moveCapPoint,Equiv.symm_apply_apply]
  split <;> simp

theorem moveOutsideSum_cast (D : Arcs G) (p : Fin (G.m+G.m) → ℚ) :
    (G.moveOutsideSum D p : ℝ) = ∑ a ∈ (univ : Arcs G) \ D, (G.moveCapPoint p - G.arcIndicator D) a := by
  have hZero : (∑ a ∈ (univ : Arcs G) \ D, G.arcIndicator D a) = 0 :=
    sum_eq_zero fun a ha => ite_eq_right (mem_sdiff.mp ha).2
  simp only [Pi.sub_apply,sum_sub_distrib,hZero,sub_zero]
  rw [moveOutsideSum,Rat.cast_sum,sdiff_eq_filter,sum_filter]
  apply Fintype.sum_equiv G.bidirectedArc
  intro e
  simp only [moveCapPoint,Equiv.symm_apply_apply]
  split <;> simp_all

private theorem moveCut_cast (r : V G) (p : Fin (G.m+G.m) → ℚ) (S : Shore G) :
    ((directedCutValue (G.moveCuts r).tail (G.moveCuts r).head p S : ℚ) : ℝ) =
      directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) (G.moveCapPoint p) S := by
  unfold directedCutValue
  rw [Rat.cast_sum]
  apply Fintype.sum_equiv G.bidirectedArc
  intro e
  simp only [moveCapPoint,Equiv.symm_apply_apply]
  by_cases h : (G.arcEnds (G.bidirectedArc e)).1 ∉ S ∧ (G.arcEnds (G.bidirectedArc e)).2 ∈ S
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h,Rat.cast_zero]

private theorem packingRows_of_cutHeads {r : V G} {y : Arc G → ℝ}
    (hBox : ∀ a, y a ∈ Set.Icc (0:ℝ) 1) (hHead : ∀ v, ∑ a ∈ G.heads v, y a = if v = r then 0 else 2)
    (hCut : ∀ S : Shore G, S.Nonempty → r ∉ S → 2 ≤ directedCutValue
      (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) y S) : G.packingRows r y := by
  refine ⟨hBox,hHead,?_⟩
  intro S hs
  have he := G.sum_heads y S
  rw [G.headIn_sum_partition] at he
  simp only [hHead] at he
  rw [G.sum_except_root S r (2 : ℝ),nsmul_eq_mul] at he
  have h0 : 0 ≤ directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) y S := by
    unfold directedCutValue
    exact sum_nonneg fun a _ => by split <;> first | exact (hBox a).1 | exact le_rfl
  by_cases hr : r ∈ S
  · rw [card_erase_of_mem hr,Nat.cast_sub (card_pos.mpr hs),Nat.cast_one] at he
    linarith only [he,h0]
  · have hh := hCut S hs hr
    rw [erase_eq_of_notMem hr] at he
    linarith only [he,hh]

theorem moveScaled_one_iff {r : V G} {D : Arcs G} (hD : G.packing r D) (p : Fin (G.m+G.m) → ℚ) :
    G.moveScaled r D 1 p ↔ G.moveCapPoint p - G.arcIndicator D ∈ G.moveSlice r D := by
  rw [G.moveSlice_iff_rows hD]
  let N := G.moveCuts r
  let y := G.moveCapPoint p
  have he : G.arcIndicator D + (y-G.arcIndicator D) = y := by abel
  change (N.scaledFeasible 1 p ∧ G.moveEqualities r D 1 p) ↔
    G.packingRows r (G.arcIndicator D+(y-G.arcIndicator D)) ∧ (∑ a ∈ univ \ D, (y-G.arcIndicator D) a) = 1/2
  rw [he,N.scaledFeasible_iff]
  constructor
  · rintro ⟨⟨_,hBox,hCut⟩,hE,hS⟩
    refine ⟨G.packingRows_of_cutHeads (fun a => ?_) (fun v => ?_) (fun S hs hr => ?_),?_⟩
    · change 0 ≤ (p (G.bidirectedArc.symm a) : ℝ) ∧ (p (G.bidirectedArc.symm a) : ℝ) ≤ 1
      exact_mod_cast hBox (G.bidirectedArc.symm a)
    · rw [← G.moveHeadSum_cast,hE]
      split <;> norm_num
    · rw [← G.moveCut_cast r p]
      have h := hCut S hs hr
      change (2 : ℚ)*1 ≤ directedCutValue N.tail N.head p S at h
      rw [mul_one] at h
      exact_mod_cast h
    · rw [← G.moveOutsideSum_cast,hS]
      norm_num
  · rintro ⟨hR,hW⟩
    refine ⟨⟨zero_le_one,(fun e => ?_),fun S hs hr => ?_⟩, (fun v => ?_),?_⟩
    · have hbox := hR.1 (G.bidirectedArc e)
      simp only [Set.mem_Icc,moveCapPoint,Equiv.symm_apply_apply,y] at hbox
      exact_mod_cast hbox
    · have h := G.packing_rows_cut hR S hs hr
      rw [← G.moveCut_cast r p] at h
      change (2 : ℚ)*1 ≤ directedCutValue N.tail N.head p S
      rw [mul_one]
      exact_mod_cast h
    · have h := hR.2.1 v
      rw [← G.moveHeadSum_cast] at h
      rw [mul_one]
      by_cases hv : v = r <;> simp only [hv,ite_true,ite_false] at h ⊢ <;> exact_mod_cast h
    · rw [← G.moveOutsideSum_cast] at hW
      have hh := (Rat.cast_inj (α := ℝ)).mp (by push_cast; exact hW : (G.moveOutsideSum D p : ℝ) = ((1/2 : ℚ) : ℝ))
      exact hh

theorem moveEqualities_sub {r : V G} {D : Arcs G} {p q : Fin (G.m+G.m) → ℚ} {w t : ℚ}
    (hp : G.moveEqualities r D w p) (hq : G.moveEqualities r D 1 q) :
    G.moveEqualities r D (w-t) (fun i => p i-t*q i) := by
  constructor
  · intro v
    have h := hp.1 v
    have h' := hq.1 v
    unfold moveHeadSum at h h' ⊢
    rw [show (∑ e, if (G.arcEnds (G.bidirectedArc e)).2 = v then p e-t*q e else 0) =
      (∑ e, if (G.arcEnds (G.bidirectedArc e)).2 = v then p e else 0) -
        t*(∑ e, if (G.arcEnds (G.bidirectedArc e)).2 = v then q e else 0) by
      rw [mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by split <;> simp_all]
    rw [h,h',mul_one]
    ring
  · have h := hp.2
    have h' := hq.2
    unfold moveOutsideSum at h h' ⊢
    rw [show (∑ e, if G.bidirectedArc e ∉ D then p e-t*q e else 0) =
      (∑ e, if G.bidirectedArc e ∉ D then p e else 0) - t*(∑ e, if G.bidirectedArc e ∉ D then q e else 0) by
      rw [mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by split <;> simp_all]
    rw [h,h']
    ring

theorem moveEqualities_normalize {r : V G} {D : Arcs G} {w : ℚ} {p : Fin (G.m+G.m) → ℚ}
    (hw : 0 < w) (hp : G.moveEqualities r D w p) :
    G.moveEqualities r D 1 (fun e => p e/w) := by
  have hsum (C : Fin (G.m+G.m) → Prop) [DecidablePred C] :
      (∑ e, if C e then p e/w else 0) = (∑ e, if C e then p e else 0)/w := by
    calc
      _ = ∑ e, (if C e then p e else 0)/w := sum_congr rfl fun e _ => by split <;> simp_all
      _ = _ := (sum_div _ _ _).symm
  constructor
  · intro v
    have h := hp.1 v
    unfold moveHeadSum at h ⊢
    rw [hsum,h,mul_div_cancel_right₀ _ hw.ne',mul_one]
  · have h := hp.2
    unfold moveOutsideSum at h ⊢
    rw [hsum,h]
    field_simp [hw.ne']

end WeightedECSS.Graph
