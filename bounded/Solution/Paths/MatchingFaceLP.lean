module

public import Solution.Paths.MatchingFaces
public import Solution.Optimization.LinearProgram
import Mathlib.Tactic.Linarith

/-! The matching face has one normal inequality and one optional reverse inequality per slack. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.MatchingSystem

variable {m : ℕ} {L R : Type} [Fintype L] [Fintype R]

@[expose] def rowConstant (i : Row (A := Fin m) (L := L) (R := R)) : ℚ :=
  match i with
  | .inr (.inl _) => 0
  | _ => 1

@[expose] def rowCoefficient (B : MatchingSystem (Fin m) L R) (i : Row (A := Fin m) (L := L) (R := R)) (a : Fin m) : ℚ :=
  match i with
  | .inl _ => 0
  | .inr (.inl b) => if a = b then 1 else 0
  | .inr (.inr (.inl u)) => if B.left a = u then -1 else 0
  | .inr (.inr (.inr v)) => if B.right a = v then -1 else 0

omit [Fintype L] [Fintype R] in
lemma slack_eq_dot (B : MatchingSystem (Fin m) L R) (w : ℚ) (p : Fin m → ℚ) (i : Row (A := Fin m) (L := L) (R := R)) :
    B.slack w p i = rowConstant i * w + lpDot (List.ofFn (B.rowCoefficient i)) (List.ofFn p) := by
  rw [lpDot_ofFn]
  rcases i with _ | b | u | v
  · simp [slack,rowConstant,rowCoefficient]
  · simp [slack,rowConstant,rowCoefficient,ite_mul]
  · simp only [slack,rowConstant,rowCoefficient,one_mul,ite_mul,neg_one_mul,zero_mul,← sum_filter,sum_neg_distrib,matchingLoad,sub_eq_add_neg]
  · simp only [slack,rowConstant,rowCoefficient,one_mul,ite_mul,neg_one_mul,zero_mul,← sum_filter,sum_neg_distrib,matchingLoad,sub_eq_add_neg]

@[expose] def faceRows (B : MatchingSystem (Fin m) L R) (w : ℚ) (p : Fin m → ℚ)
    (i : Row (A := Fin m) (L := L) (R := R)) : List (ℚ × List ℚ) :=
  [(-rowConstant i, List.ofFn (B.rowCoefficient i)),
   (if B.slack w p i = 0 then (rowConstant i, List.ofFn (fun a => -B.rowCoefficient i a)) else (0,List.replicate m 0))]

@[expose] def faceLP (B : MatchingSystem (Fin m) L R) {n : ℕ} (order : Fin n ≃ Row (A := Fin m) (L := L) (R := R))
    (w : ℚ) (p : Fin m → ℚ) : RationalLP :=
  (List.replicate m 0,(List.ofFn order).flatMap (B.faceRows w p))

omit [Fintype L] [Fintype R] in
set_option maxHeartbeats 600000 in
lemma faceLP_feasible (B : MatchingSystem (Fin m) L R) {n : ℕ} (order : Fin n ≃ Row (A := Fin m) (L := L) (R := R))
    (w : ℚ) (p y : Fin m → ℚ) : (B.faceLP order w p).feasible (List.ofFn y) ↔ B.inFace w p y := by
  classical
  have hNeg (i : Row (A := Fin m) (L := L) (R := R)) :
      lpDot (List.ofFn fun a => -B.rowCoefficient i a) (List.ofFn y) =
      -lpDot (List.ofFn (B.rowCoefficient i)) (List.ofFn y) := by
    rw [lpDot_ofFn,lpDot_ofFn]
    simp only [neg_mul,sum_neg_distrib]
  have hNorm (i : Row (A := Fin m) (L := L) (R := R)) :
      -rowConstant i ≤ lpDot (List.ofFn (B.rowCoefficient i)) (List.ofFn y) ↔ 0 ≤ B.slack 1 y i := by
    rw [B.slack_eq_dot, mul_one]
    constructor <;> intro h <;> linarith only [h]
  have hZero (i : Row (A := Fin m) (L := L) (R := R)) :
      rowConstant i ≤ lpDot (List.ofFn fun a => -B.rowCoefficient i a) (List.ofFn y) ↔ B.slack 1 y i ≤ 0 := by
    rw [B.slack_eq_dot, mul_one,hNeg]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro h
    have hm (i : Row (A := Fin m) (L := L) (R := R)) {row : ℚ × List ℚ} (hr : row ∈ B.faceRows w p i) :
        row.1 ≤ lpDot row.2 (List.ofFn y) := h.2 row (List.mem_flatMap.mpr ⟨i,List.mem_ofFn.mpr
          (order.surjective i),hr⟩)
    have h₁ (i : Row (A := Fin m) (L := L) (R := R)) : 0 ≤ B.slack 1 y i :=
      (hNorm i).mp (hm i (row := (-rowConstant i,List.ofFn (B.rowCoefficient i))) (by simp [faceRows]))
    refine ⟨h₁,fun i hi => le_antisymm ?_ (h₁ i)⟩
    apply (hZero i).mp
    exact hm i (row := (rowConstant i,List.ofFn (fun a => -B.rowCoefficient i a))) (by simp [faceRows,hi])
  · intro h
    refine ⟨by simp [faceLP],?_⟩
    intro row hr
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hr
    simp only [faceRows,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl
    · exact (hNorm i).mpr (h.1 i)
    · by_cases hs : B.slack w p i = 0
      · exact (ite_eq_left hs).symm ▸ (hZero i).mpr ((h.2 i hs).le)
      · simp only [ite_eq_right hs,lpDot]
        have hEq : List.replicate m (0:ℚ) = List.ofFn (fun _ : Fin m => 0) := by simp
        rw [hEq]
        change 0 ≤ lpDot (List.ofFn (fun _ : Fin m => 0)) (List.ofFn y)
        simp only [lpDot_ofFn,zero_mul,sum_const_zero,le_rfl]

theorem optimize_face (B : MatchingSystem (Fin m) L R) {n : ℕ} (order : Fin n ≃ Row (A := Fin m) (L := L) (R := R))
    (w : ℚ) (p : Fin m → ℚ) (hw : 0 < w) (hp : B.scaledFeasible w p) :
    ∃ y : Fin m → ℚ, B.inFace w p y ∧ (∀ e, y e = 0 ∨ y e = 1) ∧
      Machine.optimizeLinearProgram.runs (B.faceLP order w p).word ((List.ofFn y).flatMap ratWord) := by
  let lp := B.faceLP order w p
  have hRect : ∀ row ∈ lp.2, row.2.length = lp.1.length := by
    intro row hr
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hr
    simp only [faceRows,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl
    · simp [lp,faceLP]
    · by_cases h : B.slack w p i = 0 <;> simp [h,lp,faceLP]
  have hBounds : lp.bounded := by
    refine ⟨1,?_⟩
    intro b hb t ht
    let z := fun a : Fin m => b[a.val]?.getD 0
    have hLen : b.length = m := hb.1.trans (List.length_replicate ..)
    have hz : List.ofFn z = b := point_ofFn b hLen
    obtain ⟨a,ha⟩ := List.mem_ofFn.mp (show t ∈ List.ofFn z from hz ▸ ht)
    rw [← ha]
    have hf := (B.faceLP_feasible order w p z).mp (hz ▸ hb)
    have hbox := B.scaledFeasible_box hf.1 a
    exact (abs_of_nonneg hbox.1).trans_le hbox.2
  have hFeas : ∃ b, lp.feasible b :=
    ⟨_,(B.faceLP_feasible order w p _).mpr (B.normalize_inFace hw hp)⟩
  obtain ⟨b,hb,hLex,hRun⟩ := Machine.runs_optimizeLinearProgram lp hRect hBounds hFeas
  let y := fun a : Fin m => b[a.val]?.getD 0
  have hLen : b.length = m := hb.1.1.trans (List.length_replicate ..)
  have hy : List.ofFn y = b := point_ofFn b hLen
  have hFace := (B.faceLP_feasible order w p y).mp (hy ▸ hb.1)
  refine ⟨y,hFace,B.lexFace_integral hFace Fin.val ?_,hy ▸ hRun⟩
  intro z hz e he
  have hCost (qs : List ℚ) (hqs : qs.length = m) : lpDot lp.1 qs = 0 := by
    rw [← point_ofFn qs hqs]
    change lpDot (List.replicate m 0) _ = _
    rw [show List.replicate m (0:ℚ) = List.ofFn (fun _ : Fin m => 0) by simp,lpDot_ofFn]
    simp only [zero_mul,sum_const_zero]
  have hOpt : lp.optimal (List.ofFn z) := by
    refine ⟨(B.faceLP_feasible order w p z).mpr hz,?_⟩
    intro other ho
    rw [hCost other (ho.1.trans (List.length_replicate ..)),hCost _ List.length_ofFn]
  have hLe := hLex (List.ofFn z) hOpt ⟨e.val, by simpa only [lp,faceLP,List.length_replicate] using e.isLt⟩
    (fun i hi => by
      have ih : i < m := hi.trans e.isLt
      rw [List.getElem?_ofFn,dite_eq_left ih,Option.getD_some]
      exact he ⟨i,ih⟩ hi)
  simpa only [List.getElem?_ofFn,dite_eq_left e.isLt,Option.getD_some,Fin.eta] using hLe

end BoundedWeights.MatchingSystem
