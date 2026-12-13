module

public import Solution.Relaxation.Diamond
import Mathlib.Tactic

/-! Linear parts of the rows used to separate a query, and closure of
the strengthened relaxation under convex combinations. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def mix (a : ℝ) (x y : Point G) : Point G := fun e => (1-a)*x e + a*y e

lemma mass_mix (A : Edges G) (a : ℝ) (x y : Point G) :
    G.mass (G.mix a x y) A = (1-a)*G.mass x A + a*G.mass y A := by
  simp only [mass,mix,sum_add_distrib,Finset.mul_sum]

lemma dot_mix (d : Guide G) (a : ℝ) (x y : Point G) :
    G.dot d (G.mix a x y) = (1-a)*G.dot d x + a*G.dot d y := by
  simp only [dot,mix,mul_add,sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

lemma z_eq_dot (x : Point G) : G.z x = G.dot G.c x := by
  unfold z spend dot
  apply sum_congr rfl
  intro e _
  ring

lemma z_mix (a : ℝ) (x y : Point G) :
    G.z (G.mix a x y) = (1-a)*G.z x + a*G.z y := by
  simp only [z_eq_dot,dot_mix]

lemma price_nonneg (H : Edges G) : 0 ≤ G.price H := sum_nonneg fun e _ => G.nonneg e

lemma z_nonneg_of_boxed {x : Point G} (h : G.boxed x) : 0 ≤ G.z x := by
  rw [z_eq_dot]
  exact sum_nonneg fun e _ => mul_nonneg (Rat.cast_nonneg.mpr (G.nonneg e)) (h.1 e).1

lemma z_le_full_of_boxed {x : Point G} (h : G.boxed x) : G.z x ≤ (G.price univ : ℝ) := by
  rw [z_eq_dot,price,Rat.cast_sum]
  exact sum_le_sum fun e _ => mul_le_of_le_one_right (Rat.cast_nonneg.mpr (G.nonneg e)) (h.1 e).2

@[expose] def unitMask (A : Edges G) : Guide G := fun e => if e ∈ A then 1 else 0

def penaltyNormal (P : Penalty G) : Guide G := fun e =>
  (P.coords.count e : ℚ) + (P.cuts.map fun S => G.unitMask (G.cut univ S) e).sum

@[expose] def terminalNormal (T : Terminal G) (U : Finset (Shore G)) (J : Edges G) : Guide G := fun e =>
  G.unitMask (G.internal T.labels (U.biUnion id)) e +
    G.unitMask (G.cut T.labels (U.biUnion id) \ J) e +
    ∑ v ∈ U,G.penaltyNormal (T.penalty v) e

lemma dot_unitMask (A : Edges G) (x : Point G) : G.dot (G.unitMask A) x = G.mass x A := by
  unfold dot mass
  have he : (univ : Edges G).filter (· ∈ A) = A := by ext; simp
  conv_rhs => rw [← he,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : e ∈ A <;> simp [h,unitMask]

lemma dot_add (d f : Guide G) (x : Point G) :
    G.dot (fun e => d e + f e) x = G.dot d x + G.dot f x := by
  simp only [dot,Rat.cast_add,add_mul,sum_add_distrib]

lemma dot_sum {ι : Type*} (s : Finset ι) (d : ι → Guide G) (x : Point G) :
    G.dot (fun e => ∑ i ∈ s, d i e) x = ∑ i ∈ s, G.dot (d i) x := by
  simp only [dot,Rat.cast_sum,sum_mul]
  rw [sum_comm]

private lemma dot_penalty (P : Penalty G) (x : Point G) :
    G.dot (G.penaltyNormal P) x = G.evalPenalty P x + 2*P.cuts.length := by
  unfold penaltyNormal
  rw [dot_add]
  have hCoord : ∀ l : List (E G), G.dot (fun e => (l.count e : ℚ)) x = (l.map x).sum := by
    intro l
    induction l with
    | nil => simp [dot]
    | cons e l ih =>
      have he : (fun i => ((e :: l).count i : ℚ)) =
          fun i => G.unitMask {e} i + (l.count i : ℚ) := by
        funext i
        by_cases h : i = e
        · subst i; simp [unitMask,add_comm]
        · simp [unitMask,List.count_cons,h,Ne.symm h]
      rw [he,dot_add,ih,dot_unitMask]
      simp only [mass,sum_singleton,List.map_cons,List.sum_cons]
  have hCuts : ∀ l : List (Shore G),
      G.dot (fun e => (l.map fun S => G.unitMask (G.cut univ S) e).sum) x =
        (l.map fun S => G.mass x (G.cut univ S) - 2).sum + 2*l.length := by
    intro l
    induction l with
    | nil => simp [dot]
    | cons S l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      rw [dot_add,dot_unitMask,ih]
      ring
  rw [hCoord,hCuts]
  unfold evalPenalty
  ring

lemma penaltyNormal_eval (P : Penalty G) (e : E G) :
    G.evalPenalty P (realPoint (G.unitMask {e})) - G.evalPenalty P 0 =
      (G.penaltyNormal P e : ℝ) := by
  have h1 := G.dot_penalty P (realPoint (G.unitMask {e}))
  have h0 := G.dot_penalty P 0
  have hPoint : realPoint (G.unitMask {e}) = fun i => if i = e then 1 else 0 := by
    funext i
    by_cases h : i = e <;> simp [realPoint,unitMask,h]
  rw [hPoint] at h1 ⊢
  have hBasis : G.dot (G.penaltyNormal P) (fun i => if i = e then 1 else 0) = (G.penaltyNormal P e : ℝ) := by
    unfold dot
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [hBasis] at h1
  have hZero : G.dot (G.penaltyNormal P) 0 = 0 := by simp [dot]
  rw [hZero] at h0
  linarith only [h1,h0]

lemma dot_terminal (T : Terminal G) (U : Finset (Shore G)) (J : Edges G) (x : Point G) :
    G.dot (G.terminalNormal T U J) x =
      G.terminalLhs T U J x + ∑ v ∈ U, (2 : ℝ)*(T.penalty v).cuts.length := by
  unfold terminalNormal terminalLhs
  rw [dot_add,dot_add,dot_unitMask,dot_unitMask,dot_sum]
  simp only [dot_penalty,sum_add_distrib,add_assoc]

lemma terminalLhs_mix (T : Terminal G) (U : Finset (Shore G)) (J : Edges G)
    (a : ℝ) (x y : Point G) :
    G.terminalLhs T U J (G.mix a x y) =
      (1-a)*G.terminalLhs T U J x + a*G.terminalLhs T U J y := by
  have he := G.dot_mix (G.terminalNormal T U J) a x y
  simp only [dot_terminal] at he
  linear_combination he

theorem diamond_mix (M : Machine) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) {x y : Point G}
    (hx : G.diamond M x) (hy : G.diamond M y) : G.diamond M (G.mix a x y) := by
  have h1 := sub_nonneg.mpr ha'
  have mix_lower {b u v : ℝ} (hu : b ≤ u) (hv : b ≤ v) : b ≤ (1-a)*u+a*v := by
    nlinarith only [mul_le_mul_of_nonneg_left hu h1,mul_le_mul_of_nonneg_left hv ha]
  have mix_upper {b u v : ℝ} (hu : u ≤ b) (hv : v ≤ b) : (1-a)*u+a*v ≤ b := by
    nlinarith only [mul_le_mul_of_nonneg_left hu h1,mul_le_mul_of_nonneg_left hv ha]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_,?_⟩
  · intro e
    exact ⟨mix_lower (hx.1.1.1 e).1 (hy.1.1.1 e).1,mix_upper (hx.1.1.1 e).2 (hy.1.1.1 e).2⟩
  · intro S hS
    rw [mass_mix]
    exact mix_lower (hx.1.1.2 S hS) (hy.1.1.2 S hS)
  · intro e he
    simp only [mix,hx.1.2 e he,hy.1.2 e he,mul_one,sub_add_cancel]
  · intro T hT r U hU
    unfold thinRow
    rw [z_mix]
    exact mix_lower (hx.2.1 T hT r U hU) (hy.2.1 T hT r U hU)
  · intro d hd p hp
    obtain ⟨hxT,hxH⟩ := hx.2.2 d hd p hp
    obtain ⟨hyT,hyH⟩ := hy.2.2 d hd p hp
    constructor
    · intro T hT U J hJ
      unfold terminalRow
      rw [terminalLhs_mix]
      exact mix_lower (hxT T hT U J hJ) (hyT T hT U J hJ)
    · intro hk H hRun
      unfold priceRow
      rw [dot_mix]
      unfold priceRow at hxH hyH
      have hxH' := hxH hk H hRun
      have hyH' := hyH hk H hRun
      have hA := mul_le_mul_of_nonneg_left hxH' h1
      have hB := mul_le_mul_of_nonneg_left hyH' ha
      linear_combination hA + hB

end WeightedECSS.Graph
