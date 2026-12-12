module

public import Solution.Rounding.RelaxedOracleRegion
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Mathlib.Tactic.Linarith

/-! Turn each violated budget or clamped row into a bounded inward normal. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

structure Correction (G : Graph) where
  unitEdges : Edges G
  pricedEdges : Edges G
  negativeEdges : Edges G

namespace Correction

@[expose] def normal {G : Graph} (d : Correction G) (i : E G) : ℝ :=
  (if i ∈ d.unitEdges then 1 else 0) +
    (G.c i : ℝ) * ((if i ∈ d.pricedEdges then 1 else 0) - (if i ∈ d.negativeEdges then 1 else 0))

def separates {G : Graph} (d : Correction G) (K : ℚ) (B : ℝ) (x : Point G) : Prop :=
  ∀ y : Point G, G.relaxedRegion K B y → (∑ i, d.normal i * x i) < ∑ i, d.normal i * y i

@[expose] def bounded {G : Graph} (d : Correction G) (K : ℚ) : Prop :=
  ∀ i, |d.normal i| ≤ (K : ℝ) ∧ (d.normal i = 0 ∨ 1 ≤ |d.normal i|)

@[expose] def word {G : Graph} (d : Correction G) : Word :=
  setWord d.unitEdges ++ setWord d.pricedEdges ++ setWord d.negativeEdges

@[expose] def units {G : Graph} (A : Edges G) : Correction G := ⟨A,∅,∅⟩
@[expose] def prices {G : Graph} (A : Edges G) : Correction G := ⟨∅,A,∅⟩
@[expose] def negative {G : Graph} (A : Edges G) : Correction G := ⟨∅,∅,A⟩

lemma normal_units {G : Graph} (A : Edges G) (i : E G) :
    (units A).normal i = if i ∈ A then 1 else 0 := by
  simp only [units,normal,notMem_empty,ite_false,sub_self,mul_zero,add_zero]
  split
  · exact ite_eq_left ‹i ∈ A›
  · exact ite_eq_right ‹i ∉ A›

lemma normal_prices {G : Graph} (A : Edges G) (i : E G) :
    (prices A).normal i = if i ∈ A then (G.c i : ℝ) else 0 := by
  by_cases h : i ∈ A <;> simp [prices,normal,h]

lemma normal_negative {G : Graph} (A : Edges G) (i : E G) :
    (negative A).normal i = -(if i ∈ A then (G.c i : ℝ) else 0) := by
  by_cases h : i ∈ A <;> simp [negative,normal,h]

lemma units_bounded {G : Graph} (A : Edges G) (K : ℚ) (hK : 1 ≤ K) : (units A).bounded K := by
  intro i
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rw [normal_units]
  split <;> simp_all [zero_le_one.trans hk]

lemma prices_bounded {G : Graph} (A : Edges G) (K : ℚ) (hK : 1 ≤ K) (hn : G.normal K) (hA : A ⊆ G.links) :
    (prices A).bounded K := by
  intro i
  rw [normal_prices]
  by_cases hi : i ∈ A
  · have h := hn.2.2.2 i (hA hi)
    rw [ite_eq_left hi,abs_of_nonneg (by exact_mod_cast G.nonneg i)]
    exact ⟨by exact_mod_cast h.2,Or.inr (by exact_mod_cast h.1)⟩
  · simp only [hi,ite_false,abs_zero,true_or,and_true]
    exact_mod_cast zero_le_one.trans hK

lemma negative_bounded {G : Graph} (A : Edges G) (K : ℚ) (hK : 1 ≤ K) (hn : G.normal K) (hA : A ⊆ G.links) :
    (negative A).bounded K := by
  intro i
  have h := prices_bounded A K hK hn hA i
  rw [normal_prices] at h
  rw [normal_negative,abs_neg]
  simpa only [neg_eq_zero] using h

lemma lower_separates {G : Graph} (K : ℚ) (B : ℝ) (x : Point G) (e : E G) (he : x e < 0) :
    (units ({e} : Edges G)).separates K B x := by
  intro y hy
  simp only [normal_units,mem_singleton,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  exact he.trans_le (hy.1 e)

lemma lower_mask_separates {G : Graph} (K : ℚ) (B : ℝ) (x : Point G) (A : Edges G)
    (hA : A.Nonempty) (hNeg : ∀ e ∈ A, x e < 0) :
    (units A).separates K B x := by
  intro y hy
  have hSum (a : Point G) : (∑ i, (units A).normal i * a i) = ∑ i ∈ A, a i := by
    simp only [normal_units,ite_mul,one_mul,zero_mul,← sum_filter]
    rw [show (univ : Edges G).filter (· ∈ A) = A by simp]
  rw [hSum x,hSum y]
  exact (sum_neg hNeg hA).trans_le (sum_nonneg fun e _ => hy.1 e)

lemma budget_separates {G : Graph} (K : ℚ) (B : ℝ) (x : Point G) (h : B < G.z x) :
    (negative G.links).separates K B x := by
  intro y hy
  have hSum (a : Point G) : (∑ i, (negative G.links).normal i * a i) = -G.z a := by
    simp only [normal_negative,neg_mul,sum_neg_distrib,ite_mul,zero_mul,← sum_filter]
    rw [show (univ : Edges G).filter (· ∈ G.links) = G.links by simp]
    rfl
  rw [hSum x,hSum y,neg_lt_neg_iff]
  exact hy.2.2.2.trans_lt h

@[expose] def unsaturated {G : Graph} (x : Point G) (A : Edges G) : Edges G := A.filter fun e => x e ≤ 1

lemma clampSpend_le {G : Graph} (x : Point G) : G.z (G.upperClamp x) ≤ G.z x := by
  unfold Graph.z Graph.spend Graph.upperClamp
  apply sum_le_sum
  intro e _
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by exact_mod_cast G.nonneg e)

lemma cut_separates {G : Graph} (K : ℚ) (B : ℝ) (x : Point G) (S : Shore G)
    (hS : G.proper S) (h : ¬ G.rowHolds (G.upperClamp x) (.cut S)) :
    (units (unsaturated x (G.cut G.links S))).separates K B x := by
  intro y hy
  let A := G.cut G.links S
  let c (e : E G) : ℝ := if e ∈ A then 1 else 0
  have hCoeff (e : E G) : (clampNormal x c e) = (units (unsaturated x A)).normal e := by
    rw [normal_units]
    simp only [clampNormal,unsaturated,mem_filter,c]
    by_cases hu : x e ≤ 1 <;> simp [hu]
  have hC (e : E G) : 0 ≤ c e := by dsimp only [c]; split <;> norm_num
  have hValue (w : Point G) : (∑ e, c e * min 1 (w e)) = ∑ e ∈ G.links, (G.coeff (.cut S) e : ℝ) * G.upperClamp w e := by
    simp only [c,Graph.coeff,Graph.upperClamp,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul,← sum_filter]
    congr 1
    ext e
    simp only [A,mem_filter,mem_univ,true_and]
    exact ⟨fun he => ⟨((mem_cut_iff G _ _ _).mp he).1,he⟩,And.right⟩
  have hh : (∑ e, c e * min 1 (x e)) < (G.rhs (.cut S) : ℝ) := by rw [hValue]; exact lt_of_not_ge h
  have hy' : (G.rhs (.cut S) : ℝ) ≤ ∑ e, c e * min 1 (y e) := by rw [hValue]; exact hy.2.1 _ hS
  simpa only [hCoeff] using clamp_row_separates hC hh hy'

lemma thin_separates {G : Graph} (K : ℚ) (B : ℝ) (x : Point G) (T : Edges G) (r : V G) (U : Finset (Edges G))
    (hT : G.treeFor T) (hU : G.reference T r U) (h : ¬ G.thinRow K (G.upperClamp x) T U) :
    (prices (unsaturated x (G.links \ T))).separates K B x := by
  intro y hy
  let A := G.links \ T
  let c (e : E G) : ℝ := if e ∈ A then G.c e else 0
  have hCoeff (e : E G) : (clampNormal x c e) = (prices (unsaturated x A)).normal e := by
    rw [normal_prices]
    simp only [clampNormal,unsaturated,mem_filter,c]
    by_cases hu : x e ≤ 1 <;> simp [hu]
  have hC (e : E G) : 0 ≤ c e := by dsimp only [c]; split <;> first | exact_mod_cast G.nonneg e | rfl
  have hValue (w : Point G) : (∑ e, c e * min 1 (w e)) = G.spend (G.upperClamp w) A := by
    simp only [c,Graph.spend,Graph.upperClamp,ite_mul,zero_mul,← sum_filter]
    rw [show (univ : Edges G).filter (· ∈ A) = A by simp]
  let rhs : ℝ := ((1-eta K)*G.familyPrice T U*G.h T (thinness K) U : ℚ)
  have hh : (∑ e, c e * min 1 (x e)) < rhs := by rw [hValue]; exact lt_of_not_ge h
  have hy' : rhs ≤ ∑ e, c e * min 1 (y e) := by rw [hValue]; exact hy.2.2.1 T hT r U hU
  simpa only [hCoeff] using clamp_row_separates hC hh hy'

lemma update_decreases {G : Graph} {K : ℚ} {B δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ)
    {x w : Point G} {d : Correction G} (hd : d.bounded K) (hSep : d.separates K B x)
    (hBox : ∀ y : Point G, (∀ i, |y i-w i| ≤ δ) → G.relaxedRegion K B y) :
    squaredDistance (fun i => x i + (δ/(K : ℝ))*d.normal i) w + δ^2/(K : ℝ) ≤ squaredDistance x w := by
  have hk : (0 : ℝ) < K := by exact_mod_cast zero_lt_one.trans_le hK
  have hSome : ∃ i, 1 ≤ |d.normal i| := by
    by_contra! h
    have hz (i : E G) : d.normal i = 0 := ((hd i).2).resolve_right (not_le_of_gt (h i))
    have hh := hSep w (hBox w (fun i => by simp [hδ.le]))
    simp only [hz,zero_mul,sum_const_zero,lt_irrefl] at hh
  exact squaredDistance_step x d.normal w hδ hk (fun i => (hd i).1) hSome (fun y hy => (hSep y (hBox y hy)).le)

end Correction
end BoundedWeights
