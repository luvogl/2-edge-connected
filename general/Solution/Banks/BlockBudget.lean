module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Charge the leaf blocks of the remaining bank graph to slack and deficit. -/

public section
noncomputable section
set_option autoImplicit false
open Finset

namespace WeightedECSS.Bank

theorem leaf_bridge_bounds (sAnchor sPrivate deficit weight : ℝ)
    (hDegree : weight = 2+2*sPrivate-deficit) (hPair : weight ≤ 1+sAnchor+sPrivate)
    (hSlack : 0 ≤ sPrivate) :
    1 ≤ sAnchor+deficit ∧ 2-deficit ≤ weight := by
  constructor <;> linarith

theorem leaf_triangle_bounds (sAnchor sPrivate deficit inside incidence : ℝ)
    (hDegree : incidence+2*inside = 4+2*sPrivate-deficit)
    (hPair : inside ≤ 1+sPrivate) (hTriple : incidence+inside ≤ 2+sPrivate+sAnchor) :
    1 ≤ sAnchor+deficit ∧ 2-deficit ≤ incidence := by
  constructor <;> linarith

theorem leaf_block_count {Vertex Block : Type} [DecidableEq Vertex]
    (V : Finset Vertex) (L : Finset Block) (anchor : Block → Vertex) (privateVertices : Block → Finset Vertex)
    (slack deficit : Vertex → ℝ) (incidence : Block → ℝ)
    (hAnchors : ∀ b ∈ L, anchor b ∈ V)
    (hPrivate : ∀ b ∈ L, privateVertices b ⊆ V)
    (hDisjoint : (L : Set Block).PairwiseDisjoint privateVertices)
    (hSlack : ∀ v ∈ V, 0 ≤ slack v) (hDeficit : ∀ v ∈ V, 0 ≤ deficit v)
    (hCharge : ∀ b ∈ L, 1 ≤ slack (anchor b) + ∑ v ∈ privateVertices b, deficit v)
    (hIncidence : ∀ b ∈ L, 2 - (∑ v ∈ privateVertices b, deficit v) ≤ incidence b)
    (hAnchorDegree : ∀ v ∈ V, (∑ b ∈ L with anchor b = v, incidence b) ≤ 2+2*slack v) :
    (L.card : ℝ) ≤ 2 * ((∑ v ∈ V, slack v) + ∑ v ∈ V, deficit v) := by
  classical
  let d (b : Block) := ∑ v ∈ privateVertices b, deficit v
  let fibre (v : Vertex) := L.filter fun b => anchor b = v
  have hd (b : Block) (hb : b ∈ L) : 0 ≤ d b :=
    sum_nonneg fun v hv => hDeficit v (hPrivate b hb hv)
  have hc : ∀ v ∈ L.image anchor, ((fibre v).card : ℝ) ≤ 2*slack v + (3/2)*(∑ b ∈ fibre v, d b) := by
    intro v hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    have hb' : b ∈ fibre (anchor b) := mem_filter.mpr ⟨hb,rfl⟩
    have hOne : 1 ≤ slack (anchor b) + ∑ c ∈ fibre (anchor b), d c :=
      (hCharge b hb).trans (add_le_add_right
        (single_le_sum (f := d) (fun c hc => hd c (mem_filter.mp hc).1) hb') _)
    have hTot := sum_le_sum (s := fibre (anchor b)) (fun c hc => hIncidence c (mem_filter.mp hc).1)
    have hDeg := hAnchorDegree (anchor b) (hAnchors b hb)
    change (∑ c ∈ fibre (anchor b), incidence c) ≤ _ at hDeg
    change (∑ c ∈ fibre (anchor b), (2-d c)) ≤ _ at hTot
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hTot
    linarith only [hOne,hTot,hDeg]
  have hSlackSum : (∑ v ∈ L.image anchor, slack v) ≤ ∑ v ∈ V, slack v :=
    sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hAnchors) (fun v hv _ => hSlack v hv)
  have hDeficitSum : (∑ b ∈ L, d b) ≤ ∑ v ∈ V, deficit v := by
    rw [← sum_biUnion hDisjoint]
    apply sum_le_sum_of_subset_of_nonneg _ (fun v hv _ => hDeficit v hv)
    intro v hv
    obtain ⟨b,hb,hv⟩ := mem_biUnion.mp hv
    exact hPrivate b hb hv
  have hCount : (∑ v ∈ L.image anchor, ((fibre v).card : ℝ)) = L.card := by
    simp only [card_eq_sum_ones,Nat.cast_sum,Nat.cast_one]
    exact sum_fiberwise_of_maps_to (fun b hb => mem_image_of_mem anchor hb) _
  have hTotal : (∑ v ∈ L.image anchor, ∑ b ∈ fibre v, d b) = ∑ b ∈ L, d b :=
    sum_fiberwise_of_maps_to (fun b hb => mem_image_of_mem anchor hb) _
  have hh := sum_le_sum hc
  rw [hCount,sum_add_distrib,← mul_sum,← mul_sum,hTotal] at hh
  have hDef0 : 0 ≤ ∑ v ∈ V, deficit v := sum_nonneg hDeficit
  linarith only [hh,hDeficitSum,hSlackSum,hDef0]

theorem residual_deficit_budget (E d deficit removed remaining : ℝ)
    (hRemaining : remaining ≤ deficit+2*removed+2*d)
    (hE : 1+deficit+d ≤ E) (hDeficit : 0 ≤ deficit) :
    1+remaining+d ≤ 3*E+2*removed := by linarith

theorem residual_chain_count (E selected leaves defects extra chains : ℝ)
    (hE : 0 ≤ E) (hSelected : 0 ≤ selected) (hExtra : extra ≤ E)
    (hDefects : defects ≤ 3*E+2*selected) (hLeaves : leaves ≤ 2*defects)
    (hChains : chains ≤ 16*leaves+defects+selected+extra) :
    chains ≤ 250*(E+selected) := by
  linarith

theorem cycle_purchase_budget (k selected E bought : ℝ)
    (hE : 0 ≤ E) (hSelected : k/10^6 ≤ selected)
    (hBought : bought ≤ 2*k-selected/4+4*E) :
    bought ≤ (2-25/10^8)*k+1500*E := by
  norm_num at *
  linarith

theorem chain_purchase_budget (k selected E p a first second surcharge : ℝ)
    (hK : 0 ≤ k) (hSelected : selected ≤ k/10^6) (hp : p ≤ 250*(E+selected)) (hs : 0 ≤ surcharge)
    (hFirst : first ≤ 2*k-a+6*p) (hSecond : second ≤ k+18*a+6*p+surcharge) :
    min first second ≤ (2-25/10^8)*k + 1500*E+surcharge := by
  have hMin : min first second ≤ 2*k-k/19+6*p+surcharge := by
    by_cases h : k/19 ≤ a
    · exact (min_le_left _ _).trans (hFirst.trans (by linarith only [h,hs]))
    · have ha := le_of_lt (lt_of_not_ge h)
      exact (min_le_right _ _).trans (hSecond.trans (by linarith only [ha]))
  have hChains : 6*p ≤ 1500*E+1500*(k/10^6) := by
    linarith only [hp,hSelected]
  have hCoeff : (1500/10^6-1/19 : ℝ) * k ≤ -(25/10^8)*k :=
    mul_le_mul_of_nonneg_right (by norm_num) hK
  have hCharge : 2*k-k/19+6*p+surcharge ≤ (2-25/10^8)*k+1500*E+surcharge := by
    linarith only [hChains,hCoeff]
  exact hMin.trans hCharge

end WeightedECSS.Bank
