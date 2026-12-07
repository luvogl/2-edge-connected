module

public import Solution.Optimization.ExactLP.Separation.PairCutLPDualFields
public import Solution.Optimization.ExactLP.Separation.PairCutRanks
import all Solution.Optimization.ExactLP.Separation.PairCutLPDualFields
import all Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutLPSolver
import all Solution.Optimization.ExactLP.Separation.PairCutRanks
import all Solution.Optimization.ExactLP.Separation.PairCutRowLayout
import all Solution.Optimization.ExactLP.Slack.BoxedLPBasicRows
import all Solution.Optimization.ExactLP.Slack.FlowLP

/-! # Coefficients preceding the multiplier part of a balance row -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def pairCutBalanceFrontWord (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (a : SlackFlowColumn G) (negative : Bool) : Word :=
  let L := (pairCutRowData G x s t (.balance a negative)).2
  (pairCutFrontOrder G).flatMap fun c => ratWord (L (Pi.single c 1))

private theorem coordinate_coefficients_for_order {A : Type*} [DecidableEq A] (order : List A) (h : order.Nodup)
    (i : Fin order.length) (q : ℚ) :
    coordinateCoefficients i q = order.map fun a => if order[i.val] = a then q else 0 := by
  apply List.ext_getElem
  · simp only [coordinateCoefficients, List.length_ofFn, List.length_map]
  · intro j hj hj'
    have hJ : j < order.length := by simpa only [List.length_map] using hj'
    have heq : i = (⟨j, hJ⟩ : Fin order.length) ↔ order[i.val] = order[j] :=
      ⟨fun he => h.getElem_inj_iff.mpr (congrArg Fin.val he),
        fun he => Fin.ext (h.getElem_inj_iff.mp he)⟩
    simp only [coordinateCoefficients, List.getElem_ofFn, List.getElem_map, heq]

private def pairCutOriginalFrontRank (G : Instance) (v : Fin G.n) :
    Fin (pairCutFrontOrder G).length :=
  ⟨v.val, by rw [pair_cut_front_order_length]; have := v.isLt; omega⟩

private theorem pair_cut_original_front_at_rank (G : Instance) (v : Fin G.n) :
    (pairCutFrontOrder G)[(pairCutOriginalFrontRank G v).val] = .inl (.inl v) := by
  let a := (pairCutVertices G).map (Sum.inl : G.GadgetVertex → PairCutVariable G)
  let b := (pairCutPaths G).map (fun e => (Sum.inr (.inl e) : PairCutVariable G))
  have hFront : v.val < a.length := by
    rw [show a.length = G.n + G.m by rw [List.length_map, pair_cut_vertices_length]]
    exact v.isLt.trans_le (Nat.le_add_right _ _)
  have hVertex : v.val < (pairCutVertices G).length := by simpa only [a, List.length_map] using hFront
  have hGet : (pairCutVertices G)[v.val]'hVertex = .inl v := by
    have hIdx := List.idxOf_lt_length_of_mem (pair_cut_vertices_complete G (.inl v))
    have hv : (pairCutVertices G).idxOf (.inl v) = v.val := pair_cut_vertex_idxOf G (.inl v)
    exact ((pair_cut_vertices_nodup G).getElem_inj_iff.mpr hv.symm).trans
      (List.getElem_idxOf hIdx)
  have hTotal : v.val < (a ++ b).length := by rw [List.length_append]; omega
  have hLeft : (a ++ b)[v.val]'hTotal = a[v.val]'hFront := List.getElem_append_left hFront
  have hMap : a[v.val]'hFront = Sum.inl ((pairCutVertices G)[v.val]'hVertex) :=
    List.getElem_map Sum.inl
  exact hLeft.trans (hMap.trans (congrArg Sum.inl hGet))

private theorem pair_cut_price_only_at_front (G : Instance) (x : Point G) (a : SlackFlowColumn G)
    (c : PairCutVariable G) (hc : c ∈ pairCutFrontOrder G) :
    pairCutBalanceLinear G x a (Pi.single c 1) = pairCutPriceLinear G a (Pi.single c 1) := by
  have hZero (r : BoxedSlackRow G) :
      pairCutMultiplierLinear G r (Pi.single c 1) = 0 := by
    change (Pi.single c (1 : ℚ) : PairCutVariable G → ℚ) (.inr (.inr r)) = 0
    apply Pi.single_eq_of_ne
    intro he
    rcases List.mem_append.mp hc with hv | hp
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
      cases he
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
      cases he
  simp only [pairCutBalanceLinear, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, hZero,
    smul_zero, sum_const_zero, add_zero]

private theorem pair_cut_price_balance_front_word (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (v : Fin G.n) (sign negative : Bool) :
    pairCutBalanceFrontWord G x s t (.inl (v, sign)) negative =
      (coordinateCoefficients (pairCutOriginalFrontRank G v) (if sign = negative then 1 else -1)).flatMap ratWord := by
  have hNodup := pair_cut_column_order_nodup G
  rw [pair_cut_column_order_split] at hNodup
  rw [coordinate_coefficients_for_order _ (List.nodup_append'.mp hNodup).1, pair_cut_original_front_at_rank]
  simp only [pairCutBalanceFrontWord, List.flatMap_def, List.map_map, Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro c hc
  apply congrArg ratWord
  have hBal := pair_cut_price_only_at_front G x (.inl (v, sign)) c hc
  let slot : PairCutVariable G := .inl (.inl v)
  have hBasis : pairCutVertexLinear G (.inl v) (Pi.single c 1) = if slot = c then 1 else 0 := by
    change (Pi.single c (1 : ℚ) : PairCutVariable G → ℚ) slot = _
    by_cases h : slot = c
    · rw [h, Pi.single_eq_same, ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne h, ite_eq_right h]
  change (pairCutRowData G x s t (.balance (.inl (v, sign)) negative)).2 (Pi.single c 1) =
    if slot = c then (if sign = negative then 1 else -1) else 0
  cases negative
  · change pairCutBalanceLinear G x (.inl (v, sign)) (Pi.single c 1) = _
    rw [hBal]
    cases sign <;> by_cases h : slot = c <;>
      simp only [pairCutPriceLinear, LinearMap.neg_apply, hBasis, h, Bool.true_eq_false, Bool.false_eq_true,
        ite_true, ite_false, neg_zero]
  · change -pairCutBalanceLinear G x (.inl (v, sign)) (Pi.single c 1) = _
    rw [hBal]
    cases sign <;> by_cases h : slot = c <;>
      simp only [pairCutPriceLinear, LinearMap.neg_apply, hBasis, h, Bool.false_eq_true,
        ite_true, ite_false, neg_zero, neg_neg]

private theorem pair_cut_flow_balance_front_word (G : Instance) (x : Point G) (s t : G.GadgetVertex)
    (a : (Fin G.n × Fin G.n) × SlackNetworkArc G) (negative : Bool) :
    pairCutBalanceFrontWord G x s t (.inr a) negative =
      (List.replicate (pairCutFrontOrder G).length (0 : ℚ)).flatMap ratWord := by
  calc
    _ = (pairCutFrontOrder G).flatMap (fun _ => ratWord 0) := by
      unfold pairCutBalanceFrontWord
      simp only [List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro c hc
      apply congrArg ratWord
      have hBal := pair_cut_price_only_at_front G x (.inr a) c hc
      cases negative
      · change pairCutBalanceLinear G x (.inr a) (Pi.single c 1) = 0
        exact hBal
      · change -pairCutBalanceLinear G x (.inr a) (Pi.single c 1) = 0
        rw [hBal]
        rfl
    _ = _ := by simp only [List.flatMap_def, List.map_const', List.map_replicate]

end BoundedWeights.ExactLP
