module

public import Solution.Optimization.ExactLP.Separation.PairCutLPSolver
public import Solution.Optimization.ExactLP.Slack.BoxedLPBasicRows
import all Solution.Optimization.ExactLP.Separation.PairCutLPMatrix
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutLPSolver
import all Solution.Optimization.ExactLP.Separation.SlackDualMultipliers
import all Solution.Optimization.ExactLP.Slack.BoxedLPBasicRows
import all Solution.Optimization.ExactLP.Slack.BoxedLPHeader
import all Solution.Optimization.ExactLP.Slack.FlowLP
import all Solution.Optimization.ExactLP.Slack.LPCertificate

/-! # Column groups and coordinate rows of the pair-cut matrix -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def pairCutFrontOrder (G : Instance) : List (PairCutVariable G) :=
  (pairCutVertices G).map Sum.inl ++ (pairCutPaths G).map (fun e => .inr (.inl e))

private def pairCutMultiplierOrder (G : Instance) : List (PairCutVariable G) :=
  (slackLPRowOrder G).map (fun r => .inr (.inr r))

private theorem pair_cut_column_order_split (G : Instance) :
    pairCutColumnOrder G = pairCutFrontOrder G ++ pairCutMultiplierOrder G := by
  simp only [pairCutColumnOrder, pairCutFrontOrder, pairCutMultiplierOrder, List.map_append,
    List.map_map, Function.comp_def, List.append_assoc]

private theorem pair_cut_vertices_length (G : Instance) :
    (pairCutVertices G).length = G.n + G.m := by
  simp only [pairCutVertices, List.length_append, List.length_map, List.length_finRange]

private theorem pair_cut_paths_length (G : Instance) :
    (pairCutPaths G).length = 2 * G.m := by
  simp only [pairCutPaths, list_orientations_length, List.length_finRange]

private theorem pair_cut_front_order_length (G : Instance) :
    (pairCutFrontOrder G).length = (G.n + G.m) + 2 * G.m := by
  simp only [pairCutFrontOrder, List.length_append, List.length_map, pair_cut_vertices_length,
    pair_cut_paths_length]

private theorem pair_cut_front_order_cap (G : Instance) {a : PairCutVariable G}
    (h : a ∈ pairCutFrontOrder G) : pairCutVariableCap G a = 1 := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    rfl
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
    rfl

private theorem pair_cut_multiplier_order_cap (G : Instance) {a : PairCutVariable G}
    (h : a ∈ pairCutMultiplierOrder G) : pairCutVariableCap G a = slackDualMultiplierBound G := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
  rfl

private theorem pair_cut_box_row_coefficients (G : Instance) (x : Point G)
    (s t : G.GadgetVertex) (i : Fin (pairCutColumnOrder G).length) (upper : Bool) :
    (pairCutListedRow G x s t (.box (pairCutColumnOrder G)[i.val] upper)).2 =
      coordinateCoefficients i (if upper then -1 else 1) := by
  let cols := pairCutColumnOrder G
  apply List.ext_getElem
  · simp only [pairCutListedRow, List.length_map, coordinateCoefficients, List.length_ofFn]
  · intro j hj hj'
    have hJ : j < cols.length := by simpa only [coordinateCoefficients, List.length_ofFn] using hj'
    have hInject : cols[i.val] = cols[j] ↔ i = (⟨j, hJ⟩ : Fin cols.length) :=
      (pair_cut_column_order_nodup G).getElem_inj_iff.trans
        (Iff.intro (fun h => Fin.ext h) (fun h => congrArg Fin.val h))
    have hBasis : (Pi.single cols[j] (1 : ℚ) : PairCutVariable G → ℚ) cols[i.val] =
        if i = (⟨j, hJ⟩ : Fin cols.length) then 1 else 0 := by
      by_cases he : cols[i.val] = cols[j]
      · rw [he, Pi.single_eq_same, ite_eq_left (hInject.mp he)]
      · rw [Pi.single_eq_of_ne he, ite_eq_right (fun h => he (hInject.mpr h))]
    cases upper <;>
      simp only [pairCutListedRow, List.getElem_map, pairCutRowData, pairCutSign, ite_true, ite_false,
        LinearMap.neg_apply, LinearMap.proj_apply, coordinateCoefficients, List.getElem_ofFn,
        Bool.false_eq_true]
    · exact hBasis
    · change -((Pi.single cols[j] (1 : ℚ) : PairCutVariable G → ℚ) cols[i.val]) =
        if i = (⟨j, hJ⟩ : Fin cols.length) then -1 else 0
      rw [hBasis]
      by_cases h : i = (⟨j, hJ⟩ : Fin cols.length) <;> simp only [h, ite_true, ite_false, neg_zero]

end BoundedWeights.ExactLP
