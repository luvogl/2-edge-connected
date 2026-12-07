module

public import Solution.Optimization.ExactLP.Separation.PairCutRowLayout
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutRowLayout
import all Solution.Optimization.ExactLP.Slack.FlowLP
import all Solution.Optimization.ExactLP.Slack.LPCertificate

/-! # Arithmetic ranks for gadget vertices and path edges -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def pairCutVertexRank (G : Instance) : G.GadgetVertex → ℕ
  | .inl v => v.val
  | .inr e => G.n + e.val

private theorem pair_cut_vertex_idxOf (G : Instance) (v : G.GadgetVertex) :
    (pairCutVertices G).idxOf v = pairCutVertexRank G v := by
  have hi : pairCutVertexRank G v < (pairCutVertices G).length := by
    rw [pair_cut_vertices_length]
    rcases v with v | e
    · exact v.isLt.trans_le (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left e.isLt G.n
  have hGet : (pairCutVertices G)[pairCutVertexRank G v] = v := by
    rcases v with v | e
    · have hv : v.val < ((List.finRange G.n).map (Sum.inl : Fin G.n → G.GadgetVertex)).length := by
        simpa only [List.length_map, List.length_finRange] using v.isLt
      simp only [pairCutVertices, pairCutVertexRank, List.getElem_append_left hv, List.getElem_map,
        List.getElem_finRange]
      rfl
    · have he : ((List.finRange G.n).map (Sum.inl : Fin G.n → G.GadgetVertex)).length ≤ G.n + e.val := by
        simp only [List.length_map, List.length_finRange, Nat.le_add_right]
      simp only [pairCutVertices, pairCutVertexRank, List.getElem_append_right he, List.length_map,
        List.length_finRange, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_finRange]
      rfl
  calc
    (pairCutVertices G).idxOf v = (pairCutVertices G).idxOf (pairCutVertices G)[pairCutVertexRank G v] :=
      congrArg (fun u => (pairCutVertices G).idxOf u) hGet.symm
    _ = _ := (pair_cut_vertices_nodup G).idxOf_getElem _ hi

private theorem get_elem_list_both_orientations {A : Type*} (xs : List A)
    (i : Fin xs.length) (b : Bool) :
    (listBothOrientations xs)[2 * i.val + (if b then 1 else 0)]'
      (by rw [list_orientations_length]; have := i.isLt; cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega) =
      (xs[i.val], b) := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    obtain ⟨j, hj⟩ := i
    cases j with
    | zero => cases b <;> rfl
    | succ k =>
      have hk : k < xs.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hj
      let n := 2 * (k + 1) + (if b then 1 else 0)
      have hIndex : n - 2 = 2 * k + (if b then 1 else 0) := by dsimp [n]; omega
      have hSkip : ([(a, false), (a, true)] : List (A × Bool)).length ≤ n := by simp [n]; omega
      have hLt : n < ([(a, false), (a, true)] ++ listBothOrientations xs).length := by
        simp only [List.length_append, List.length_cons, List.length_nil, list_orientations_length]
        dsimp [n]
        cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega
      change ([(a, false), (a, true)] ++ listBothOrientations xs)[n] = (xs[k], b)
      rw [List.getElem_append_right hSkip]
      simp only [List.length_cons, List.length_nil, hIndex]
      exact ih ⟨k, hk⟩

private def pairCutPathRank (G : Instance) (e : Fin G.m × Bool) : ℕ :=
  2 * e.1.val + if e.2 then 1 else 0

private theorem pair_cut_path_idxOf (G : Instance) (e : Fin G.m × Bool) :
    (pairCutPaths G).idxOf e = pairCutPathRank G e := by
  have hi : e.1.val < (List.finRange G.m).length := by simpa only [List.length_finRange] using e.1.isLt
  have h := get_elem_list_both_orientations (List.finRange G.m) ⟨e.1.val, hi⟩ e.2
  simp only [List.getElem_finRange] at h
  have hk : pairCutPathRank G e < (pairCutPaths G).length := by
    rw [pair_cut_paths_length]
    have := e.1.isLt
    rcases e with ⟨a, b⟩
    cases b <;> simp only [pairCutPathRank, ite_true, ite_false, Bool.false_eq_true] <;> omega
  have hGet : (pairCutPaths G)[pairCutPathRank G e] = e := h
  calc
    _ = (pairCutPaths G).idxOf (pairCutPaths G)[pairCutPathRank G e] :=
      congrArg (fun p => (pairCutPaths G).idxOf p) hGet.symm
    _ = _ := (nodup_list_both_orientations (List.nodup_finRange _)).idxOf_getElem _ hk

end BoundedWeights.ExactLP
