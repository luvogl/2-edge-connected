module

public import Solution.Optimization.ExactLP.Separation.OrdinaryCutRelaxation
public import Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Separation.GadgetCutRelaxation
import all Solution.Optimization.ExactLP.Separation.GreedyCutPotential
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutRelaxation
import all Solution.Optimization.ExactLP.Separation.PairCutSparseEncoding
import all Solution.Optimization.ExactLP.Slack.BinaryLPAssignment
import all Solution.Optimization.ExactLP.Slack.BoundedLPVertices
import all Solution.Optimization.ExactLP.Slack.BoxedLPCapacityRows
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Slack.OptimizationReduction

/-! # Listed bounded LP for a forced ordinary cut -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private abbrev OrdinaryEdgeIndex (G : Instance) := Fin (G.f + G.m)

private def ordinaryEdgeAt (G : Instance) : OrdinaryEdgeIndex G ≃ Edge G := finSumFinEquiv.symm

private def ordinaryVertexBox (G : Instance) (v : Fin G.n) (upper : Bool) : PairCutSparseAddresses :=
  ⟨if upper then -1 else 0, if upper then G.n else v.val, if upper then v.val else G.n,
    G.f + G.m, G.f + G.m⟩

private def ordinaryEdgeBox (G : Instance) (e : OrdinaryEdgeIndex G) (upper : Bool) : PairCutSparseAddresses :=
  ⟨if upper then -1 else 0, G.n, G.n, if upper then G.f + G.m else e.val, if upper then e.val else G.f + G.m⟩

private def ordinarySourceRow (G : Instance) (s : Fin G.n) : PairCutSparseAddresses :=
  ⟨1, s.val, G.n, G.f + G.m, G.f + G.m⟩

private def ordinarySinkRow (G : Instance) (t : Fin G.n) : PairCutSparseAddresses :=
  ⟨0, G.n, t.val, G.f + G.m, G.f + G.m⟩

private def ordinaryGapRow (G : Instance) (e : OrdinaryEdgeIndex G) (reverse : Bool) : PairCutSparseAddresses :=
  let endpoints := G.ends (ordinaryEdgeAt G e)
  ⟨0, if reverse then endpoints.1.val else endpoints.2.val, if reverse then endpoints.2.val else endpoints.1.val,
    e.val, G.f + G.m⟩

private def ordinaryCutRowOrder (G : Instance) (s t : Fin G.n) : List PairCutSparseAddresses :=
  ((List.finRange G.n).flatMap fun v => [ordinaryVertexBox G v false, ordinaryVertexBox G v true]) ++
    ((List.finRange (G.f + G.m)).flatMap fun e => [ordinaryEdgeBox G e false, ordinaryEdgeBox G e true]) ++
    [ordinarySourceRow G s, ordinarySinkRow G t] ++
    ((List.finRange (G.f + G.m)).flatMap fun e => [ordinaryGapRow G e false, ordinaryGapRow G e true])

private def ordinaryCutListedRow (G : Instance) (a : PairCutSparseAddresses) : ℚ × List ℚ :=
  (a.rhs, differenceCoefficients G.n a.vertexPositive a.vertexNegative ++
    differenceCoefficients (G.f + G.m) a.pathPositive a.pathNegative)

private def ordinaryCutObjective (G : Instance) (x : Point G) : List ℚ :=
  List.replicate G.n 0 ++ List.ofFn (fun e : OrdinaryEdgeIndex G => -ordinaryCutWeight G x (ordinaryEdgeAt G e))

private def ordinaryCutLP (G : Instance) (x : Point G) (s t : Fin G.n) : ListedRationalLP :=
  (ordinaryCutObjective G x, (ordinaryCutRowOrder G s t).map (ordinaryCutListedRow G))

private def ordinaryCutAssignment (G : Instance) (y : Fin G.n → ℚ) (d : Edge G → ℚ) : List ℚ :=
  List.ofFn y ++ List.ofFn (fun e : OrdinaryEdgeIndex G => d (ordinaryEdgeAt G e))

private theorem listed_dot_append (a b x y : List ℚ) (h : a.length = x.length) :
    listedDot (a ++ b) (x ++ y) = listedDot a x + listedDot b y := by
  simp only [listedDot, List.zipWith_append h, List.sum_append]

private def valueAtAddress {n : ℕ} (x : Fin n → ℚ) (j : ℕ) : ℚ :=
  if hj : j < n then x ⟨j, hj⟩ else 0

private theorem address_coefficient_dot {n : ℕ} (x : Fin n → ℚ) (j : ℕ) :
    (∑ i : Fin n, addressCoefficient i.val j * x i) = valueAtAddress x j := by
  classical
  by_cases hj : j < n
  · let k : Fin n := ⟨j, hj⟩
    have hVal (i : Fin n) : i.val = j ↔ k = i :=
      ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩
    simp only [addressCoefficient, hVal, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true,
      valueAtAddress, dite_eq_left hj, k]
  · have hNe (i : Fin n) : i.val ≠ j := fun h => hj (h ▸ i.isLt)
    simp only [addressCoefficient, hNe, ite_false, zero_mul, sum_const_zero, valueAtAddress, dite_eq_right hj]

private theorem listed_dot_difference_coefficients {n : ℕ} (p m : ℕ) (x : Fin n → ℚ) :
    listedDot (differenceCoefficients n p m) (List.ofFn x) = valueAtAddress x p - valueAtAddress x m := by
  rw [differenceCoefficients, listed_dot_of_fn]
  simp only [dotProduct, sub_mul, sum_sub_distrib, address_coefficient_dot]

private theorem ordinary_cut_row_dot (G : Instance) (a : PairCutSparseAddresses)
    (y : Fin G.n → ℚ) (d : Edge G → ℚ) :
    listedDot (ordinaryCutListedRow G a).2 (ordinaryCutAssignment G y d) =
      (valueAtAddress y a.vertexPositive - valueAtAddress y a.vertexNegative) +
      (valueAtAddress (fun e : OrdinaryEdgeIndex G => d (ordinaryEdgeAt G e)) a.pathPositive -
        valueAtAddress (fun e : OrdinaryEdgeIndex G => d (ordinaryEdgeAt G e)) a.pathNegative) := by
  change listedDot (_ ++ _) (_ ++ _) = _
  rw [listed_dot_append]
  · simp only [listed_dot_difference_coefficients]
  · simp only [differenceCoefficients, List.length_ofFn]

private theorem value_at_fin {n : ℕ} (x : Fin n → ℚ) (i : Fin n) :
    valueAtAddress x i.val = x i := by
  simp only [valueAtAddress, dite_eq_left i.isLt, Fin.eta]

private theorem value_at_end {n : ℕ} (x : Fin n → ℚ) : valueAtAddress x n = 0 := by
  simp only [valueAtAddress, lt_irrefl, dite_false]

private theorem ordinary_cut_lp_feasible_iff (G : Instance) (x : Point G) (s t : Fin G.n)
    (y : Fin G.n → ℚ) (d : Edge G → ℚ) :
    ListedLPFeasible (ordinaryCutLP G x s t) (ordinaryCutAssignment G y d) ↔
      OrdinaryCutCoordinates G s t y d := by
  let dot (a : PairCutSparseAddresses) := listedDot (ordinaryCutListedRow G a).2 (ordinaryCutAssignment G y d)
  have hVertex (v : Fin G.n) :
      ((ordinaryVertexBox G v false).rhs ≤ dot (ordinaryVertexBox G v false) ∧
        (ordinaryVertexBox G v true).rhs ≤ dot (ordinaryVertexBox G v true)) ↔ 0 ≤ y v ∧ y v ≤ 1 := by
    simp only [dot, ordinary_cut_row_dot, ordinaryVertexBox, Bool.false_eq_true, ite_false, ite_true,
      value_at_fin, value_at_end, zero_sub, sub_zero, sub_self, add_zero, neg_le_neg_iff]
  have hEdge (e : OrdinaryEdgeIndex G) :
      ((ordinaryEdgeBox G e false).rhs ≤ dot (ordinaryEdgeBox G e false) ∧
        (ordinaryEdgeBox G e true).rhs ≤ dot (ordinaryEdgeBox G e true)) ↔
          0 ≤ d (ordinaryEdgeAt G e) ∧ d (ordinaryEdgeAt G e) ≤ 1 := by
    simp only [dot, ordinary_cut_row_dot, ordinaryEdgeBox, Bool.false_eq_true, ite_false, ite_true,
      value_at_fin, value_at_end, zero_sub, sub_zero, sub_self, zero_add, neg_le_neg_iff]
  have hSource : (ordinarySourceRow G s).rhs ≤ dot (ordinarySourceRow G s) ↔ 1 ≤ y s := by
    simp only [dot, ordinary_cut_row_dot, ordinarySourceRow, value_at_fin, value_at_end, sub_zero, sub_self, add_zero]
  have hSink : (ordinarySinkRow G t).rhs ≤ dot (ordinarySinkRow G t) ↔ y t ≤ 0 := by
    simp only [dot, ordinary_cut_row_dot, ordinarySinkRow, value_at_fin, value_at_end, zero_sub, sub_self, add_zero,
      Left.nonneg_neg_iff]
  have hGap (e : OrdinaryEdgeIndex G) :
      ((ordinaryGapRow G e false).rhs ≤ dot (ordinaryGapRow G e false) ∧
        (ordinaryGapRow G e true).rhs ≤ dot (ordinaryGapRow G e true)) ↔
          |ordinaryEdgeGap G y (ordinaryEdgeAt G e)| ≤ d (ordinaryEdgeAt G e) := by
    simp only [dot, ordinary_cut_row_dot, ordinaryGapRow, ordinaryEdgeGap, Bool.false_eq_true, ite_false, ite_true,
      value_at_fin, value_at_end, sub_zero, abs_le]
    constructor <;> intro h <;> exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
  have hLen : (ordinaryCutAssignment G y d).length = (ordinaryCutObjective G x).length := by
    simp only [ordinaryCutAssignment, ordinaryCutObjective, List.length_ofFn, List.length_replicate, List.length_append]
  have hConditions :
      ListedLPFeasible (ordinaryCutLP G x s t) (ordinaryCutAssignment G y d) ↔
        (∀ v, 0 ≤ y v ∧ y v ≤ 1) ∧
        (∀ e : OrdinaryEdgeIndex G, 0 ≤ d (ordinaryEdgeAt G e) ∧ d (ordinaryEdgeAt G e) ≤ 1) ∧
        (1 ≤ y s ∧ y t ≤ 0) ∧ (∀ e : OrdinaryEdgeIndex G, |ordinaryEdgeGap G y (ordinaryEdgeAt G e)| ≤ d (ordinaryEdgeAt G e)) := by
    change (ordinaryCutAssignment G y d).length = (ordinaryCutObjective G x).length ∧
      (∀ row ∈ (ordinaryCutRowOrder G s t).map (ordinaryCutListedRow G),
        row.1 ≤ listedDot row.2 (ordinaryCutAssignment G y d)) ↔ _
    simp only [hLen, true_and, List.forall_mem_map, ordinaryCutRowOrder, List.forall_mem_append,
      List.forall_mem_flatMap, List.mem_finRange, forall_true_left, List.forall_mem_cons]
    change (((∀ v, (ordinaryVertexBox G v false).rhs ≤ dot (ordinaryVertexBox G v false) ∧
          (ordinaryVertexBox G v true).rhs ≤ dot (ordinaryVertexBox G v true) ∧ _) ∧
        (∀ e : OrdinaryEdgeIndex G, (ordinaryEdgeBox G e false).rhs ≤ dot (ordinaryEdgeBox G e false) ∧
          (ordinaryEdgeBox G e true).rhs ≤ dot (ordinaryEdgeBox G e true) ∧ _)) ∧
        ((ordinarySourceRow G s).rhs ≤ dot (ordinarySourceRow G s) ∧
          (ordinarySinkRow G t).rhs ≤ dot (ordinarySinkRow G t) ∧ _)) ∧
      (∀ e : OrdinaryEdgeIndex G, (ordinaryGapRow G e false).rhs ≤ dot (ordinaryGapRow G e false) ∧
        (ordinaryGapRow G e true).rhs ≤ dot (ordinaryGapRow G e true) ∧ _) ↔ _
    simp only [List.not_mem_nil, false_implies, implies_true, and_true]
    simp only [hVertex, hEdge, hSource, hSink, hGap, and_assoc]
  rw [hConditions]
  constructor
  · rintro ⟨hY, hD, ⟨hs, ht⟩, hG⟩
    exact ⟨hY, fun e => by simpa using hD ((ordinaryEdgeAt G).symm e),
      le_antisymm (hY s).2 hs, le_antisymm ht (hY t).1,
      fun e => by simpa using hG ((ordinaryEdgeAt G).symm e)⟩
  · intro h
    exact ⟨h.vertex_box, fun e => h.edge_box _, ⟨h.source.ge, h.sink.le⟩, fun e => h.gap _⟩

private theorem ordinary_cut_lp_objective (G : Instance) (x : Point G) (y : Fin G.n → ℚ) (d : Edge G → ℚ) :
    listedDot (ordinaryCutObjective G x) (ordinaryCutAssignment G y d) = -ordinaryFractionalCost G x d := by
  rw [ordinaryCutObjective, ordinaryCutAssignment, listed_dot_append (h := by simp only [List.length_replicate, List.length_ofFn])]
  rw [← List.ofFn_const, listed_dot_of_fn, listed_dot_of_fn]
  simp only [dotProduct, zero_mul, sum_const_zero, zero_add, neg_mul, sum_neg_distrib, ordinaryFractionalCost]
  rw [Equiv.sum_comp (ordinaryEdgeAt G) (fun e => ordinaryCutWeight G x e * d e)]

private theorem ordinary_cut_lp_rectangular (G : Instance) (x : Point G) (s t : Fin G.n) :
    ListedLPRectangular (ordinaryCutLP G x s t) := by
  intro row hr
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
  simp only [ordinaryCutLP, ordinaryCutListedRow, ordinaryCutObjective, differenceCoefficients,
    List.length_append, List.length_replicate, List.length_ofFn]

private def ordinaryAssignmentVertex (G : Instance) (values : List ℚ) (v : Fin G.n) : ℚ :=
  assignmentAt values v.val

private def ordinaryAssignmentEdge (G : Instance) (values : List ℚ) (e : Edge G) : ℚ :=
  assignmentAt values (G.n + ((ordinaryEdgeAt G).symm e).val)

private theorem ordinary_cut_assignment_of_values (G : Instance) (values : List ℚ)
    (h : values.length = G.n + (G.f + G.m)) :
    ordinaryCutAssignment G (ordinaryAssignmentVertex G values) (ordinaryAssignmentEdge G values) = values := by
  let read (i : Fin (G.n + (G.f + G.m))) := assignmentAt values i.val
  have hRead : List.ofFn read = values := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, h]
    · intro i _ hi
      simp only [List.getElem_ofFn, read, assignment_at_getElem _ _ hi]
  calc
    _ = List.ofFn read := by
      rw [List.ofFn_add]
      simp only [ordinaryCutAssignment, read, ordinaryAssignmentEdge,
        Equiv.symm_apply_apply, Fin.val_castLE, Fin.val_natAdd]
      rfl
    _ = values := hRead

private theorem ordinary_cut_lp_bounded (G : Instance) (x : Point G) (s t : Fin G.n) :
    ListedLPBounded (ordinaryCutLP G x s t) := by
  refine ⟨1, fun values hFeas q hMem => ?_⟩
  have hLength : values.length = G.n + (G.f + G.m) := by
    simpa only [ordinaryCutLP, ordinaryCutObjective, List.length_append, List.length_replicate, List.length_ofFn] using hFeas.1
  let y := ordinaryAssignmentVertex G values
  let d := ordinaryAssignmentEdge G values
  have hAssignment : ordinaryCutAssignment G y d = values := ordinary_cut_assignment_of_values G values hLength
  rw [← hAssignment] at hFeas hMem
  have hBoxes := (ordinary_cut_lp_feasible_iff G x s t y d).mp hFeas
  rcases List.mem_append.mp hMem with hV | hE
  · obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hV
    exact (abs_of_nonneg (hBoxes.vertex_box v).1).trans_le (hBoxes.vertex_box v).2
  · obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hE
    exact (abs_of_nonneg (hBoxes.edge_box (ordinaryEdgeAt G e)).1).trans_le (hBoxes.edge_box (ordinaryEdgeAt G e)).2

private theorem ordinary_cut_lp_feasible (G : Instance) (x : Point G) (s t : Fin G.n) (hne : s ≠ t) :
    ∃ values, ListedLPFeasible (ordinaryCutLP G x s t) values := by
  let U : Shore G := {s}
  let y := cutIndicator U
  let d := fun e => |ordinaryEdgeGap G y e|
  have hCut := ordinary_cut_indicator_coordinates G x U (mem_singleton_self s)
    (fun ht => hne (mem_singleton.mp ht).symm)
  exact ⟨_, (ordinary_cut_lp_feasible_iff G x s t y d).mpr hCut.1⟩

private theorem ordinary_cut_lp_optimal_shore (G : Instance) (x : Point G) (hBox : ∀ e, 0 ≤ x e)
    (s t : Fin G.n) (values : List ℚ) (hOpt : ListedLPOptimal (ordinaryCutLP G x s t) values) :
    let U := cutLevel (ordinaryAssignmentVertex G values) univ 1
    s ∈ U ∧ t ∉ U ∧ ordinaryCutValue G x U = -listedDot (ordinaryCutObjective G x) values ∧
      ∀ W : Shore G, s ∈ W → t ∉ W → ordinaryCutValue G x U ≤ ordinaryCutValue G x W := by
  have hLength : values.length = G.n + (G.f + G.m) := by
    simpa only [ordinaryCutLP, ordinaryCutObjective, List.length_append, List.length_replicate, List.length_ofFn]
      using hOpt.1.1
  let y := ordinaryAssignmentVertex G values
  let d := ordinaryAssignmentEdge G values
  have hAssignment : ordinaryCutAssignment G y d = values := ordinary_cut_assignment_of_values G values hLength
  have hCoords : OrdinaryCutCoordinates G s t y d :=
    (ordinary_cut_lp_feasible_iff G x s t y d).mp (hAssignment.symm ▸ hOpt.1)
  have hCost : listedDot (ordinaryCutObjective G x) values = -ordinaryFractionalCost G x d := by
    rw [← hAssignment, ordinary_cut_lp_objective]
  have hMin (z : Fin G.n → ℚ) (f : Edge G → ℚ) (h : OrdinaryCutCoordinates G s t z f) :
      ordinaryFractionalCost G x d ≤ ordinaryFractionalCost G x f := by
    have hLe := hOpt.2 _ ((ordinary_cut_lp_feasible_iff G x s t z f).mpr h)
    change listedDot (ordinaryCutObjective G x) (ordinaryCutAssignment G z f) ≤
      listedDot (ordinaryCutObjective G x) values at hLe
    rw [ordinary_cut_lp_objective, hCost, neg_le_neg_iff] at hLe
    exact hLe
  simpa only [hCost, neg_neg] using ordinary_optimal_top_cut G x hBox hCoords hMin

end BoundedWeights.ExactLP
