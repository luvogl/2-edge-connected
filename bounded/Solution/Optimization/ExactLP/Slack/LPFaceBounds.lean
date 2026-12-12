module

public import Solution.Optimization.ExactLP.Slack.LPOptimalFaceEncoding
public import Solution.Optimization.ExactLP.Slack.LPVerticesByMidpoint
import all Solution.Optimization.ExactLP.Slack.LPOptimalFaceEncoding
import all Solution.Optimization.ExactLP.Slack.LPVerticesByMidpoint
import Solution.Optimization.ExactLP.Imports

/-! # Uniform bit bounds on a succession of optimal faces -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private structure ListedLPFaceOf (face base : ListedRationalLP) : Prop where
  sameWidth : face.1.length = base.1.length
  feasible : ∀ x, ListedLPFeasible face x → ListedLPFeasible base x
  endpoints : ∀ a b, ListedLPFeasible base a → ListedLPFeasible base b →
    ListedLPFeasible face (listedLPMidpoint a b) → ListedLPFeasible face a ∧ ListedLPFeasible face b

private theorem ListedLPFaceOf.refl (lp : ListedRationalLP) : ListedLPFaceOf lp lp :=
  ⟨rfl, fun _ h => h, fun _ _ ha hb _ => ⟨ha, hb⟩⟩

private theorem ListedLPFaceOf.trans {first next base : ListedRationalLP} (h : ListedLPFaceOf first next)
    (hParent : ListedLPFaceOf next base) : ListedLPFaceOf first base := by
  refine ⟨h.sameWidth.trans hParent.sameWidth, fun x hx => hParent.feasible x (h.feasible x hx), ?_⟩
  intro a b ha hb hMid
  obtain ⟨hA, hB⟩ := hParent.endpoints a b ha hb (h.feasible _ hMid)
  exact h.endpoints a b hA hB hMid

private theorem ListedLPFaceOf.vertex {face base : ListedRationalLP} (h : ListedLPFaceOf face base)
    (x : List ℚ) (hx : ListedLPVertex face x) : ListedLPVertex base x := by
  refine ⟨h.feasible x hx.1, ?_⟩
  intro a b ha hb he
  obtain ⟨hA, hB⟩ := h.endpoints a b ha hb (he.symm ▸ hx.1)
  exact hx.2 a b hA hB he

private theorem listed_dot_midpoint (c a b : List ℚ) (ha : a.length = c.length) (hb : b.length = c.length) :
    listedDot c (listedLPMidpoint a b) = (listedDot c a + listedDot c b) / 2 := by
  induction c generalizing a b with
  | nil => simp [listedDot]
  | cons head tail ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        have hTail := ih xs ys (Nat.succ.inj ha) (Nat.succ.inj hb)
        change head * ((x + y) / 2) + listedDot tail (listedLPMidpoint xs ys) =
          ((head * x + listedDot tail xs) + (head * y + listedDot tail ys)) / 2
        rw [hTail]
        ring

private theorem listed_lp_optimal_face_is_face (lp : ListedRationalLP) (optimum : List ℚ)
    (hOpt : ListedLPOptimal lp optimum) : ListedLPFaceOf (listedLPObjectiveFloor lp (listedDot lp.1 optimum)) lp := by
  let t := listedDot lp.1 optimum
  refine ⟨rfl, fun x hx => ((listed_lp_objective_floor_feasible lp t x).mp hx).1, ?_⟩
  intro a b ha hb hMid
  have hThreshold := ((listed_lp_objective_floor_feasible lp t _).mp hMid).2
  rw [listed_dot_midpoint lp.1 a b ha.1 hb.1] at hThreshold
  have hA := hOpt.2 a ha
  have hB := hOpt.2 b hb
  exact ⟨(listed_lp_objective_floor_feasible lp t a).mpr ⟨ha, by linarith⟩,
    (listed_lp_objective_floor_feasible lp t b).mpr ⟨hb, by linarith⟩⟩

private theorem listed_lp_coordinate_is_face (lp : ListedRationalLP) (axis : Fin lp.1.length) :
    ListedLPFaceOf (listedLPCoordinateObjective lp axis) lp := by
  refine ⟨List.length_ofFn, fun x hx => (listed_lp_coordinate_objective_feasible lp axis x).mp hx, ?_⟩
  exact fun a b ha hb _ => ⟨(listed_lp_coordinate_objective_feasible lp axis a).mpr ha,
    (listed_lp_coordinate_objective_feasible lp axis b).mpr hb⟩

private theorem coordinate_lp_objective_list {n : ℕ} (axis : Fin n) (values : List ℚ) (hLength : values.length = n) :
    listedDot (coordinateLPObjective axis) values = values[axis.val]'(hLength.symm ▸ axis.isLt) := by
  let x (j : Fin n) := values[j.val]'(hLength.symm ▸ j.isLt)
  have hList : List.ofFn x = values := by
    apply List.ext_getElem
    · rw [List.length_ofFn, hLength]
    · intro i hi hj
      simp only [List.getElem_ofFn, x]
  calc
    _ = listedDot (coordinateLPObjective axis) (List.ofFn x) := by rw [hList]
    _ = x axis := coordinate_lp_objective_dot axis x
    _ = _ := rfl

private def listedLPEntryLengthBound (bits : ℕ) : ℕ := 4 * listedLPPrecision bits + 7

private theorem listed_lp_vertex_entry_length (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (values : List ℚ) (h : ListedLPVertex lp values) (q : ℚ) (hq : q ∈ values) :
    (ratWord q).length ≤ listedLPEntryLengthBound (listedLPWord lp).length := by
  obtain ⟨x, rfl, _⟩ := listed_lp_vectorize_feasible lp hr values h.1
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
  have hDet := (listed_lp_vertex_iff lp hr x h.1).mp h
  obtain ⟨hDen, hNum⟩ := listed_lp_determined_fraction_bounds lp hr x hDet j
  have hD := Nat.size_le_size hDen
  have hN := Nat.size_le_size hNum
  rw [Nat.size_pow] at hD hN
  rw [rat_word_length, listedLPEntryLengthBound]
  omega

/-- The optimal value of a coordinate on any inherited face has a short
encoding with a bound from the original LP. -/
private theorem listed_lp_face_coordinate_value_length (base face : ListedRationalLP)
    (hrBase : ListedLPRectangular base) (hrFace : ListedLPRectangular face) (hb : ListedLPBounded face)
    (hFace : ListedLPFaceOf face base) (axis : Fin face.1.length) (optimum : List ℚ)
    (hOpt : ListedLPOptimal (listedLPCoordinateObjective face axis) optimum) :
    (ratWord (listedDot (coordinateLPObjective axis) optimum)).length ≤ listedLPEntryLengthBound (listedLPWord base).length := by
  let coordinate := listedLPCoordinateObjective face axis
  have hr := listed_lp_coordinate_objective_rectangular face axis hrFace
  obtain ⟨x, hBest, hDet⟩ := listed_lp_exists_determined_optimum coordinate hr
    (listed_lp_coordinate_objective_bounded face axis hb) ⟨optimum, hOpt.1⟩
  have hVertex := (listed_lp_vertex_iff coordinate hr x hBest.1).mpr hDet
  have hBaseVertex := ((listed_lp_coordinate_is_face face axis).trans hFace).vertex (List.ofFn x) hVertex
  have hLength : (List.ofFn x).length = face.1.length :=
    ((listed_lp_coordinate_objective_feasible face axis _).mp hBest.1).1
  have hValue : listedDot (coordinateLPObjective axis) optimum = listedDot (coordinateLPObjective axis) (List.ofFn x) :=
    (hBest.2 optimum hOpt.1).antisymm (hOpt.2 (List.ofFn x) hBest.1)
  rw [hValue, coordinate_lp_objective_list axis (List.ofFn x) hLength]
  exact listed_lp_vertex_entry_length base hrBase _ hBaseVertex _ (List.getElem_mem _)

end BoundedWeights.ExactLP
