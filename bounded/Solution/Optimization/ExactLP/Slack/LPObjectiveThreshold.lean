module

public import Solution.Optimization.ExactLP.Slack.BoundedLPBitBounds
public import Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import all Solution.Optimization.ExactLP.Slack.BoundedLPBitBounds
import all Solution.Optimization.ExactLP.Slack.ObjectiveCoordinateEncoding
import Solution.Optimization.ExactLP.Imports

/-! # Feasibility queries for an LP's objective value -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

private def listedLPObjectiveFloor (lp : ListedRationalLP) (t : ℚ) : ListedRationalLP :=
  (lp.1, (t, lp.1) :: lp.2)

private theorem listed_lp_objective_floor_feasible (lp : ListedRationalLP) (t : ℚ) (values : List ℚ) :
    ListedLPFeasible (listedLPObjectiveFloor lp t) values ↔
      ListedLPFeasible lp values ∧ t ≤ listedDot lp.1 values := by
  constructor
  · intro h
    exact ⟨⟨h.1, fun row hr => h.2 row (List.mem_cons_of_mem _ hr)⟩, h.2 _ List.mem_cons_self⟩
  · rintro ⟨h, hFloor⟩
    refine ⟨h.1, ?_⟩
    intro row hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hFloor
    · exact h.2 row hr

private theorem listed_lp_objective_floor_rectangular (lp : ListedRationalLP) (t : ℚ)
    (h : ListedLPRectangular lp) : ListedLPRectangular (listedLPObjectiveFloor lp t) := by
  intro row hr
  rcases List.mem_cons.mp hr with rfl | hr
  · rfl
  · exact h row hr

private theorem listed_lp_objective_floor_bounded (lp : ListedRationalLP) (t : ℚ)
    (h : ListedLPBounded lp) : ListedLPBounded (listedLPObjectiveFloor lp t) := by
  obtain ⟨B, hb⟩ := h
  exact ⟨B, fun values hv => hb values ((listed_lp_objective_floor_feasible lp t values).mp hv).1⟩

private theorem objective_floor_iff_le_optimum (lp : ListedRationalLP) (t : ℚ) (optimum : List ℚ)
    (h : ListedLPOptimal lp optimum) :
    (∃ values, ListedLPFeasible (listedLPObjectiveFloor lp t) values) ↔ t ≤ listedDot lp.1 optimum := by
  constructor
  · rintro ⟨values, hFeasible⟩
    obtain ⟨hBase, hFloor⟩ := (listed_lp_objective_floor_feasible lp t values).mp hFeasible
    exact hFloor.trans (h.2 values hBase)
  · intro hFloor
    exact ⟨optimum, (listed_lp_objective_floor_feasible lp t optimum).mpr ⟨h.1, hFloor⟩⟩

private noncomputable def objectiveFloorFromFieldsMachine : PolyMachine :=
  let fields := takeFramePayloadMachine
  let width := composePolyMachines fields keepFrameContextMachine
  let rowFields := composePolyMachines fields takeFramePayloadMachine
  let rows := composePolyMachines rowFields keepFrameContextMachine
  let records := composePolyMachines rowFields takeFramePayloadMachine
  let objective := composePolyMachines (pairOutputMachine width records) takeRationalRecordsMachine
  let header := concatenateOutputsMachine (composePolyMachines width countFlagsMachine)
    (composePolyMachines rows (offsetUnaryCountMachine 1))
  concatenateOutputsMachine header (concatenateOutputsMachine objective
    (concatenateOutputsMachine keepFrameContextMachine records))

private theorem objective_floor_from_fields_machine_computes (lp : ListedRationalLP) (t : ℚ) :
    objectiveFloorFromFieldsMachine.computes (slackContextWord (ratWord t) (listedLPFieldsWord lp))
      (listedLPWord (listedLPObjectiveFloor lp t)) := by
  let raw := listedLPFieldsWord lp
  let width := unaryNatWord lp.1.length
  let rows := unaryNatWord lp.2.length
  let records := (listedLPRecords lp).flatMap ratWord
  let tail := (lp.2.flatMap fun r => r.1 :: r.2).flatMap ratWord
  have hRaw := take_frame_payload_computes (ratWord t) raw
  have hWidth := compose_poly_machines_computes _ _ _ _ _ hRaw (keep_frame_context_machine_computes width
    (slackContextWord rows records))
  have hRowsAndRecords := compose_poly_machines_computes _ _ _ _ _ hRaw
    (take_frame_payload_computes width (slackContextWord rows records))
  have hRows := compose_poly_machines_computes _ _ _ _ _ hRowsAndRecords (keep_frame_context_machine_computes rows records)
  have hRecords := compose_poly_machines_computes _ _ _ _ _ hRowsAndRecords (take_frame_payload_computes rows records)
  have hTake := take_rational_records_machine_computes lp.1 tail
  change takeRationalRecordsMachine.computes (slackContextWord width (lp.1.flatMap ratWord ++ tail)) _ at hTake
  have hRecordsWord : records = lp.1.flatMap ratWord ++ tail := by
    simp only [records, listedLPRecords, List.flatMap_append, tail]
  rw [← hRecordsWord] at hTake
  have hObjective := compose_poly_machines_computes _ _ _ _ _
    (pair_output_machine_computes _ _ _ _ _ hWidth hRecords) hTake
  have hHeader := concatenate_outputs_machine_computes
    (compose_poly_machines_computes _ _ _ _ _ hWidth (count_unary_nat_word_machine_computes lp.1.length))
    (compose_poly_machines_computes _ _ _ _ _ hRows (offset_unary_count_machine_computes lp.2.length 1))
  have h := concatenate_outputs_machine_computes hHeader (concatenate_outputs_machine_computes hObjective
    (concatenate_outputs_machine_computes (keep_frame_context_machine_computes (ratWord t) raw) hRecords))
  simpa only [objectiveFloorFromFieldsMachine, listedLPWord, listedLPObjectiveFloor, List.length_cons, List.flatMap_cons,
    encodeListedLPRow, records, listedLPRecords, List.flatMap_append, flat_map_listed_lp_rows, List.append_assoc] using h

private noncomputable def listedLPObjectiveFloorEncoder : PolyMachine :=
  composePolyMachines (framePolyMachine listedLPFieldsMachine true) objectiveFloorFromFieldsMachine

/-- Add the requested objective lower bound directly to the encoded LP. -/
private theorem listed_lp_objective_floor_encoder_computes (lp : ListedRationalLP) (t : ℚ) :
    listedLPObjectiveFloorEncoder.computes (slackContextWord (ratWord t) (listedLPWord lp))
      (listedLPWord (listedLPObjectiveFloor lp t)) :=
  compose_poly_machines_computes _ _ _ _ _
    (frame_machine_maps_payload _ _ _ _ (listed_lp_fields_machine_computes lp))
    (objective_floor_from_fields_machine_computes lp t)

private def DecidesBoundedListedLPFeasibility (check : PolyMachine) : Prop :=
  ∀ lp, ListedLPRectangular lp → ListedLPBounded lp →
    ∃ answer : Bool, (answer = true ↔ ∃ values, ListedLPFeasible lp values) ∧ check.computes (listedLPWord lp) [answer]

/-- A feasibility decision for the augmented LP compares the threshold with the exact optimum. -/
private theorem objective_floor_comparison_computes (check : PolyMachine) (hCheck : DecidesBoundedListedLPFeasibility check)
    (lp : ListedRationalLP) (hr : ListedLPRectangular lp) (hb : ListedLPBounded lp)
    (t : ℚ) (optimum : List ℚ) (hOptimum : ListedLPOptimal lp optimum) :
    (composePolyMachines listedLPObjectiveFloorEncoder check).computes
      (slackContextWord (ratWord t) (listedLPWord lp)) [decide (t ≤ listedDot lp.1 optimum)] := by
  obtain ⟨answer, hAnswer, hRun⟩ := hCheck (listedLPObjectiveFloor lp t)
    (listed_lp_objective_floor_rectangular lp t hr) (listed_lp_objective_floor_bounded lp t hb)
  have hBit : answer = decide (t ≤ listedDot lp.1 optimum) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, hAnswer, objective_floor_iff_le_optimum lp t optimum hOptimum]
  rw [hBit] at hRun
  exact compose_poly_machines_computes _ _ _ _ _ (listed_lp_objective_floor_encoder_computes lp t) hRun

/-- Two distinct rationals with denominators at most B are separated by at least 1/B². -/
private theorem bounded_denominator_gap (p q : ℚ) (B : ℕ) (hp : p.den ≤ B) (hq : q.den ≤ B) (h : p < q) :
    (1 : ℚ) / (B : ℚ) ^ 2 ≤ q - p := by
  let cross := q.num * (p.den : ℤ) - p.num * (q.den : ℤ)
  have hp0 : (0 : ℚ) < (p.den : ℚ) := by exact_mod_cast p.pos
  have hq0 : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  have hCross : (cross : ℚ) = (q - p) * ((p.den : ℚ) * (q.den : ℚ)) := by
    simp only [cross, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num]
    ring
  have hPositive : (0 : ℚ) < (cross : ℚ) := hCross.symm ▸ mul_pos (sub_pos.mpr h) (mul_pos hp0 hq0)
  have hOne : (1 : ℤ) ≤ cross := by
    have hin : (0 : ℤ) < cross := by exact_mod_cast hPositive
    omega
  have hQOne : (1 : ℚ) ≤ (cross : ℚ) := by exact_mod_cast hOne
  rw [hCross] at hQOne
  have hPosB : (0 : ℚ) < (B : ℚ) := by exact_mod_cast p.pos.trans_le hp
  have hDen : (p.den : ℚ) * (q.den : ℚ) ≤ (B : ℚ) ^ 2 := by
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul hp hq
  exact (div_le_iff₀ (pow_pos hPosB 2)).mpr (hQOne.trans (mul_le_mul_of_nonneg_left hDen (sub_nonneg.mpr h.le)))

private theorem unique_bounded_denominator_in_interval (lo hi : ℚ) (B : ℕ)
    (hWidth : hi - lo < (1 : ℚ) / (B : ℚ) ^ 2) {p q : ℚ}
    (hp : p.den ≤ B) (hq : q.den ≤ B) (hpLo : lo ≤ p) (hpHi : p ≤ hi) (hqLo : lo ≤ q) (hqHi : q ≤ hi) : p = q := by
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have hGap := bounded_denominator_gap p q B hp hq hpq
    linarith
  · rfl
  · have hGap := bounded_denominator_gap q p B hq hp hqp
    linarith

private def objectivePrecision (lp : ListedRationalLP) : ℕ :=
  listedLPPrecision (listedLPWord (listedObjectiveCoordinateLP lp)).length

private theorem listed_lp_exists_bounded_objective (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values) :
    ∃ values, ListedLPOptimal lp values ∧
      (listedDot lp.1 values).den ≤ 2 ^ objectivePrecision lp ∧
      (listedDot lp.1 values).num.natAbs ≤ 2 ^ objectivePrecision lp := by
  let lifted := listedObjectiveCoordinateLP lp
  have hFeasible : ∃ values, ListedLPFeasible lifted values := by
    obtain ⟨start, hStart⟩ := hf
    exact ⟨listedDot lp.1 start :: start, (listed_objective_coordinate_feasible_iff lp _ _).mpr ⟨hStart, rfl⟩⟩
  let hShape := objective_coordinate_lp_rectangular lp hr
  obtain ⟨x, hBest, hDet⟩ :=
    listed_lp_exists_determined_optimum lifted hShape (objective_coordinate_lp_bounded lp hb) hFeasible
  have hWidth : 0 < lifted.1.length := by simp [lifted, listedObjectiveCoordinateLP]
  let first : Fin lifted.1.length := ⟨0, hWidth⟩
  have hBound := listed_lp_determined_fraction_bounds lifted hShape x hDet first
  cases hw : List.ofFn x with
  | nil =>
    have hLen := congrArg List.length hw
    simp only [List.length_ofFn, List.length_nil] at hLen
    exact (Nat.ne_of_gt hWidth hLen).elim
  | cons t xs =>
    have hHead : x first = t := by
      have he := congrArg (fun ys : List ℚ => ys[0]?) hw
      have hOfFn : 0 < (List.ofFn x).length := by simpa only [List.length_ofFn] using hWidth
      rw [List.getElem?_eq_getElem hOfFn, List.getElem_ofFn, List.getElem?_cons_zero] at he
      exact Option.some.inj he
    have hLiftBest : ListedLPOptimal lifted (t :: xs) := hw ▸ hBest
    obtain ⟨hXs, ht⟩ := (listed_objective_coordinate_feasible_iff lp t xs).mp hLiftBest.1
    refine ⟨xs, ⟨hXs, ?_⟩, ?_⟩
    · intro ys hy
      let value := listedDot lp.1 ys
      have hY := (listed_objective_coordinate_feasible_iff lp value ys).mpr ⟨hy, rfl⟩
      have h := hLiftBest.2 (value :: ys) hY
      simpa only [lifted, listed_objective_coordinate_dot, ht, value] using h
    · rw [hHead, ht] at hBound
      exact hBound

private def bisectObjective (atLeast : ℚ → Bool) : ℕ → (ℚ × ℚ) → (ℚ × ℚ)
  | 0, bracket => bracket
  | k + 1, (lo, hi) =>
    let mid := (lo + hi) / 2
    bisectObjective atLeast k (if atLeast mid then (mid, hi) else (lo, mid))

private theorem bisect_objective_bracket (atLeast : ℚ → Bool) (t : ℚ)
    (hTest : ∀ q, atLeast q = true ↔ q ≤ t) (k : ℕ) (lo hi : ℚ) (hLo : lo ≤ t) (hHi : t ≤ hi) :
    let bracket := bisectObjective atLeast k (lo, hi)
    bracket.1 ≤ t ∧ t ≤ bracket.2 ∧ bracket.2 - bracket.1 = (hi - lo) / 2 ^ k := by
  induction k generalizing lo hi with
  | zero => simp [bisectObjective, hLo, hHi]
  | succ k ih =>
    let mid := (lo + hi) / 2
    have hWidth (w : ℚ) (hw : w = (hi - lo) / 2) :
        w / (2 : ℚ) ^ k = (hi - lo) / 2 ^ (k + 1) := by
      rw [hw, div_div, pow_succ, mul_comm (2 : ℚ)]
    change let bracket := bisectObjective atLeast k (if atLeast mid then (mid, hi) else (lo, mid))
      bracket.1 ≤ t ∧ t ≤ bracket.2 ∧ bracket.2 - bracket.1 = (hi - lo) / 2 ^ (k + 1)
    by_cases hMid : atLeast mid = true
    · rw [ite_eq_left hMid]
      obtain ⟨hl, hh, hSize⟩ := ih mid hi ((hTest mid).mp hMid) hHi
      exact ⟨hl, hh, hSize.trans (hWidth (hi - mid) (by dsimp [mid]; ring))⟩
    · rw [ite_eq_right hMid]
      have hUpper : t ≤ mid := le_of_lt (lt_of_not_ge (mt (hTest mid).mpr hMid))
      obtain ⟨hl, hh, hSize⟩ := ih lo mid hLo hUpper
      exact ⟨hl, hh, hSize.trans (hWidth (mid - lo) (by dsimp [mid]; ring))⟩

private theorem rat_abs_le_of_numerator_le (q : ℚ) (B : ℕ) (h : q.num.natAbs ≤ B) : |q| ≤ (B : ℚ) := by
  have hn : (0 : ℚ) ≤ (q.den : ℚ) := Nat.cast_nonneg _
  have hp : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.pos
  calc
    |q| ≤ |q| * (q.den : ℚ) := le_mul_of_one_le_right (abs_nonneg _) hp
    _ = |q * (q.den : ℚ)| := by rw [abs_mul, abs_of_nonneg hn]
    _ = |(q.num : ℚ)| := by rw [Rat.mul_den_eq_num]
    _ = (q.num.natAbs : ℚ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    _ ≤ (B : ℚ) := by exact_mod_cast h

private theorem objective_bisection_precision_width (P : ℕ) :
    ((2 : ℚ) ^ P - -(2 : ℚ) ^ P) / (2 : ℚ) ^ (3 * P + 2) < (1 : ℚ) / ((2 : ℚ) ^ P) ^ 2 := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ = (2 * (2 : ℚ) ^ P) * ((2 : ℚ) ^ P) ^ 2 := by ring
    _ = (2 : ℚ) ^ (P + 1) * (2 : ℚ) ^ (P * 2) := by rw [pow_succ' (2 : ℚ) P, pow_mul (2 : ℚ) P 2]
    _ = (2 : ℚ) ^ (3 * P + 1) := by rw [← pow_add]; congr 1; omega
    _ < _ := pow_lt_pow_right₀ (by decide) (by omega)

/-- A fixed number of objective comparisons isolates the exact optimum value
among rationals satisfying the determinant bound. -/
private theorem exact_objective_in_feasibility_bracket (lp : ListedRationalLP) (hr : ListedLPRectangular lp)
    (hb : ListedLPBounded lp) (hf : ∃ values, ListedLPFeasible lp values)
    (atLeast : ℚ → Bool)
    (hTest : ∀ t, atLeast t = true ↔ ∃ values, ListedLPFeasible (listedLPObjectiveFloor lp t) values) :
    let P := objectivePrecision lp
    let B : ℕ := 2 ^ P
    let bracket := bisectObjective atLeast (3 * P + 2) (-(B : ℚ), (B : ℚ))
    ∃ optimum, ListedLPOptimal lp optimum ∧
      let t := listedDot lp.1 optimum
      t.den ≤ B ∧ bracket.1 ≤ t ∧ t ≤ bracket.2 ∧
        ∀ q : ℚ, q.den ≤ B → bracket.1 ≤ q → q ≤ bracket.2 → q = t := by
  let P := objectivePrecision lp
  let B : ℕ := 2 ^ P
  let bracket := bisectObjective atLeast (3 * P + 2) (-(B : ℚ), (B : ℚ))
  obtain ⟨optimum, hOpt, hDen, hNum⟩ := listed_lp_exists_bounded_objective lp hr hb hf
  let t := listedDot lp.1 optimum
  have hAbs := rat_abs_le_of_numerator_le t B hNum
  obtain ⟨hLo, hHi⟩ := abs_le.mp hAbs
  have hTest' (q : ℚ) : atLeast q = true ↔ q ≤ t :=
    (hTest q).trans (objective_floor_iff_le_optimum lp q optimum hOpt)
  obtain ⟨hLeft, hRight, hSize⟩ := bisect_objective_bracket atLeast t hTest' (3 * P + 2) _ _ hLo hHi
  have hSmall : bracket.2 - bracket.1 < (1 : ℚ) / (B : ℚ) ^ 2 := by
    change (bisectObjective atLeast (3 * P + 2) (-(B : ℚ), (B : ℚ))).2 -
      (bisectObjective atLeast (3 * P + 2) (-(B : ℚ), (B : ℚ))).1 < _
    have hCast : (B : ℚ) = (2 : ℚ) ^ P := by simp only [B, Nat.cast_pow, Nat.cast_ofNat]
    rw [hSize, hCast]
    exact objective_bisection_precision_width P
  refine ⟨optimum, hOpt, hDen, hLeft, hRight, ?_⟩
  intro q hq hqL hqR
  exact unique_bounded_denominator_in_interval bracket.1 bracket.2 B hSmall hq hDen hqL hqR hLeft hRight

private noncomputable def objectiveComparisonBound : Polynomial ℕ :=
  (Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.C 18 * Polynomial.X ^ 2 + Polynomial.C 2).comp
    (polyMachineOutputBound listedObjectiveCoordinateLPEncoder)

private theorem objective_bisection_comparison_bound (lp : ListedRationalLP) (hr : ListedLPRectangular lp) :
    3 * objectivePrecision lp + 2 ≤ objectiveComparisonBound.eval (listedLPWord lp).length := by
  have hLength := poly_machine_output_length listedObjectiveCoordinateLPEncoder (listedLPWord lp)
    (listedLPWord (listedObjectiveCoordinateLP lp)) (listed_objective_coordinate_lp_encoder_computes lp hr)
  let wire := (listedLPWord (listedObjectiveCoordinateLP lp)).length
  let bound := (polyMachineOutputBound listedObjectiveCoordinateLPEncoder).eval (listedLPWord lp).length
  have h₁ : wire ^ 3 ≤ bound ^ 3 := Nat.pow_le_pow_left hLength 3
  have h₂ : wire ^ 2 ≤ bound ^ 2 := Nat.pow_le_pow_left hLength 2
  simp only [objectiveComparisonBound, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, objectivePrecision, listedLPPrecision]
  change 3 * (2 * wire ^ 3 + 6 * wire ^ 2) + 2 ≤ 6 * bound ^ 3 + 18 * bound ^ 2 + 2
  omega

end BoundedWeights.ExactLP
