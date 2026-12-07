module

public import Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Separation.OddCuts

/-! # Threshold search with a minimum separating cut oracle -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

section

variable {V : Type*} [Fintype V] [DecidableEq V]

private def activeAfterContractions (blocks : List (Finset V)) (T : Finset V) : Prop :=
  ∀ B ∈ blocks, Disjoint B T

omit [Fintype V] in
private theorem active_after_contraction {blocks : List (Finset V)} {T : Finset V}
    (h : activeAfterContractions blocks T) (B : Finset V) :
    activeAfterContractions (B :: blocks) (T \ B) := by
  intro C hC
  rcases List.mem_cons.mp hC with rfl | hC
  · exact disjoint_left.mpr fun _ hv hv' => (mem_sdiff.mp hv').2 hv
  · exact (h C hC).mono_right sdiff_subset

private def minimumPairCutOracle (cost : Finset V → ℚ)
    (separate : List (Finset V) → V → V → Finset V) : Prop :=
  ∀ blocks T s t, activeAfterContractions blocks T → s ∈ T → t ∈ T → s ≠ t →
    MinimumPairCut blocks cost s t (separate blocks s t)

/-- Search below a threshold and count minimum separating cut queries.
Each call removes a pair, partitions the active terminals between two
smaller subproblems, or returns a witness. -/
private def findLowOddCut (select : (T : Finset V) → T.Nonempty → {v // v ∈ T})
    (cost : Finset V → ℚ)
    (separate : List (Finset V) → V → V → Finset V) (threshold : ℚ) :
    ℕ → List (Finset V) → Finset V → Option (Finset V) × ℕ
  | 0, _, _ => (none, 0)
  | n + 1, blocks, T =>
    if hT : T.Nonempty then
      let s := (select T hT).val
      if ht : (T.erase s).Nonempty then
        let t := (select (T.erase s) ht).val
        let S := separate blocks s t
        if cost S < threshold then
          if oddCut T S then (some S, 1)
          else
            let left := findLowOddCut select cost separate threshold n (S :: blocks) (T \ S)
            let right := findLowOddCut select cost separate threshold n
              (cutComplement S :: blocks) (T \ cutComplement S)
            (left.1.or right.1, left.2 + right.2 + 1)
        else
          let child := findLowOddCut select cost separate threshold n ({s, t} :: blocks) (T \ {s, t})
          (child.1, child.2 + 1)
      else (none, 0)
    else (none, 0)

private def reportsLowOddCut (blocks : List (Finset V)) (cost : Finset V → ℚ)
    (T : Finset V) (threshold : ℚ) (answer : Option (Finset V)) : Prop :=
  match answer with
  | none => ¬ hasLowOddCut blocks cost T threshold
  | some Y => respectsContractions blocks Y ∧ oddCut T Y ∧ cost Y < threshold

private theorem reports_no_odd_cut_on_empty (blocks : List (Finset V))
    (cost : Finset V → ℚ) (T : Finset V) (threshold : ℚ) (hT : T = ∅) :
    reportsLowOddCut blocks cost T threshold none := by
  rintro ⟨Y, _, hY, _⟩
  simp [hT, oddCut] at hY

private theorem contraction_lifts_low_odd_cut {blocks : List (Finset V)}
    {cost : Finset V → ℚ} {B T Y : Finset V} {threshold : ℚ}
    (hEven : (T ∩ B).card % 2 = 0)
    (h : reportsLowOddCut (B :: blocks) cost (T \ B) threshold (some Y)) :
    reportsLowOddCut blocks cost T threshold (some Y) := by
  obtain ⟨hY, hOdd, hcost⟩ := h
  have h := (respectsContractions_cons blocks B Y).mp hY
  exact ⟨h.2, (odd_cut_of_contraction hEven h.1).mp hOdd, hcost⟩

private theorem even_contraction_card {T B : Finset V} (hT : T.card % 2 = 0)
    (hB : (T ∩ B).card % 2 = 0) :
    (T \ B).card + (T ∩ B).card = T.card ∧ (T \ B).card % 2 = 0 := by
  have hset : T ∩ cutComplement B = T \ B := by
    ext v
    simp [mem_cutComplement]
  have h := cut_card_partition T B
  rw [hset] at h
  omega

private theorem reports_low_odd_cut_split {blocks : List (Finset V)} {cost : Finset V → ℚ}
    {S T : Finset V} {threshold : ℚ} {left right : Option (Finset V)}
    (hEven : (T ∩ S).card % 2 = 0) (hEvenCompl : (T ∩ cutComplement S).card % 2 = 0)
    (hsplit : hasLowOddCut blocks cost T threshold ↔
      hasLowOddCut (S :: blocks) cost (T \ S) threshold ∨
      hasLowOddCut (cutComplement S :: blocks) cost (T \ cutComplement S) threshold)
    (hl : reportsLowOddCut (S :: blocks) cost (T \ S) threshold left)
    (hr : reportsLowOddCut (cutComplement S :: blocks) cost (T \ cutComplement S) threshold right) :
    reportsLowOddCut blocks cost T threshold (left.or right) := by
  cases left with
  | some Y => exact contraction_lifts_low_odd_cut hEven hl
  | none =>
    cases right with
    | some Y => exact contraction_lifts_low_odd_cut hEvenCompl hr
    | none =>
      intro h
      exact (hsplit.mp h).elim hl hr

private theorem reports_low_odd_cut_contract {blocks : List (Finset V)}
    {cost : Finset V → ℚ} {B T : Finset V} {threshold : ℚ} {answer : Option (Finset V)}
    (hEven : (T ∩ B).card % 2 = 0)
    (hcontract : hasLowOddCut blocks cost T threshold ↔
      hasLowOddCut (B :: blocks) cost (T \ B) threshold)
    (h : reportsLowOddCut (B :: blocks) cost (T \ B) threshold answer) :
    reportsLowOddCut blocks cost T threshold answer := by
  cases answer with
  | some Y => exact contraction_lifts_low_odd_cut hEven h
  | none => exact fun hOdd => h (hcontract.mp hOdd)

private theorem find_low_odd_cut_correct (select : (T : Finset V) → T.Nonempty → {v // v ∈ T})
    (cost : Finset V → ℚ)
    (separate : List (Finset V) → V → V → Finset V) (threshold : ℚ)
    (hsym : cutCostSymmetric cost) (hsub : cutCostSubmodular cost)
    (hOracle : minimumPairCutOracle cost separate) (n : ℕ)
    (blocks : List (Finset V)) (T : Finset V)
    (hActive : activeAfterContractions blocks T) (hEven : T.card % 2 = 0) (hFuel : T.card ≤ n) :
    let answer := findLowOddCut select cost separate threshold n blocks T
    reportsLowOddCut blocks cost T threshold answer.1 ∧ answer.2 ≤ T.card - 1 := by
  induction n generalizing blocks T with
  | zero =>
    exact ⟨reports_no_odd_cut_on_empty blocks cost T threshold (card_eq_zero.mp (by omega)),
      Nat.zero_le _⟩
  | succ n ih =>
    dsimp only [findLowOddCut]
    split
    · rename_i hT
      let s := (select T hT).val
      have hs : s ∈ T := (select T hT).property
      have hErase : (T.erase s).card = T.card - 1 := card_erase_of_mem hs
      have hPos := card_pos.mpr hT
      have ht : (T.erase s).Nonempty := card_pos.mp (by omega)
      rw [dite_eq_left ht]
      let t := (select (T.erase s) ht).val
      have htMem : t ∈ T.erase s := (select (T.erase s) ht).property
      obtain ⟨hts, htT⟩ := mem_erase.mp htMem
      let S := separate blocks s t
      have hS := hOracle blocks T s t hActive hs htT hts.symm
      change let answer :=
        if cost S < threshold then
          if oddCut T S then (some S, 1)
          else
            let left := findLowOddCut select cost separate threshold n (S :: blocks) (T \ S)
            let right := findLowOddCut select cost separate threshold n
              (cutComplement S :: blocks) (T \ cutComplement S)
            (left.1.or right.1, left.2 + right.2 + 1)
        else
          let child := findLowOddCut select cost separate threshold n ({s, t} :: blocks) (T \ {s, t})
          (child.1, child.2 + 1)
      reportsLowOddCut blocks cost T threshold answer.1 ∧ answer.2 ≤ T.card - 1
      by_cases hcost : cost S < threshold
      · simp only [ite_eq_left hcost]
        by_cases hOdd : oddCut T S
        · simpa only [ite_eq_left hOdd] using
            (show reportsLowOddCut blocks cost T threshold (some S) ∧ 1 ≤ T.card - 1 from
              ⟨⟨hS.respects, hOdd, hcost⟩, by omega⟩)
        · have hEvenS : (T ∩ S).card % 2 = 0 := by
            unfold oddCut at hOdd
            omega
          have hPartition := cut_card_partition T S
          have hEvenCompl : (T ∩ cutComplement S).card % 2 = 0 := by omega
          obtain ⟨hLeft, hLeftEven⟩ := even_contraction_card hEven hEvenS
          obtain ⟨hRight, hRightEven⟩ := even_contraction_card hEven hEvenCompl
          have hInside : 0 < (T ∩ S).card := card_pos.mpr ⟨s, mem_inter.mpr ⟨hs, hS.source_mem⟩⟩
          have hOutside : 0 < (T ∩ cutComplement S).card := card_pos.mpr
            ⟨t, mem_inter.mpr ⟨htT, mem_cutComplement.mpr hS.sink_notMem⟩⟩
          obtain ⟨hl, hlCount⟩ := ih (S :: blocks) (T \ S) (active_after_contraction hActive S)
            hLeftEven (by omega)
          obtain ⟨hr, hrCount⟩ := ih (cutComplement S :: blocks) (T \ cutComplement S)
            (active_after_contraction hActive (cutComplement S)) hRightEven (by omega)
          simp only [ite_eq_right hOdd]
          refine ⟨reports_low_odd_cut_split hEvenS hEvenCompl
            (low_odd_cut_split hsym hsub hS hEven hEvenS) hl hr, ?_⟩
          omega
      · have hPair : (T ∩ {s, t}).card = 2 := by
          rw [inter_eq_right.mpr (show {s, t} ⊆ T by simp [insert_subset_iff, hs, htT])]
          simp [hts.symm]
        have hPairEven : (T ∩ {s, t}).card % 2 = 0 := by simp [hPair]
        obtain ⟨hChild, hChildEven⟩ := even_contraction_card hEven hPairEven
        obtain ⟨hc, hcCount⟩ := ih ({s, t} :: blocks) (T \ {s, t})
          (active_after_contraction hActive {s, t}) hChildEven (by omega)
        simp only [ite_eq_right hcost]
        refine ⟨reports_low_odd_cut_contract hPairEven
          (low_odd_cut_contract_pair hsym hS hs htT (le_of_not_gt hcost)) hc, ?_⟩
        omega
    · rename_i hT
      exact ⟨reports_no_odd_cut_on_empty blocks cost T threshold (not_nonempty_iff_eq_empty.mp hT),
        Nat.zero_le _⟩

end

end BoundedWeights.ExactLP
