module

public import Solution.Optimization.ExactLP.Imports

/-! # Odd cuts of a symmetric submodular function

The separation search uses the two contraction cases of Rizzi's minimum
T-cut algorithm (https://doi.org/10.1016/S0166-218X(03)00182-3).
Each contracted set must lie entirely on one side of every admissible cut.
-/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

section

variable {V : Type*} [Fintype V] [DecidableEq V]

private def cutComplement (Y : Finset V) : Finset V := univ \ Y

private theorem mem_cutComplement {v : V} {Y : Finset V} :
    v ∈ cutComplement Y ↔ v ∉ Y := by
  simp [cutComplement]

private theorem cutComplement_involutive (Y : Finset V) :
    cutComplement (cutComplement Y) = Y := by
  ext v
  simp [mem_cutComplement]

private def respectsContractions (blocks : List (Finset V)) (Y : Finset V) : Prop :=
  ∀ B ∈ blocks, B ⊆ Y ∨ B ⊆ cutComplement Y

private theorem respectsContractions_cons (blocks : List (Finset V)) (B Y : Finset V) :
    respectsContractions (B :: blocks) Y ↔
      (B ⊆ Y ∨ B ⊆ cutComplement Y) ∧ respectsContractions blocks Y := by
  constructor
  · intro h
    exact ⟨h B (by simp), fun C hC => h C (by simp [hC])⟩
  · rintro ⟨hB, h⟩ C hC
    rcases List.mem_cons.mp hC with rfl | hC
    · exact hB
    · exact h C hC

private theorem respectsContractions_complement {blocks : List (Finset V)} {Y : Finset V}
    (h : respectsContractions blocks Y) : respectsContractions blocks (cutComplement Y) := by
  intro B hB
  simpa only [cutComplement_involutive] using (h B hB).symm

private theorem respectsContractions_inter {blocks : List (Finset V)} {Y Z : Finset V}
    (hY : respectsContractions blocks Y) (hZ : respectsContractions blocks Z) :
    respectsContractions blocks (Y ∩ Z) := by
  intro B hB
  rcases hY B hB with hBY | hBY
  · rcases hZ B hB with hBZ | hBZ
    · exact Or.inl (subset_inter hBY hBZ)
    · exact Or.inr fun _ hv => mem_cutComplement.mpr fun hin =>
        mem_cutComplement.mp (hBZ hv) (mem_inter.mp hin).2
  · exact Or.inr fun _ hv => mem_cutComplement.mpr fun hin =>
      mem_cutComplement.mp (hBY hv) (mem_inter.mp hin).1

private theorem respectsContractions_union {blocks : List (Finset V)} {Y Z : Finset V}
    (hY : respectsContractions blocks Y) (hZ : respectsContractions blocks Z) :
    respectsContractions blocks (Y ∪ Z) := by
  have h := respectsContractions_complement <|
    respectsContractions_inter (respectsContractions_complement hY)
      (respectsContractions_complement hZ)
  have heq : cutComplement (cutComplement Y ∩ cutComplement Z) = Y ∪ Z := by
    ext v
    simp only [mem_cutComplement, mem_inter, mem_union]
    by_cases hv : v ∈ Y <;> simp [hv]
  exact heq ▸ h

private def oddCut (T Y : Finset V) : Prop := (T ∩ Y).card % 2 = 1

private instance (T Y : Finset V) : Decidable (oddCut T Y) :=
  inferInstanceAs (Decidable ((T ∩ Y).card % 2 = 1))

private theorem cut_card_partition (T Y : Finset V) :
    (T ∩ Y).card + (T ∩ cutComplement Y).card = T.card := by
  have heq : T \ (T ∩ Y) = T ∩ cutComplement Y := by
    ext v
    simp [mem_cutComplement]
  rw [← heq, Nat.add_comm]
  exact card_sdiff_add_card_eq_card inter_subset_left

private theorem odd_cut_complement_iff {T Y : Finset V} (hT : T.card % 2 = 0) :
    oddCut T (cutComplement Y) ↔ oddCut T Y := by
  unfold oddCut
  have hcard := cut_card_partition T Y
  omega

private theorem odd_cut_of_contraction {T Y B : Finset V}
    (hB : (T ∩ B).card % 2 = 0) (hY : B ⊆ Y ∨ B ⊆ cutComplement Y) :
    oddCut (T \ B) Y ↔ oddCut T Y := by
  have hcard := cut_card_partition (T ∩ Y) B
  have houtside : (T ∩ Y) ∩ cutComplement B = (T \ B) ∩ Y := by
    ext v
    simp [mem_cutComplement, and_comm, and_left_comm]
  have hinside : ((T ∩ Y) ∩ B).card % 2 = 0 := by
    rcases hY with hin | hout
    · have h : (T ∩ Y) ∩ B = T ∩ B := by
        ext v
        simp only [mem_inter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hin h.2⟩, h.2⟩⟩
      rwa [h]
    · have h : (T ∩ Y) ∩ B = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        exact mem_cutComplement.mp (hout (mem_inter.mp hv).2) (mem_inter.mp (mem_inter.mp hv).1).2
      simp [h]
  unfold oddCut
  rw [houtside] at hcard
  omega

private def cutCostSymmetric (cost : Finset V → ℚ) : Prop :=
  ∀ Y, cost (cutComplement Y) = cost Y

private def cutCostSubmodular (cost : Finset V → ℚ) : Prop :=
  ∀ Y Z, cost (Y ∩ Z) + cost (Y ∪ Z) ≤ cost Y + cost Z

private structure MinimumPairCut (blocks : List (Finset V)) (cost : Finset V → ℚ)
    (s t : V) (Y : Finset V) : Prop where
  respects : respectsContractions blocks Y
  source_mem : s ∈ Y
  sink_notMem : t ∉ Y
  min_cost : ∀ Z, respectsContractions blocks Z → s ∈ Z → t ∉ Z → cost Y ≤ cost Z

private theorem MinimumPairCut.complement {blocks : List (Finset V)} {cost : Finset V → ℚ}
    {s t : V} {Y : Finset V} (h : MinimumPairCut blocks cost s t Y)
    (hsym : cutCostSymmetric cost) : MinimumPairCut blocks cost t s (cutComplement Y) := by
  refine ⟨respectsContractions_complement h.respects, mem_cutComplement.mpr h.sink_notMem,
    fun hs => mem_cutComplement.mp hs h.source_mem, ?_⟩
  intro Z hZ ht hs
  rw [hsym Y]
  exact (h.min_cost (cutComplement Z) (respectsContractions_complement hZ)
    (mem_cutComplement.mpr hs) (fun ht' => mem_cutComplement.mp ht' ht)).trans_eq (hsym Z)

private theorem cut_partition_has_odd_side {T Y R : Finset V} (hY : oddCut T Y) :
    oddCut T (R ∩ Y) ∨ oddCut T (cutComplement R ∩ Y) := by
  have h := cut_card_partition (T ∩ Y) R
  rw [inter_right_comm T Y R, inter_assoc T R Y,
    inter_right_comm T Y (cutComplement R), inter_assoc T (cutComplement R) Y] at h
  unfold oddCut at *
  omega

/-- Keep the odd part inside an even side of a cheapest separating cut.
Orient the original shore to omit the separating terminal on the opposite
side, so submodularity can charge the union to the cheapest cut. -/
private theorem odd_cut_uncross_in_side {blocks : List (Finset V)} {cost : Finset V → ℚ}
    (hsym : cutCostSymmetric cost) (hsub : cutCostSubmodular cost)
    {s t : V} {R T Y : Finset V} (hR : MinimumPairCut blocks cost s t R)
    (hEven : (T ∩ R).card % 2 = 0) (hY : respectsContractions blocks Y)
    (hOdd : oddCut T (R ∩ Y)) :
    ∃ Z ⊆ R, respectsContractions blocks Z ∧ oddCut T Z ∧ cost Z ≤ cost Y := by
  have finish (W : Finset V) (hW : respectsContractions blocks W) (ht : t ∉ W)
      (hwOdd : oddCut T (R ∩ W)) (hcost : cost W = cost Y) :
      ∃ Z ⊆ R, respectsContractions blocks Z ∧ oddCut T Z ∧ cost Z ≤ cost Y := by
    refine ⟨R ∩ W, inter_subset_left, respectsContractions_inter hR.respects hW, hwOdd, ?_⟩
    have hmin := hR.min_cost (R ∪ W) (respectsContractions_union hR.respects hW)
      (mem_union_left _ hR.source_mem) (fun h => (mem_union.mp h).elim hR.sink_notMem ht)
    have h := hsub R W
    linarith only [hmin, h, hcost]
  by_cases ht : t ∈ Y
  · apply finish (cutComplement Y) (respectsContractions_complement hY)
      (fun h => mem_cutComplement.mp h ht) _ (hsym Y)
    rw [oddCut, ← inter_assoc]
    apply (odd_cut_complement_iff (Y := Y) hEven).mpr
    simpa only [oddCut, inter_assoc] using hOdd
  · exact finish Y hY ht hOdd rfl

private def hasLowOddCut (blocks : List (Finset V)) (cost : Finset V → ℚ)
    (T : Finset V) (threshold : ℚ) : Prop :=
  ∃ Y, respectsContractions blocks Y ∧ oddCut T Y ∧ cost Y < threshold

/-- An even minimum separating shore splits the odd-cut question into two
contractions, each retaining the terminals outside the contracted shore. -/
private theorem low_odd_cut_split {blocks : List (Finset V)} {cost : Finset V → ℚ}
    (hsym : cutCostSymmetric cost) (hsub : cutCostSubmodular cost)
    {s t : V} {S T : Finset V} {threshold : ℚ} (hS : MinimumPairCut blocks cost s t S)
    (hT : T.card % 2 = 0) (hEven : (T ∩ S).card % 2 = 0) :
    hasLowOddCut blocks cost T threshold ↔
      hasLowOddCut (S :: blocks) cost (T \ S) threshold ∨
      hasLowOddCut (cutComplement S :: blocks) cost (T \ cutComplement S) threshold := by
  have hEvenCompl : (T ∩ cutComplement S).card % 2 = 0 := by
    have h := cut_card_partition T S
    omega
  have contract (B Y : Finset V) (hB : (T ∩ B).card % 2 = 0)
      (hY : respectsContractions blocks Y) (hBY : B ⊆ cutComplement Y)
      (hOdd : oddCut T Y) (hcost : cost Y < threshold) :
      hasLowOddCut (B :: blocks) cost (T \ B) threshold :=
    ⟨Y, (respectsContractions_cons blocks B Y).mpr ⟨Or.inr hBY, hY⟩,
      (odd_cut_of_contraction hB (Or.inr hBY)).mpr hOdd, hcost⟩
  have liftCut (B : Finset V) (hB : (T ∩ B).card % 2 = 0) :
      hasLowOddCut (B :: blocks) cost (T \ B) threshold → hasLowOddCut blocks cost T threshold := by
    rintro ⟨Y, hY, hOdd, hcost⟩
    have h := (respectsContractions_cons blocks B Y).mp hY
    exact ⟨Y, h.2, (odd_cut_of_contraction hB h.1).mp hOdd, hcost⟩
  constructor
  · rintro ⟨Y, hY, hOdd, hcost⟩
    rcases cut_partition_has_odd_side hOdd (R := S) with inside | outside
    · obtain ⟨Z, hZ, hRespects, hOddZ, hcostZ⟩ :=
        odd_cut_uncross_in_side hsym hsub hS hEven hY inside
      exact Or.inr (contract (cutComplement S) Z hEvenCompl hRespects
        (fun _ hv => mem_cutComplement.mpr fun hz => mem_cutComplement.mp hv (hZ hz))
        hOddZ (hcostZ.trans_lt hcost))
    · obtain ⟨Z, hZ, hRespects, hOddZ, hcostZ⟩ :=
        odd_cut_uncross_in_side hsym hsub (hS.complement hsym) hEvenCompl hY outside
      exact Or.inl (contract S Z hEven hRespects
        (fun _ hv => mem_cutComplement.mpr fun hz => mem_cutComplement.mp (hZ hz) hv)
        hOddZ (hcostZ.trans_lt hcost))
  · exact fun h => h.elim (liftCut S hEven) (liftCut (cutComplement S) hEvenCompl)

/-- If the cheapest separating shore misses the threshold, any witness
places the two terminals together, so they can be contracted and removed. -/
private theorem low_odd_cut_contract_pair {blocks : List (Finset V)} {cost : Finset V → ℚ}
    (hsym : cutCostSymmetric cost) {s t : V} {S T : Finset V} {threshold : ℚ}
    (hS : MinimumPairCut blocks cost s t S) (hs : s ∈ T) (ht : t ∈ T)
    (hcost : threshold ≤ cost S) :
    hasLowOddCut blocks cost T threshold ↔
      hasLowOddCut ({s, t} :: blocks) cost (T \ {s, t}) threshold := by
  have hne : s ≠ t := fun h => hS.sink_notMem (h ▸ hS.source_mem)
  have hEven : (T ∩ {s, t}).card % 2 = 0 := by
    rw [inter_eq_right.mpr (show {s, t} ⊆ T by simp [insert_subset_iff, hs, ht])]
    simp [hne]
  constructor
  · rintro ⟨Y, hY, hOdd, hcostY⟩
    have hpair : {s, t} ⊆ Y ∨ {s, t} ⊆ cutComplement Y := by
      by_cases hsY : s ∈ Y <;> by_cases htY : t ∈ Y
      · exact Or.inl (by simp [insert_subset_iff, hsY, htY])
      · exact False.elim ((not_lt_of_ge (hcost.trans (hS.min_cost Y hY hsY htY))) hcostY)
      · have hc := (hS.complement hsym).min_cost Y hY htY hsY
        rw [hsym S] at hc
        exact False.elim ((not_lt_of_ge (hcost.trans hc)) hcostY)
      · exact Or.inr (by simp [insert_subset_iff, mem_cutComplement, hsY, htY])
    exact ⟨Y, (respectsContractions_cons blocks {s, t} Y).mpr ⟨hpair, hY⟩,
      (odd_cut_of_contraction hEven hpair).mpr hOdd, hcostY⟩
  · rintro ⟨Y, hY, hOdd, hcostY⟩
    have h := (respectsContractions_cons blocks {s, t} Y).mp hY
    exact ⟨Y, h.2, (odd_cut_of_contraction hEven h.1).mp hOdd, hcostY⟩

end

end BoundedWeights.ExactLP
