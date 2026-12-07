module

public import Model
import Solution.Flow.CutAugmentation
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Graph.RobustConnectivity
import Solution.Paths.ResidualLocality
import Solution.Relaxation.IntegralPoints

/-! On a deficient cut, every uninstalled crossing link belongs to the residual set. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

private lemma residual_of_crossing {A : Edges G} {S : Shore G} {e : E G}
    (hd : (G.cut A S).card < 2) (he : e ∈ G.cut G.links S) (hn : e ∉ A) :
    e ∈ G.residual A := by
  obtain ⟨hL,hcross⟩ := (mem_cut_iff G _ _ _).mp he
  apply (mem_residual G).mpr
  refine ⟨⟨hL,hn⟩,fun hrob => ?_⟩
  have h := robust_crossing_cut G hrob hcross
  omega

@[expose] def residualCapacityPoint (x : Point G) (A : Edges G) : Point G := by
  classical
  exact fun e => if e ∈ A then 1 else if e ∈ G.residual A then x e else 0

lemma residualCapacityPoint_box {x : Point G} (hcut : G.cutFeasible x) (A : Edges G) (e : E G) :
    0 ≤ residualCapacityPoint G x A e ∧ residualCapacityPoint G x A e ≤ 1 := by
  classical
  by_cases ha : e ∈ A
  · simp [residualCapacityPoint,ha]
  · by_cases he : e ∈ G.residual A
    · simpa [residualCapacityPoint,ha,he] using cut_box G hcut ((mem_residual G).mp he).1.1
    · simp [residualCapacityPoint,ha,he]

lemma residualCapacityPoint_cut {x : Point G} (hcut : G.cutFeasible x) (A : Edges G) (hA : G.free ⊆ A)
    (S : Shore G) (hS : G.proper S) : 2 ≤ ∑ e ∈ G.cut univ S, residualCapacityPoint G x A e := by
  classical
  let q := residualCapacityPoint G x A
  have hq := residualCapacityPoint_box G hcut A
  by_cases h : 2 ≤ (G.cut A S).card
  · have h' : (2:ℝ) ≤ (G.cut A S).card := by exact_mod_cast h
    apply h'.trans
    calc
      _ = ∑ e ∈ G.cut A S, q e := by
        have hqA : ∀ e ∈ G.cut A S, q e = 1 := fun e he => by
          simp [q,residualCapacityPoint, ((mem_cut_iff G _ _ _).mp he).1]
        rw [sum_congr rfl hqA]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (cut_mono G (subset_univ A) S) fun e _ _ => (hq e).1
  · have hold := (cutFeasible_iff_capacity G x).mp hcut |>.2 S hS
    have hsplit : G.cut univ S = G.cut G.free S ∪ G.cut G.links S := by
      rw [← cut_union]
      congr 1
      ext e
      simp [links]
    have hdisj : Disjoint (G.cut G.free S) (G.cut G.links S) := by
      refine disjoint_left.mpr fun e hf hl => ?_
      have hF := (mem_cut_iff G _ _ _).mp hf |>.1
      have hL := (mem_cut_iff G _ _ _).mp hl |>.1
      exact (mem_sdiff.mp hL).2 hF
    rw [hsplit, sum_union hdisj]
    apply hold.trans
    apply add_le_add
    · have hf : ∀ e ∈ G.cut G.free S, q e = 1 := fun e he => by
        simp [q,residualCapacityPoint, hA ((mem_cut_iff G _ _ _).mp he).1]
      rw [sum_congr rfl hf]
      simp
    · apply sum_le_sum
      intro e he
      by_cases ha : e ∈ A
      · simpa [q,residualCapacityPoint,ha] using (cut_box G hcut ((mem_cut_iff G _ _ _).mp he).1).2
      · have hr := residual_of_crossing G (lt_of_not_ge h) he ha
        simp [residualCapacityPoint,ha,hr]

lemma residualCompletion_projection {x : Point G} (A B : Edges G) (hB : G.feasible B)
    (hpos : ∀ e ∈ B, 0 < residualCapacityPoint G x A e)
    (hprice : (∑ e ∈ B, if e ∈ G.residual A then (G.c e : ℝ) else 0) ≤
      2 * ∑ e, (if e ∈ G.residual A then (G.c e : ℝ) else 0) * residualCapacityPoint G x A e) :
    let H := B ∩ G.residual A
    H ⊆ G.residual A ∧ (G.price H : ℝ) ≤ 2 * G.spend x (G.residual A) ∧ G.feasible (A ∪ H) := by
  classical
  let q := residualCapacityPoint G x A
  let c : Point G := fun e => if e ∈ G.residual A then G.c e else 0
  let H := B ∩ G.residual A
  refine ⟨inter_subset_right,?_,feasible_mono G ?_ hB⟩
  · have hleft : (G.price H : ℝ) = ∑ e ∈ B, c e := by
      simp only [price, Rat.cast_sum, c, ← sum_filter, filter_mem_eq_inter, H]
    have hright : (∑ e, c e * q e) = G.spend x (G.residual A) := by
      simp only [c,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,spend]
      apply sum_congr rfl
      intro e he
      simp [q,residualCapacityPoint,he,((mem_residual G).mp he).1.2]
    rwa [← hleft, hright] at hprice
  · intro e he
    by_cases ha : e ∈ A
    · exact mem_union_left _ ha
    · have hr : e ∈ G.residual A := by
        by_contra hn
        have hp := hpos e he
        simp [residualCapacityPoint,ha,hn] at hp
      exact mem_union_right _ (mem_inter.mpr ⟨he,hr⟩)

/-- Augment any installed set containing the free forest at twice the fractional residual price. -/
theorem exists_residual_completion {x : Point G} (hcut : G.cutFeasible x)
    (r : V G) {A : Edges G} (hA : G.free ⊆ A) :
    ∃ H ⊆ G.residual A, (G.price H : ℝ) ≤ 2 * G.spend x (G.residual A) ∧ G.feasible (A ∪ H) := by
  classical
  let q := residualCapacityPoint G x A
  let c : Point G := fun e => if e ∈ G.residual A then G.c e else 0
  have hc (e : E G) : 0 ≤ c e := by
    have h : (0:ℝ) ≤ G.c e := by exact_mod_cast G.nonneg e
    unfold c
    split <;> first | exact h | exact le_rfl
  obtain ⟨B,hB,hpos,hprice⟩ := exists_supported_cut_augmentation G r q c
    (residualCapacityPoint_box G hcut A) hc (residualCapacityPoint_cut G hcut A hA)
  exact ⟨B ∩ G.residual A,residualCompletion_projection G A B hB hpos hprice⟩

end BoundedWeights
