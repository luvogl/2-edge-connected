module

public import Solution.Graph.ComponentRefinement
import Solution.Graph.Connectivity
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic

/-! A price band coarsens the component partition. Its children
partition the new component, and labels in the band leave the suffix. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

lemma qGrid_gt_one : (1 : ℚ) < qGrid := by norm_num [qGrid]

namespace Graph
namespace Grid

theorem top_succ (p : Grid) (i : ℕ) : p.top (i+1) = p.top i * qGrid := by
  have hq : qGrid ≠ 0 := (zero_lt_one.trans qGrid_gt_one).ne'
  unfold top
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc, zpow_add₀ hq, zpow_one, mul_assoc]

theorem top_pos (p : Grid) (hphase : 1 ≤ p.phase) (i : ℕ) : 0 < p.top i :=
  mul_pos (zero_lt_one.trans_le hphase) (zpow_pos (zero_lt_one.trans qGrid_gt_one) _)

end Grid

variable (G : Graph)

theorem cut_crossing_inter (A P : Edges G) (B : Finset (Shore G))
    (hB : B ⊆ G.components A) :
    G.cut (G.crossingLabels A ∩ P) (B.biUnion id) = G.cut P (B.biUnion id) := by
  rw [cut_inter, G.cut_crossingLabels A B hB, ← cut_inter, univ_inter]

theorem sum_component_cuts (A P : Edges G) (B : Finset (Shore G))
    (hB : B ⊆ G.components A) (x : Point G) :
    (∑ C ∈ B, G.mass x (G.cut P C)) =
    2 * G.mass x (G.internal (G.crossingLabels A ∩ P) (B.biUnion id)) +
        G.mass x (G.cut P (B.biUnion id)) := by
  let L := G.crossingLabels A ∩ P
  have hends : ∀ e ∈ L, ∃ v ∈ G.components A, ∃ w ∈ G.components A, v ≠ w ∧
      (G.ends e).1 ∈ v ∧ (G.ends e).2 ∈ w :=
    fun e he => G.crossingLabels_ends A e (mem_inter.mp he).1
  have h := G.sum_cut_blocks (G.components A) L (G.components_disjoint A) hends B hB x
  rw [G.cut_crossing_inter A P B hB] at h
  convert h using 1
  apply sum_congr rfl
  intro C hC
  unfold L
  rw [cut_inter, G.cut_crossingLabels_component A C (hB hC), ← cut_inter, univ_inter]

theorem internal_component_partition (A P : Edges G) :
    (G.components A).biUnion (G.internal P) = P \ G.crossingLabels A := by
  ext e
  constructor
  · intro he
    obtain ⟨C,hC,he⟩ := mem_biUnion.mp he
    obtain ⟨u,rfl⟩ := (mem_components_iff G A C).mp hC
    obtain ⟨heP,hleft,hright⟩ := mem_filter.mp he
    exact mem_sdiff.mpr ⟨heP, fun h => (G.mem_crossingLabels A e).mp h
      (joined_trans G (joined_symm G ((mem_component_iff G A _ _).mp hleft))
        ((mem_component_iff G A _ _).mp hright))⟩
  · intro he
    obtain ⟨heP,hn⟩ := mem_sdiff.mp he
    have hj : G.joined A (G.ends e).1 (G.ends e).2 := by
      by_contra h
      exact hn ((G.mem_crossingLabels A e).mpr h)
    let u := (G.ends e).1
    refine mem_biUnion.mpr ⟨G.component A u, (mem_components_iff G A _).mpr ⟨u,rfl⟩, ?_⟩
    exact mem_filter.mpr ⟨heP, (mem_component_iff G A _ _).mpr (joined_refl G A u),
      (mem_component_iff G A _ _).mpr hj⟩

theorem sum_internal_components (A P : Edges G) (x : Point G) :
    (∑ C ∈ G.components A, G.mass x (G.internal P C)) =
      G.mass x (P \ G.crossingLabels A) := by
  have hd : (↑(G.components A) : Set (Shore G)).PairwiseDisjoint (G.internal P) := by
    intro C hC D hD hne
    apply disjoint_left.mpr
    intro e he hf
    exact (disjoint_left.mp (G.components_disjoint A C hC D hD hne))
      (mem_filter.mp he).2.1 (mem_filter.mp hf).2.1
  rw [← G.internal_component_partition A P]
  exact (sum_biUnion hd).symm

namespace Climb

variable {G : Graph} (a : Climb G)

theorem rest_succ_eq (i : ℕ) :
    a.rest (i+1) = univ.filter (fun e => a.p.top i < a.d e) := by
  ext e
  have hq : qGrid ≠ 0 := (zero_lt_one.trans qGrid_gt_one).ne'
  simp only [rest,pending,Grid.top_succ,mul_div_cancel_right₀ _ hq]

theorem rest_succ_subset (ha : a.valid) (i : ℕ) : a.rest (i+1) ⊆ a.rest i := by
  rw [a.rest_succ_eq]
  intro e he
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have hle : a.p.top i / qGrid ≤ a.p.top i :=
    div_le_self (a.p.top_pos ha.2.2.1.1 i).le qGrid_gt_one.le
  exact hle.trans_lt (mem_filter.mp he).2

theorem band_eq_rest_diff (a : Climb G) (i : ℕ) :
    a.now i = a.rest i \ a.rest (i+1) := by
  ext e
  rw [a.rest_succ_eq]
  simp [now,band,rest,pending,not_lt]

theorem kids_biUnion (ha : a.valid) (i : ℕ) (C : Shore G) (hC : C ∈ a.parts (i+1)) :
    (a.kids i C).biUnion id = C :=
  G.subcomponents_cover (sdiff_subset_sdiff_right univ (a.rest_succ_subset ha i)) hC

end Climb
end Graph
end WeightedECSS
