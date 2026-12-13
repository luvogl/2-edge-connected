module

public import Solution.Ascending.LargeCertificates
public import Solution.Ascending.ResetHistory
import Solution.Parameters
import Solution.Ascending.SmallCertificates
import Mathlib.Tactic

/-! Before the optional reset, the previous band's certificates already
bound the number of working leaves by the remaining fractional mass. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem history_post_invariant {t : Trace G} {i : ℕ} (ha : a.valid) (hi : i < a.p.count)
    (h : a.history t (i+1)) :
    a.invariant (i+1) (t.bought (i+1)) (age t i + 1) (t.flags (i+1)) := by
  obtain ⟨hr,hp,hinv,_,hs⟩ := h.2.2.2 i (Nat.lt_succ_self _)
  intro C hC S hex hc
  have hcert : a.invariantAt (i+1) (t.bought (i+1)) C (age t i + 1)
      (C ∈ t.flags (i+1)) (a.postPenalty t i) := by
    by_cases hlarge : a.large i C
    · exact (Climb.large_step_certificates G a t i ha hi (a.history_prefix h (Nat.le_succ _))
        hr hp hinv hs C hlarge).1
    · exact Climb.small_step_certificates G a t i ha h.1 hp hinv hs C hC
        (le_of_not_gt (fun h => hlarge ⟨hC,h⟩))
  obtain ⟨P,_,hP⟩ := hcert S hex hc
  exact ⟨P,trivial,hP⟩

private theorem age_add_one_le {t : Trace G} (hr : t.residue < periodB) (i : ℕ) :
    age t i + 1 ≤ periodB := by
  unfold age
  split
  · omega
  · exact Nat.succ_le_iff.mpr (Nat.mod_lt _ (Nat.zero_lt_of_lt hr))

theorem history_leaves_count {t : Trace G} {i : ℕ} (ha : a.valid) (hi : i < a.p.count)
    (h : a.history t (i+1)) :
    (((a.parts (i+1)).biUnion (a.leaves (i+1) (t.bought (i+1)))).card : ℝ) ≤
      3 * G.mass a.x (a.rest (i+1)) := by
  let A := t.bought (i+1)
  let W := (a.parts (i+1)).biUnion (a.leaves (i+1) A)
  let R := a.rest (i+1)
  let F := A \ G.exposedBridges a.x A (a.reserve (i+1) A)
  have hp := a.history_bought_prefixOK ha h
  have hinv := a.history_post_invariant ha hi h
  have hblock : W ⊆ G.components F := by
    intro B hB
    obtain ⟨v,hv,hBv⟩ := mem_biUnion.mp hB
    exact (mem_filter.mp (mem_filter.mp hBv).1).1
  have hleast : (1-penaltyBound periodB True) * (W.card : ℝ) ≤ ∑ B ∈ W, G.mass a.x (G.cut R B) := by
    rw [show (1-penaltyBound periodB True) * (W.card : ℝ) = ∑ _ ∈ W, (1-penaltyBound periodB True) by
      simp only [sum_const,nsmul_eq_mul,mul_comm]]
    apply sum_le_sum
    intro B hB
    obtain ⟨v,hv,hBv⟩ := mem_biUnion.mp hB
    exact a.leaf_unprocessed_bound ha hp (age_add_one_le h.1 i) hinv hv hBv
  have hx (e : E G) := (ha.1.2.2.2.1.1.1 e).1
  let U := W.biUnion id
  let L := G.internal (G.crossingLabels F ∩ R) U
  let Q := G.cut R U
  have hcover := G.sum_component_cuts F R W hblock a.x
  change (∑ B ∈ W, G.mass a.x (G.cut R B)) = 2*G.mass a.x L + G.mass a.x Q at hcover
  have hD : Disjoint L Q := disjoint_left.mpr (fun e he hq =>
    ((G.mem_cut_iff _ _ _).mp hq).2 (iff_of_true (mem_filter.mp he).2.1 (mem_filter.mp he).2.2))
  have hsub : L ∪ Q ⊆ R := union_subset ((filter_subset _ _).trans inter_subset_right) (filter_subset _ _)
  have hmass : G.mass a.x L + G.mass a.x Q ≤ G.mass a.x R := by
    unfold mass
    rw [← sum_union hD]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx e)
  have hQ : 0 ≤ G.mass a.x Q := G.mass_nonneg hx _
  have hconst : (2/3 : ℝ) ≤ 1 - penaltyBound periodB True := by
    linarith only [maximal_penalty_small]
  have hprod := mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg (α := ℝ) W.card)
  change (W.card : ℝ) ≤ 3 * G.mass a.x R
  linarith only [hleast,hcover,hmass,hQ,hprod]

end WeightedECSS.Graph.Climb
