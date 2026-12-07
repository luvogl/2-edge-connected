module

public import Solution.Optimization.ExactLP.TerminalCover.Decomposition
public import Solution.Optimization.ExactLP.TerminalCover.MatchingRelabel
import all Solution.Optimization.ExactLP.Foundation
import all Solution.Optimization.ExactLP.LeafPreprocessing
import all Solution.Optimization.ExactLP.TerminalCover.Decomposition
import all Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingRelabel
import all Solution.Optimization.ExactLP.TerminalCover.Rows
import Solution.Optimization.ExactLP.Imports

/-! # The ordered matching graph for a terminal-cover guide -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

noncomputable section

private def terminalMatchingCapacity (G : Instance) (v : Fin G.n) : ℕ :=
  (G.cutLinks {v}).card - G.terminalDemand v

private theorem terminal_matching_capacity_le (G : Instance) (v : Fin G.n) : terminalMatchingCapacity G v ≤ G.m :=
  (Nat.sub_le _ _).trans (by simpa using card_le_univ (G.cutLinks {v}))

private theorem terminal_demand_le_link_count (G : Instance) (x : Point G) (hx : G.BaseFeasible x) (v : Fin G.n) :
    G.terminalDemand v ≤ (G.cutLinks {v}).card := by
  have hSum : (∑ e ∈ G.cutLinks {v}, x e) ≤ ((G.cutLinks {v}).card : ℚ) := by
    have h := sum_le_sum (s := G.cutLinks {v}) (fun e _ => (base_boxes_over G x hx e).2)
    simpa only [sum_const, nsmul_eq_mul, mul_one] using h
  exact_mod_cast (terminalDemand_le_sum_over G x hx v).trans hSum

private theorem terminal_matching_link_count_positive (G : Instance) (x : Point G) (hx : G.BaseFeasible x) : 0 < G.m := by
  by_contra! hm
  let v : Fin G.n := ⟨0, by have := G.two_vertices; omega⟩
  let C := freeComponent G v
  have hC : C ∈ G.components := mem_image.mpr ⟨v, mem_univ _, rfl⟩
  have h := component_demand_at_least_two G C hC
  have hEmpty (a : Fin G.n) : G.terminalDemand a = 0 := by
    have hD := terminal_demand_le_link_count G x hx a
    have hAll : (G.cutLinks {a}).card ≤ G.m := by simpa using card_le_univ (G.cutLinks {a})
    omega
  simp only [hEmpty, sum_const_zero] at h
  omega

private theorem terminal_guide_capacity_feasible (G : Instance) (x : Point G) (hx : G.HalfFeasible x) :
    CapacityMatchingFeasible G.link (terminalMatchingCapacity G) (fun e => 1 - x e) := by
  have hBase := half_base_over G x hx
  have hBlossom := terminal_cover_blossom_over G x hx
  refine ⟨fun e => ?_, fun v => ?_, fun U D hD => ?_⟩
  · exact ⟨sub_nonneg.mpr (base_boxes_over G x hBase e).2, sub_le_self _ (base_boxes_over G x hBase e).1⟩
  · rw [matchingCut_link]
    exact hBlossom.1 v
  · rw [matchingInternal_link]
    exact hBlossom.2 U D (matchingCut_link G U ▸ hD)

private abbrev TerminalMatchingBaseVertex (G : Instance) := CapacityMatchingVertex (Fin G.m) (terminalMatchingCapacity G)

private abbrev TerminalMatchingBaseLabel (G : Instance) := CapacityMatchingLabel G.link (terminalMatchingCapacity G)

private abbrev TerminalMatchingVertex (G : Instance) := TerminalMatchingBaseVertex G ⊕ TerminalMatchingBaseVertex G

private abbrev TerminalMatchingLabel (G : Instance) := (TerminalMatchingBaseLabel G ⊕ TerminalMatchingBaseLabel G) ⊕
  TerminalMatchingBaseVertex G

private def terminalMatchingBaseEnds (G : Instance) : TerminalMatchingBaseLabel G → TerminalMatchingBaseVertex G × TerminalMatchingBaseVertex G :=
  capacityMatchingEnds G.link (terminalMatchingCapacity G)

private def terminalMatchingBaseWeight (G : Instance) (x : Point G) : TerminalMatchingBaseLabel G → ℚ :=
  capacityMatchingWeight G.link (terminalMatchingCapacity G) (fun e => 1 - x e)

private def terminalMatchingEndpointOrder (G : Instance) : (Fin G.m ⊕ Fin G.m) ≃ Fin (G.m + G.m) := finSumFinEquiv

private def terminalMatchingAttachmentCapacity (G : Instance) (r : Fin (G.m + G.m)) : ℕ :=
  terminalMatchingCapacity G (matchingEndVertex G.link ((terminalMatchingEndpointOrder G).symm r))

private def terminalMatchingBaseVertexCount (G : Instance) : ℕ := (G.m + G.m) + ∑ v, terminalMatchingCapacity G v

private def terminalMatchingBaseLabelCount (G : Instance) : ℕ := G.m + ∑ r, terminalMatchingAttachmentCapacity G r

private def terminalMatchingVertexCount (G : Instance) : ℕ := terminalMatchingBaseVertexCount G + terminalMatchingBaseVertexCount G

private def terminalMatchingLabelCount (G : Instance) : ℕ :=
  (terminalMatchingBaseLabelCount G + terminalMatchingBaseLabelCount G) + terminalMatchingBaseVertexCount G

private def terminalMatchingBaseVertexOrder (G : Instance) : TerminalMatchingBaseVertex G ≃ Fin (terminalMatchingBaseVertexCount G) :=
  (Equiv.sumCongr (terminalMatchingEndpointOrder G) finSigmaFinEquiv).trans finSumFinEquiv

private def terminalMatchingAttachmentOrder (G : Instance) :
    (Σ r : Fin G.m ⊕ Fin G.m, Fin (terminalMatchingCapacity G (matchingEndVertex G.link r))) ≃
      Fin (∑ r, terminalMatchingAttachmentCapacity G r) :=
  (Equiv.sigmaCongr (terminalMatchingEndpointOrder G) (fun r => finCongr (by
    simp only [terminalMatchingAttachmentCapacity, Equiv.symm_apply_apply]))).trans finSigmaFinEquiv

private def terminalMatchingBaseLabelOrder (G : Instance) : TerminalMatchingBaseLabel G ≃ Fin (terminalMatchingBaseLabelCount G) :=
  (Equiv.sumCongr (Equiv.refl _) (terminalMatchingAttachmentOrder G)).trans finSumFinEquiv

private def terminalMatchingVertexOrder (G : Instance) : TerminalMatchingVertex G ≃ Fin (terminalMatchingVertexCount G) :=
  (Equiv.sumCongr (terminalMatchingBaseVertexOrder G) (terminalMatchingBaseVertexOrder G)).trans finSumFinEquiv

private def terminalMatchingLabelOrder (G : Instance) : TerminalMatchingLabel G ≃ Fin (terminalMatchingLabelCount G) :=
  let base := terminalMatchingBaseLabelOrder G
  let copies := (Equiv.sumCongr base base).trans finSumFinEquiv
  (Equiv.sumCongr copies (terminalMatchingBaseVertexOrder G)).trans finSumFinEquiv

private def terminalMatchingEnds (G : Instance) : Fin (terminalMatchingLabelCount G) → Fin (terminalMatchingVertexCount G) × Fin (terminalMatchingVertexCount G) :=
  matchingEndsOnFin (doubledMatchingEnds (terminalMatchingBaseEnds G)) (terminalMatchingVertexOrder G) (terminalMatchingLabelOrder G)

private def terminalMatchingWeight (G : Instance) (x : Point G) (e : Fin (terminalMatchingLabelCount G)) : ℚ :=
  doubledMatchingWeight (terminalMatchingBaseEnds G) (terminalMatchingBaseWeight G x) ((terminalMatchingLabelOrder G).symm e)

private theorem terminal_matching_loopless (G : Instance) : ∀ e, (terminalMatchingEnds G e).1 ≠ (terminalMatchingEnds G e).2 :=
  matching_ends_on_fin_loopless _ (doubledMatchingEnds_loopless _ (capacityMatchingEnds_loopless G.link (terminalMatchingCapacity G))) _ _

private theorem terminal_matching_vertices_even (G : Instance) : Even (terminalMatchingVertexCount G) :=
  ⟨terminalMatchingBaseVertexCount G, rfl⟩

private theorem terminal_matching_vertices_at_least_two (G : Instance) (hm : 0 < G.m) : 2 ≤ terminalMatchingVertexCount G := by
  unfold terminalMatchingVertexCount terminalMatchingBaseVertexCount
  omega

private abbrev terminalMatchingInstance (G : Instance) (hm : 0 < G.m) : Instance :=
  matchingCutInstance (terminal_matching_vertices_at_least_two G hm) (terminalMatchingEnds G) (terminal_matching_loopless G)

private theorem terminal_matching_graph_counts (G : Instance) :
    terminalMatchingVertexCount G ≤ 2 * (2 * G.m + G.n * G.m) ∧
    terminalMatchingLabelCount G ≤ 2 * (G.m + 2 * G.m * G.m) + (2 * G.m + G.n * G.m) := by
  have hV : (∑ v, terminalMatchingCapacity G v) ≤ G.n * G.m := by
    simpa using sum_le_sum (s := (univ : Finset (Fin G.n))) (fun v _ => terminal_matching_capacity_le G v)
  have hEach (r : Fin (G.m + G.m)) : terminalMatchingAttachmentCapacity G r ≤ G.m :=
    terminal_matching_capacity_le G (matchingEndVertex G.link ((terminalMatchingEndpointOrder G).symm r))
  have hE : (∑ r, terminalMatchingAttachmentCapacity G r) ≤ 2 * G.m * G.m := calc
    _ ≤ (G.m + G.m) * G.m := by
      simpa using sum_le_sum (s := (univ : Finset (Fin (G.m + G.m)))) (fun r _ => hEach r)
    _ = _ := by ring
  simp only [terminalMatchingVertexCount, terminalMatchingLabelCount, terminalMatchingBaseLabelCount, terminalMatchingBaseVertexCount]
  constructor <;> omega

private theorem terminal_matching_prefix_le (G : Instance) : G.m ≤ terminalMatchingLabelCount G := by
  unfold terminalMatchingLabelCount terminalMatchingBaseLabelCount
  omega

private def terminalMatchingOriginalLabel (G : Instance) (e : Fin G.m) : TerminalMatchingLabel G := .inl (.inl (.inl e))

private theorem terminal_matching_original_prefix (G : Instance) (e : Fin G.m) :
    terminalMatchingLabelOrder G (terminalMatchingOriginalLabel G e) = e.castLE (terminal_matching_prefix_le G) := by
  apply Fin.ext
  rfl

private theorem terminal_matching_prefix_weight (G : Instance) (x : Point G) (e : Fin G.m) :
    terminalMatchingWeight G x (e.castLE (terminal_matching_prefix_le G)) = x e := by
  rw [← terminal_matching_original_prefix]
  simp only [terminalMatchingWeight, Equiv.symm_apply_apply, terminalMatchingOriginalLabel, doubledMatchingWeight,
    terminalMatchingBaseWeight, capacityMatchingWeight]
  ring

private theorem terminal_matching_feasible (G : Instance) (x : Point G)
    (hCapacity : CapacityMatchingFeasible G.link (terminalMatchingCapacity G) (fun e => 1 - x e)) :
    FractionalPerfectMatching (terminalMatchingEnds G) (terminalMatchingWeight G x) :=
  fractional_perfect_matching_on_fin _ (terminalMatchingVertexOrder G) (terminalMatchingLabelOrder G) _
    (doubledMatching_feasible _ _ (capacity_matching_fractional G.link (terminalMatchingCapacity G) (fun e => 1 - x e)
      G.link_loopless hCapacity))

end

end BoundedWeights.ExactLP
