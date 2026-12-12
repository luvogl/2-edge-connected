module

public import Solution.Optimization.ExactLP.Separation.GadgetSearchStep
public import Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import all Solution.Optimization.ExactLP.Machines.Batch
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Machines.WordOperations
import all Solution.Optimization.ExactLP.Separation.ContractedOrdinaryCutLPEncoding
import all Solution.Optimization.ExactLP.Separation.GadgetSearchEncoding
import all Solution.Optimization.ExactLP.Separation.OddCuts
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.Separation.PairCutLPOrder
import all Solution.Optimization.ExactLP.Separation.PairCutTerminalEncoding
import all Solution.Optimization.ExactLP.Slack.FlowQueries
import all Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import Solution.Optimization.ExactLP.Imports

/-! # Reusing the odd-cut worklist encoding on matching vertices -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

/-- The zero-edge layout gives the worklist exactly the original vertices. -/
private abbrev matchingMaskGeometry (G : Instance) : Instance :=
  matchingCutInstance G.two_vertices (fun e : Fin 0 => e.elim0) (fun e => e.elim0)

private def matchingMaskEquiv (G : Instance) : (matchingMaskGeometry G).GadgetVertex ≃ Fin G.n where
  toFun := Sum.elim id Fin.elim0
  invFun := Sum.inl
  left_inv v := by cases v with
    | inl v => rfl
    | inr impossible => exact impossible.elim0
  right_inv _ := rfl

private def matchingMaskProject (G : Instance) (U : Finset (matchingMaskGeometry G).GadgetVertex) : Shore G :=
  U.map (matchingMaskEquiv G).toEmbedding

private theorem matching_mask_project_mem (G : Instance)
    (U : Finset (matchingMaskGeometry G).GadgetVertex) (i : Fin G.n) :
    i ∈ matchingMaskProject G U ↔ Sum.inl i ∈ U :=
  mem_map_equiv

private theorem matching_mask_project_complement (G : Instance)
    (U : Finset (matchingMaskGeometry G).GadgetVertex) :
    matchingMaskProject G (cutComplement U) = cutComplement (matchingMaskProject G U) := by
  ext i
  simp only [mem_cutComplement, matching_mask_project_mem]

private theorem matching_mask_respects_project_iff (G : Instance)
    (blocks : List (Finset (matchingMaskGeometry G).GadgetVertex))
    (U : Finset (matchingMaskGeometry G).GadgetVertex) :
    respectsContractions (blocks.map (matchingMaskProject G)) (matchingMaskProject G U) ↔ respectsContractions blocks U := by
  simp only [respectsContractions, List.forall_mem_map, ← matching_mask_project_complement]
  unfold matchingMaskProject
  simp only [map_subset_map]

private theorem matching_mask_project_inverse (G : Instance) (U : Shore G) :
    matchingMaskProject G (U.map (matchingMaskEquiv G).symm.toEmbedding) = U := by
  ext i
  simp only [matchingMaskProject, mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]

private noncomputable def encodedMatchingCutCost (G : Instance) (x : Point G)
    (U : Finset (matchingMaskGeometry G).GadgetVertex) : ℚ :=
  matchingCutMass G.link x (matchingMaskProject G U)

private theorem encoded_matching_cost_symmetric (G : Instance) (x : Point G) :
    cutCostSymmetric (encodedMatchingCutCost G x) := by
  intro U
  rw [encodedMatchingCutCost, encodedMatchingCutCost, matching_mask_project_complement]
  exact matching_cut_cost_symmetric G.link x _

private theorem encoded_matching_cost_submodular (G : Instance) (x : Point G) (hx : ∀ e, 0 ≤ x e) :
    cutCostSubmodular (encodedMatchingCutCost G x) := by
  intro U W
  simp only [encodedMatchingCutCost, matchingMaskProject, map_inter, map_union]
  exact matching_cut_cost_submodular G.link x hx _ _

private theorem matching_mask_project_minimum (G : Instance) (x : Point G)
    (blocks : List (Finset (matchingMaskGeometry G).GadgetVertex))
    (s t : (matchingMaskGeometry G).GadgetVertex) (U : Shore G)
    (h : MinimumPairCut (blocks.map (matchingMaskProject G)) (matchingCutMass G.link x)
      (matchingMaskEquiv G s) (matchingMaskEquiv G t) U) :
    let V := U.map (matchingMaskEquiv G).symm.toEmbedding
    MinimumPairCut blocks (encodedMatchingCutCost G x) s t V ∧ matchingMaskProject G V = U := by
  dsimp only
  let V := U.map (matchingMaskEquiv G).symm.toEmbedding
  have hProj : matchingMaskProject G V = U := matching_mask_project_inverse G U
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hProj⟩
  · apply (matching_mask_respects_project_iff G blocks V).mp
    exact hProj.symm ▸ h.respects
  · exact mem_map_equiv.mpr h.source_mem
  · exact fun ht => h.sink_notMem (mem_map_equiv.mp ht)
  · intro W hW hs ht
    change matchingCutMass G.link x (matchingMaskProject G V) ≤ matchingCutMass G.link x (matchingMaskProject G W)
    rw [hProj]
    exact h.min_cost _ ((matching_mask_respects_project_iff G blocks W).mpr hW)
      (mem_map_equiv.mpr (by simpa only [Equiv.symm_apply_apply] using hs))
      (fun ht' => ht (by simpa only [Equiv.symm_apply_apply] using (mem_map_equiv.mp ht')))

private theorem matching_mask_vertex_order (G : Instance) :
    pairCutVertices (matchingMaskGeometry G) = (List.finRange G.n).map (matchingMaskEquiv G).symm := by
  simp [pairCutVertices, matchingMaskGeometry, matchingCutInstance, matchingMaskEquiv]
  intro i
  rfl

private theorem matching_mask_ranks (G : Instance) (s t : (matchingMaskGeometry G).GadgetVertex) :
    pairCutTerminalRanksWord (matchingMaskGeometry G) s t =
      pairedAddressWord (matchingMaskEquiv G s).val (matchingMaskEquiv G t).val := by
  have rank (v : (matchingMaskGeometry G).GadgetVertex) :
      (pairCutVertices (matchingMaskGeometry G)).idxOf v = (matchingMaskEquiv G v).val := by
    let i := matchingMaskEquiv G v
    have hi : i.val < (pairCutVertices (matchingMaskGeometry G)).length := by
      rw [matching_mask_vertex_order, List.length_map, List.length_finRange]
      exact i.isLt
    have hv : (pairCutVertices (matchingMaskGeometry G))[i.val] = v := by
      simp only [matching_mask_vertex_order, List.getElem_map, List.getElem_finRange]
      exact (matchingMaskEquiv G).symm_apply_apply v
    exact (congrArg (pairCutVertices (matchingMaskGeometry G)).idxOf hv.symm).trans
      ((pair_cut_vertices_nodup _).idxOf_getElem i.val hi)
  simp only [pairCutTerminalRanksWord, pairedAddressWord, rank]

private theorem matching_mask_word_eq (G : Instance) (U : Finset (matchingMaskGeometry G).GadgetVertex) :
    pairCutBlockMaskWord (matchingMaskGeometry G) U = ordinaryBlockMaskWord G (matchingMaskProject G U) := by
  simp only [pairCutBlockMaskWord, pairCutBlockEntries, matching_mask_vertex_order, List.map_map,
    Function.comp_def, ordinaryBlockMaskWord, List.ofFn_eq_map, matchingMaskProject, mem_map_equiv]

private theorem ordinary_mask_from_shore_machine_computes (G : Instance) (U : Shore G) :
    (mapWordMachine (fun b => batchEntryWord [b]) []).computes (shoreWord (G := G) U) (ordinaryBlockMaskWord G U) := by
  have h := map_word_machine_computes (fun b => batchEntryWord [b]) [] (shoreWord (G := G) U)
  simpa only [shoreWord, ordinaryBlockMaskWord, wordBatch, List.append_nil, List.ofFn_eq_map, List.flatMap_map] using h

end BoundedWeights.ExactLP
