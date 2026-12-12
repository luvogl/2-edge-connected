module

public import Solution.Optimization.ExactLP.Separation.GadgetCutDual
public import Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.Separation.GadgetCutDual
import all Solution.Optimization.ExactLP.Slack.FlowLP
import all Solution.Optimization.ExactLP.Slack.LPCertificate

/-! # Variable order for the pair-cut linear program -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private theorem nodup_list_cartesian {A B : Type*} {as : List A} {bs : List B}
    (ha : as.Nodup) (hb : bs.Nodup) : (listCartesian as bs).Nodup :=
  ha.product hb

private theorem nodup_list_both_orientations {A : Type*} {as : List A} (h : as.Nodup) :
    (listBothOrientations as).Nodup :=
  nodup_list_cartesian h (show ([false, true] : List Bool).Nodup by decide)

private theorem nodup_sum_column_order {A B : Type*} {as : List A} {bs : List B}
    (ha : as.Nodup) (hb : bs.Nodup) :
    (as.map (Sum.inl : A → A ⊕ B) ++ bs.map (Sum.inr : B → A ⊕ B)).Nodup := by
  refine (ha.map Sum.inl_injective).append (hb.map Sum.inr_injective) ?_
  intro a ha hb
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨c, _, hc⟩ := List.mem_map.mp hb
  cases hc

private theorem slack_lp_pair_order_nodup (G : Instance) : (slackLPPairOrder G).Nodup := by
  unfold slackLPPairOrder
  apply (nodup_list_cartesian (List.nodup_finRange _) (List.nodup_finRange _)).filterMap
  intro a b p ha hb
  change p ∈ (if h : a.2 ≠ a.1 then some (⟨a, h⟩ : SlackFlowPair G) else none) at ha
  change p ∈ (if h : b.2 ≠ b.1 then some (⟨b, h⟩ : SlackFlowPair G) else none) at hb
  split at ha
  · split at hb
    · simp only [Option.mem_some_iff] at ha hb
      exact congrArg Subtype.val (ha.trans hb.symm)
    · simp at hb
  · simp at ha

/-- Multipliers use the existing boxed slack row order, so these columns
can be filled by transposing the existing slack LP encoding. -/
private theorem slack_lp_row_order_nodup (G : Instance) : (slackLPRowOrder G).Nodup := by
  let vertices := listBothOrientations (List.finRange G.n)
  let arcs := listBothOrientations (slackFlowArcOrder G)
  let localRows := arcs.map (Sum.inl : (SlackNetworkArc G × Bool) →
      (SlackNetworkArc G × Bool) ⊕ ((Fin G.n × Bool) ⊕ Unit)) ++
    (vertices.map Sum.inl ++ [Sum.inr ()]).map Sum.inr
  have hvertices : vertices.Nodup := nodup_list_both_orientations (List.nodup_finRange _)
  have harcs : arcs.Nodup := nodup_list_both_orientations (List.nodup_dedup _)
  have hLocal : localRows.Nodup :=
    nodup_sum_column_order harcs (nodup_sum_column_order hvertices (List.nodup_singleton ()))
  have hBlocks : (listCartesian (slackLPPairOrder G) localRows).Nodup :=
    nodup_list_cartesian (slack_lp_pair_order_nodup G) hLocal
  change ((vertices.map Sum.inl ++
      ([false, true].map fun b => (Sum.inr (.inl b) : SlackFlowRow G)) ++
      List.map (fun p => Sum.inr (Sum.inr p)) ((slackLPPairOrder G).flatMap fun p =>
        arcs.map (fun a => (p, Sum.inl a)) ++
        vertices.map (fun v => (p, Sum.inr (Sum.inl v))) ++ [(p, Sum.inr (Sum.inr ()))] )).map Sum.inl ++
    (listBothOrientations (slackLPColumnOrder G)).map Sum.inr).Nodup
  have hBlocksEq :
      ((slackLPPairOrder G).flatMap fun p =>
        arcs.map (fun a => (p, Sum.inl a)) ++
        vertices.map (fun v => (p, Sum.inr (Sum.inl v))) ++ [(p, Sum.inr (Sum.inr ()))]) =
        listCartesian (slackLPPairOrder G) localRows := by
    simp only [listCartesian, localRows, List.map_append, List.map_map, List.map_cons, List.map_nil,
      Function.comp_def, List.append_assoc]
  rw [hBlocksEq]
  have hBase : (vertices.map (Sum.inl : (Fin G.n × Bool) → SlackFlowRow G) ++
      List.map Sum.inr ([false, true].map Sum.inl ++
        (listCartesian (slackLPPairOrder G) localRows).map Sum.inr)).Nodup :=
    nodup_sum_column_order hvertices (nodup_sum_column_order (by decide) hBlocks)
  simpa only [List.map_append, List.map_map, Function.comp_def, List.append_assoc] using
    nodup_sum_column_order hBase (nodup_list_both_orientations (slack_lp_column_order_nodup G))

private abbrev PairCutVariable (G : Instance) :=
  G.GadgetVertex ⊕ (GadgetPathEdge G ⊕ BoxedSlackRow G)

private def pairCutVertices (G : Instance) : List G.GadgetVertex :=
  (List.finRange G.n).map Sum.inl ++ (List.finRange G.m).map Sum.inr

private theorem pair_cut_vertices_complete (G : Instance) (v : G.GadgetVertex) :
    v ∈ pairCutVertices G := by
  rcases v with v | e
  · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange v))
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange e))

private theorem pair_cut_vertices_nodup (G : Instance) : (pairCutVertices G).Nodup :=
  nodup_sum_column_order (List.nodup_finRange _) (List.nodup_finRange _)

private def pairCutPaths (G : Instance) : List (GadgetPathEdge G) :=
  listBothOrientations (List.finRange G.m)

private theorem pair_cut_paths_complete (G : Instance) (e : GadgetPathEdge G) :
    e ∈ pairCutPaths G :=
  mem_list_both_orientations _ e.1 e.2 (List.mem_finRange _)

private def pairCutColumnOrder (G : Instance) : List (PairCutVariable G) :=
  (pairCutVertices G).map Sum.inl ++
    ((pairCutPaths G).map Sum.inl ++ (slackLPRowOrder G).map Sum.inr).map Sum.inr

private theorem pair_cut_column_order_complete (G : Instance) (a : PairCutVariable G) :
    a ∈ pairCutColumnOrder G := by
  rcases a with v | e | r
  · exact List.mem_append_left _ (List.mem_map_of_mem (pair_cut_vertices_complete G v))
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _
      (List.mem_map_of_mem (pair_cut_paths_complete G e))))
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _
      (List.mem_map_of_mem (slack_lp_row_order_complete G r))))

private theorem pair_cut_column_order_nodup (G : Instance) : (pairCutColumnOrder G).Nodup :=
  nodup_sum_column_order (pair_cut_vertices_nodup G)
    (nodup_sum_column_order (nodup_list_both_orientations (List.nodup_finRange _))
      (slack_lp_row_order_nodup G))

end BoundedWeights.ExactLP
