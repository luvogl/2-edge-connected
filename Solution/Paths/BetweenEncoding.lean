module

public import Solution.Paths.InducedMask
import Solution.Graph.AncestorPaths
import Solution.Graph.Connectivity
import Solution.Graph.PathEncoding
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.EdgeEndpoints
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.MaskOperations
import Solution.Machines.WordTransforms

/-! Check whether a vertex lies between a pair of endpoints in a forest. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def Graph.between (G : Graph) (P : Edges G) (u v a : V G) : Prop :=
  a = u ∨ a = v ∨ G.onPath P (G.path P u v) a

private lemma between_iff_touching (G : Graph) (P : Edges G) (hP : G.forest P) (u v a : V G) :
    G.between P u v a ↔ a = u ∨ a = v ∨
      ∃ e ∈ G.path P u v, (G.ends e).1 = a ∨ (G.ends e).2 = a := by
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hj : G.joined P u v := by
        obtain ⟨e,he⟩ := h.1
        exact (mem_filter.mp he).2.1
      exact ((onPath_iff_incident_or_endpoint G hP hj).mp h).2
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨e,he,hend⟩ := h
      exact Or.inr (Or.inr ⟨⟨e,he⟩,u,v,rfl,Or.inr (Or.inr ⟨e,he,hend⟩)⟩)

private noncomputable def incidentPathEdge : Machine :=
  let a := Machine.keepFrameContext
  let pathArgs := Machine.takeFramePayload
  let dataWord := (pathArgs.compose Machine.takeFramePayload).compose Machine.takeFramePayload
  let graph := dataWord.compose Machine.keepFrameContext
  let path := pathArgs.compose Machine.pathMaskAt
  let width := graph.compose Machine.takeUnaryPrefix
  let full := width.compose (Machine.mapWord (fun _ => [true]) [])
  let permitted := (a.pairOutput full).compose Machine.eraseMaskBit
  let inside := (graph.pairOutput (path.pairOutput permitted)).compose Machine.induceEdgeMask
  ((path.pairOutput inside).compose (Machine.zipMasks (fun x y => x && !y))).compose Machine.anyBit

private lemma runs_incidentPathEdge (G : Graph) (P : Edges G) (u v a : V G) :
    incidentPathEdge.runs (frameWord (List.replicate a.val true) (frameWord (List.replicate u.val true)
      (frameWord (List.replicate v.val true) (frameWord (graphWord G) (setWord P)))))
      [decide (∃ e ∈ G.path P u v, (G.ends e).1 = a ∨ (G.ends e).2 = a)] := by
  let graph := graphWord G
  let dataWord := frameWord graph (setWord P)
  let q := frameWord (List.replicate v.val true) dataWord
  let args := frameWord (List.replicate u.val true) q
  let i := List.replicate a.val true
  let input := frameWord i args
  let T := G.path P u v
  let S := (univ : Shore G).erase a
  have ia := Machine.runs_keepFrameContext i args
  have hp := Machine.runs_takeFramePayload i args
  have hq := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_takeFramePayload (List.replicate u.val true) q)
  have hd := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_takeFramePayload (List.replicate v.val true) dataWord)
  have hg := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext graph (setWord P))
  have hPath := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_pathMaskAt G P u v)
  have hn : Machine.takeUnaryPrefix.runs graph (List.replicate G.n true) := by
    simp only [graph,graphWord,List.append_assoc,List.singleton_append]
    exact Machine.runs_takeUnaryPrefix G.n _
  have hWidth := Machine.runs_compose _ _ _ _ _ hg hn
  have hFlags := Machine.runs_mapWord (fun _ => [true]) [] (List.replicate G.n true)
  have he : (List.replicate G.n true).flatMap (fun _ => [true]) ++ [] = setWord (univ : Shore G) := by
    simp [setWord,← List.map_eq_flatMap,List.ofFn_const]
  rw [he] at hFlags
  have hFull := Machine.runs_compose _ _ _ _ _ hWidth hFlags
  have hPermit := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ ia hFull)
    (Machine.runs_eraseMaskBit univ a)
  have hInside := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ hg (Machine.runs_pairOutput _ _ input _ _ hPath hPermit))
    (Machine.runs_induceEdgeMask G T S)
  let M := T \ G.induceEdges T S
  have hx := Machine.runs_zipMasks (fun x y => x && !y) (setWord T) (setWord (G.induceEdges T S)) (by simp [setWord])
  rw [zipMasks_setWord _ _ _ M (fun e => by simp [M,mem_sdiff,Bool.decide_and])] at hx
  have hFlag := Machine.runs_anyBit (setWord M)
  have hw : (setWord M).any id = decide (∃ e ∈ T, (G.ends e).1 = a ∨ (G.ends e).2 = a) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,id_eq,setWord,List.mem_ofFn,decide_eq_true_eq]
    constructor
    · rintro ⟨b,⟨e,rfl⟩,he⟩
      have ⟨ht,hn⟩ := mem_sdiff.mp (of_decide_eq_true he : e ∈ M)
      refine ⟨e,ht,?_⟩
      by_contra hh
      apply hn
      exact mem_filter.mpr ⟨ht,mem_erase.mpr ⟨fun h => hh (Or.inl h),mem_univ _⟩,
        mem_erase.mpr ⟨fun h => hh (Or.inr h),mem_univ _⟩⟩
    · rintro ⟨e,he,hh⟩
      refine ⟨decide (e ∈ M),⟨e,rfl⟩,decide_eq_true (mem_sdiff.mpr ⟨he,?_⟩)⟩
      intro hf
      have hEnds := (mem_filter.mp hf).2
      exact hh.elim (mem_erase.mp hEnds.1).1 (mem_erase.mp hEnds.2).1
  rw [hw] at hFlag
  have hm := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hPath hInside) hx
  exact Machine.runs_compose _ _ _ _ _ hm hFlag

noncomputable def Machine.betweenVertices : Machine :=
  let a := Machine.contextUnaryField
  let args := Machine.takeFramePayload
  let u := args.compose Machine.contextUnaryField
  let v := (args.compose Machine.takeFramePayload).compose Machine.contextUnaryField
  (a.equalUnaryQuery u).orQuery ((a.equalUnaryQuery v).orQuery incidentPathEdge)

theorem Machine.runs_betweenVertices (G : Graph) (P : Edges G) (hP : G.forest P) (u v a : V G) :
    Machine.betweenVertices.runs (frameWord (List.replicate a.val true) (frameWord (List.replicate u.val true)
      (frameWord (List.replicate v.val true) (frameWord (graphWord G) (setWord P)))))
      [decide (G.between P u v a)] := by
  let dataWord := frameWord (graphWord G) (setWord P)
  let q := frameWord (List.replicate v.val true) dataWord
  let args := frameWord (List.replicate u.val true) q
  have ha := Machine.runs_contextUnaryField a.val args
  have hData := Machine.runs_takeFramePayload (List.replicate a.val true) args
  have hu := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_contextUnaryField u.val q)
  have hq := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_takeFramePayload (List.replicate u.val true) q)
  have hv := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_contextUnaryField v.val dataWord)
  have h := Machine.runs_orQuery _ _ (Machine.runs_equalUnaryQuery _ _ ha hu)
    (Machine.runs_orQuery _ _ (Machine.runs_equalUnaryQuery _ _ ha hv) (runs_incidentPathEdge G P u v a))
  have he : (decide (a.val = u.val) || (decide (a.val = v.val) ||
      decide (∃ e ∈ G.path P u v, (G.ends e).1 = a ∨ (G.ends e).2 = a))) = decide (G.between P u v a) := by
    simp only [← Bool.decide_or]
    exact decide_eq_decide.mpr (by simpa only [Fin.val_inj] using (between_iff_touching G P hP u v a).symm)
  rw [he] at h
  exact h

end BoundedWeights
