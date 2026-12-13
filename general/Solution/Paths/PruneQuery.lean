module

public import Solution.Paths.PruneLinks
import Solution.Graph.DegreeEncoding
import Solution.Graph.SelectiveRobustness
import Solution.Machines.BitQueries
import Solution.Machines.Composition
public import Solution.Machines.FrameFields
import Solution.Machines.FrameOperations
import Solution.Machines.MaskOperations

/-! Test whether a path purchase can delete one link in the current pass. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

@[expose] def pruneQueryWord (G : Graph) (P Z : Edges G) (e : E G) : Word :=
  frameFields [List.replicate (G.ends e).1.val true, List.replicate (G.ends e).2.val true,
    graphWord G, setWord P] (setWord Z)

private noncomputable def isRegularLink : Machine :=
  let graph := Machine.frameField 2
  let P := Machine.frameField 3
  let query (side : ℕ) := ((Machine.frameField side).pairOutput (graph.pairOutput P)).compose Machine.degreeAtMostOne
  (query 0).andQuery (query 1)

private theorem runs_isRegularLink (G : Graph) (P Z : Edges G) (e : E G) :
    isRegularLink.runs (pruneQueryWord G P Z e) [decide (G.localTerminals P e)] := by
  let u := (G.ends e).1
  let v := (G.ends e).2
  let fields := [List.replicate u.val true, List.replicate v.val true, graphWord G, setWord P]
  let w := pruneQueryWord G P Z e
  have hu := Machine.runs_frameField fields (setWord Z) 0 (by simp [fields])
  have hv := Machine.runs_frameField fields (setWord Z) 1 (by simp [fields])
  have hg := Machine.runs_frameField fields (setWord Z) 2 (by simp [fields])
  have hp := Machine.runs_frameField fields (setWord Z) 3 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate u.val true) at hu
  change (Machine.frameField 1).runs w (List.replicate v.val true) at hv
  change (Machine.frameField 2).runs w (graphWord G) at hg
  change (Machine.frameField 3).runs w (setWord P) at hp
  have hdata := Machine.runs_pairOutput _ _ w _ _ hg hp
  have hU := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hu hdata)
    (Machine.runs_degreeAtMostOne G P u)
  have hV := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hv hdata)
    (Machine.runs_degreeAtMostOne G P v)
  have h := Machine.runs_andQuery _ _ hU hV
  rw [← Bool.decide_and,show decide (G.degree P u ≤ 1 ∧ G.degree P v ≤ 1) =
    decide (G.localTerminals P e) from decide_eq_decide.mpr Iff.rfl] at h
  exact h

private noncomputable def pruneProtectionQuery (regular : Bool) : Machine :=
  let P := Machine.frameField 3
  let Z := Machine.dropFrameFields 4
  let union := (P.pairOutput Z).compose (Machine.zipMasks Bool.or)
  let dataWord := (Machine.frameField 1).pairOutput ((Machine.frameField 2).pairOutput ((Machine.frameField 0).pairOutput union))
  ((if regular then union else Z).pairOutput dataWord).compose Machine.selectiveRobustness

private theorem runs_pruneProtectionQuery (G : Graph) (P Z : Edges G) (e : E G) (regular : Bool)
    (hd : Disjoint P Z) : (pruneProtectionQuery regular).runs (pruneQueryWord G P Z e)
      [decide (if regular then G.protectedLabel (P ∪ Z) e else G.quotientProtected P Z e)] := by
  let u := (G.ends e).1
  let v := (G.ends e).2
  let fields := [List.replicate u.val true, List.replicate v.val true, graphWord G, setWord P]
  let w := pruneQueryWord G P Z e
  have hu := Machine.runs_frameField fields (setWord Z) 0 (by simp [fields])
  have hv := Machine.runs_frameField fields (setWord Z) 1 (by simp [fields])
  have hg := Machine.runs_frameField fields (setWord Z) 2 (by simp [fields])
  have hp := Machine.runs_frameField fields (setWord Z) 3 (by simp [fields])
  have hz := Machine.runs_dropFrameFields fields (setWord Z) 4 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate u.val true) at hu
  change (Machine.frameField 1).runs w (List.replicate v.val true) at hv
  change (Machine.frameField 2).runs w (graphWord G) at hg
  change (Machine.frameField 3).runs w (setWord P) at hp
  change (Machine.dropFrameFields 4).runs w (setWord Z) at hz
  have hzip := Machine.runs_zipMasks Bool.or (setWord P) (setWord Z) (by simp [setWord])
  have heq := zipMasks_setWord Bool.or P Z (P ∪ Z) (by simp [Bool.decide_or])
  rw [heq] at hzip
  have hU := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hp hz) hzip
  have hdata := Machine.runs_pairOutput _ _ w _ _ hv
    (Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hu hU))
  cases regular
  · have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hz hdata)
      (Machine.runs_selectiveRobustness G (P ∪ Z) Z u v)
    simpa only [pruneProtectionQuery, Bool.false_eq_true, ite_false, G.quotientProtected_iff_deletions hd e] using h
  · have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hU hdata)
      (Machine.runs_selectiveRobustness G (P ∪ Z) (P ∪ Z) u v)
    simpa only [pruneProtectionQuery, ite_true, protectedLabel, robust_iff_erase] using h

noncomputable def Machine.pathPruneQuery (regular : Bool) : Machine :=
  (if regular then isRegularLink else isRegularLink.negateBit).andQuery (pruneProtectionQuery regular)

theorem Machine.runs_pathPruneQuery (G : Graph) (P Y : Edges G) (regular : Bool) (e : E G)
    (hd : Disjoint P Y) : (Machine.pathPruneQuery regular).runs (pruneQueryWord G P (Y.erase e) e)
      [decide (G.pathPrunable P Y regular e)] := by
  have hdeg := runs_isRegularLink G P (Y.erase e) e
  have hprot := runs_pruneProtectionQuery G P (Y.erase e) e regular (hd.mono_right (erase_subset _ _))
  cases regular
  · simpa only [Machine.pathPruneQuery, pathPrunable,Bool.false_eq_true,ite_false,iff_false,
      ← decide_not, ← Bool.decide_and] using Machine.runs_andQuery _ _ (Machine.runs_negateBit _ hdeg) hprot
  · simpa only [Machine.pathPruneQuery,pathPrunable,ite_true,iff_true,← Bool.decide_and] using
      Machine.runs_andQuery _ _ hdeg hprot

end WeightedECSS
