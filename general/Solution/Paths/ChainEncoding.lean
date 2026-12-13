module

public import Solution.Paths.ExpandedChain
import Solution.Graph.DegreeEncoding
import Solution.Graph.PathEncoding
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FlagCounts
public import Solution.Machines.FrameFields
import Solution.Machines.FrameOperations
import Solution.Machines.MaskOperations
import Solution.Machines.MaskRanks
import Solution.Machines.NaturalComparison
import Solution.Machines.WordTransforms
import Solution.Optimization.ResidueTest

/-! Read path ranks by counting marked edges along a root path. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

@[expose] def chainContextWord (G : Graph) (F J : Edges G) (r : V G) : Word :=
  frameFields [List.replicate r.val true,graphWord G,setWord F,setWord J,setWord (F ∪ J)]

@[expose] def chainCoordinateWord (G : Graph) (F J : Edges G) (r u : V G) : Word :=
  frameWord (List.replicate u.val true) (chainContextWord G F J r)

noncomputable def Machine.chainPrefixPath : Machine :=
  ((Machine.frameField 1).pairOutput ((Machine.frameField 0).pairOutput
    ((Machine.frameField 2).pairOutput (Machine.frameField 5)))).compose Machine.pathMaskAt

theorem Machine.runs_chainPrefixPath (G : Graph) (F J : Edges G) (r u : V G) :
    Machine.chainPrefixPath.runs (chainCoordinateWord G F J r u) (setWord (G.path (F ∪ J) r u)) := by
  let fields := [List.replicate u.val true,List.replicate r.val true,graphWord G,setWord F,setWord J,setWord (F ∪ J)]
  let w := chainCoordinateWord G F J r u
  have hu := Machine.runs_frameField fields [] 0 (by simp [fields])
  have hr := Machine.runs_frameField fields [] 1 (by simp [fields])
  have hg := Machine.runs_frameField fields [] 2 (by simp [fields])
  have hT := Machine.runs_frameField fields [] 5 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate u.val true) at hu
  change (Machine.frameField 1).runs w (List.replicate r.val true) at hr
  change (Machine.frameField 2).runs w (graphWord G) at hg
  change (Machine.frameField 5).runs w (setWord (F ∪ J)) at hT
  have h := Machine.runs_pairOutput _ _ w _ _ hr (Machine.runs_pairOutput _ _ w _ _ hu
    (Machine.runs_pairOutput _ _ w _ _ hg hT))
  exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_pathMaskAt G (F ∪ J) r u)

noncomputable def Machine.countPathMask (selected : Option ℕ) : Machine :=
  (match selected with
    | none => Machine.chainPrefixPath
    | some field => (Machine.chainPrefixPath.pairOutput (Machine.frameField field)).compose (Machine.zipMasks Bool.and)
  ).compose Machine.unaryRat

theorem Machine.runs_chainRank (G : Graph) (F J : Edges G) (r u : V G) :
    (Machine.countPathMask none).runs (chainCoordinateWord G F J r u) (ratWord (G.chainRank (F ∪ J) r u)) :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_chainPrefixPath G F J r u) (Machine.runs_unaryRat_onMask _)

private theorem runs_countPathIntersect {G : Graph} {F J S : Edges G} {r u : V G} {field : ℕ}
    (hS : (Machine.frameField field).runs (chainCoordinateWord G F J r u) (setWord S)) :
    (Machine.countPathMask (some field)).runs (chainCoordinateWord G F J r u)
      (ratWord ((G.path (F ∪ J) r u ∩ S).card : ℚ)) := by
  let P := G.path (F ∪ J) r u
  have h := Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_chainPrefixPath G F J r u) hS
  have hz := Machine.runs_zipMasks Bool.and (setWord P) (setWord S) (by simp [setWord])
  rw [zipMasks_setWord Bool.and P S (P ∩ S) (by simp [Bool.decide_and])] at hz
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ h hz) (Machine.runs_unaryRat_onMask _)

theorem Machine.runs_chainChildRank (G : Graph) (F J : Edges G) (r u : V G) :
    (Machine.countPathMask (some 4)).runs (chainCoordinateWord G F J r u) (ratWord (G.chainChildRank (F ∪ J) r J u)) := by
  let fields := [List.replicate u.val true,List.replicate r.val true,graphWord G,setWord F,setWord J,setWord (F ∪ J)]
  have hJ := Machine.runs_frameField fields [] 4 (by simp [fields])
  change (Machine.frameField 4).runs (chainCoordinateWord G F J r u) (setWord J) at hJ
  exact runs_countPathIntersect hJ

private noncomputable def degreeAmong (mask : Machine) : Machine :=
  ((Machine.frameField 0).pairOutput ((Machine.frameField 2).pairOutput mask)).compose Machine.degreeOnMask

private theorem runs_degreeAmong {G : Graph} {F J S : Edges G} {r u : V G} {mask : Machine}
    (hS : mask.runs (chainCoordinateWord G F J r u) (setWord S)) :
    (degreeAmong mask).runs (chainCoordinateWord G F J r u) (natWord (G.degree S u)) := by
  let fields := [List.replicate u.val true,List.replicate r.val true,graphWord G,setWord F,setWord J,setWord (F ∪ J)]
  let w := chainCoordinateWord G F J r u
  have hu := Machine.runs_frameField fields [] 0 (by simp [fields])
  have hg := Machine.runs_frameField fields [] 2 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate u.val true) at hu
  change (Machine.frameField 2).runs w (graphWord G) at hg
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hu
    (Machine.runs_pairOutput _ _ w _ _ hg hS)) (Machine.runs_degreeOnMask G S u)

noncomputable def Machine.chainIsolated : Machine :=
  ((degreeAmong (Machine.frameField 3)).pairOutput (Machine.mapWord (fun _ => []) (natWord 0))).compose Machine.equalNat

theorem Machine.runs_chainIsolated (G : Graph) (F J : Edges G) (r u : V G) :
    Machine.chainIsolated.runs (chainCoordinateWord G F J r u) [decide (G.degree F u = 0)] := by
  let fields := [List.replicate u.val true,List.replicate r.val true,graphWord G,setWord F,setWord J,setWord (F ∪ J)]
  let w := chainCoordinateWord G F J r u
  have hf := Machine.runs_frameField fields [] 3 (by simp [fields])
  change (Machine.frameField 3).runs w (setWord F) at hf
  have hz := Machine.runs_mapWord (fun _ => []) (natWord 0) w
  rw [show w.flatMap (fun _ => ([] : Word)) = [] by simp,List.nil_append] at hz
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ (runs_degreeAmong hf) hz)
    (Machine.runs_equalNat (G.degree F u) 0)

noncomputable def Machine.chainTerminalRight : Machine :=
  let earlier := ((Machine.frameField 3).pairOutput Machine.chainPrefixPath).compose (Machine.zipMasks Bool.and)
  ((Machine.mapWord (fun _ => []) (natWord 0)).pairOutput (degreeAmong earlier)).compose Machine.lessNat

theorem Machine.runs_chainTerminalRight (G : Graph) {F J : Edges G} {r : V G} (u : V G)
    (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r) :
    Machine.chainTerminalRight.runs (chainCoordinateWord G F J r u) [decide (G.terminalRight F J r u)] := by
  let fields := [List.replicate u.val true,List.replicate r.val true,graphWord G,setWord F,setWord J,setWord (F ∪ J)]
  let w := chainCoordinateWord G F J r u
  let P := G.path (F ∪ J) r u
  have hf := Machine.runs_frameField fields [] 3 (by simp [fields])
  change (Machine.frameField 3).runs w (setWord F) at hf
  have hp := Machine.runs_zipMasks Bool.and (setWord F) (setWord P) (by simp [setWord])
  rw [zipMasks_setWord Bool.and F P (F ∩ P) (by simp [Bool.decide_and])] at hp
  have hprefix := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ w _ _ hf (Machine.runs_chainPrefixPath G F J r u)) hp
  have hz := Machine.runs_mapWord (fun _ => []) (natWord 0) w
  rw [show w.flatMap (fun _ => ([] : Word)) = [] by simp,List.nil_append] at hz
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hz (runs_degreeAmong hprefix))
    (Machine.runs_lessNat 0 (G.degree (F ∩ P) u))
  have heq : decide (0 < G.degree (F ∩ P) u) = decide (G.terminalRight F J r u) :=
    decide_eq_decide.mpr (G.terminalRight_iff_prefix_degree hT hO u).symm
  rwa [heq] at h

end WeightedECSS
