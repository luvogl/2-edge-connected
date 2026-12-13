module

public import Solution.Paths.IntervalTables
import Solution.Paths.IntervalRetention
import Solution.Graph.DegreeEncoding
import Solution.Graph.PathEncoding
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FlagCounts
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskOperations
import Solution.Machines.MaskRanks
import Solution.Machines.NaturalComparison
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Read labels spanning two or more connectors, optionally requiring two terminal attachments. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

@[expose] def Graph.chainCandidates (G : Graph) (F J X : Edges G) (terminalOnly : Bool) : Edges G :=
  X.filter fun e => 2 ≤ (G.route (F ∪ J) e ∩ J).card ∧ (terminalOnly = true → G.localTerminals F e)

private noncomputable def routeOnChain : Machine :=
  ((Machine.frameField 0).pairOutput ((Machine.frameField 1).pairOutput
    ((Machine.frameField 3).pairOutput (Machine.frameField 6)))).compose Machine.pathMaskAt

private theorem runs_routeOnChain (G : Graph) (F J : Edges G) (r : V G) (e : E G) :
    routeOnChain.runs (endpointNumbersInput G F J r (G.ends e).1 (G.ends e).2)
      (setWord (G.route (F ∪ J) e)) := by
  let u := (G.ends e).1
  let v := (G.ends e).2
  let w := endpointNumbersInput G F J r u v
  let fields := [List.replicate u.val true,List.replicate v.val true,List.replicate r.val true,
    graphWord G,setWord F,setWord J,setWord (F ∪ J)]
  have hu := Machine.runs_frameField fields [] 0 (by simp [fields])
  have hv := Machine.runs_frameField fields [] 1 (by simp [fields])
  have hg := Machine.runs_frameField fields [] 3 (by simp [fields])
  have ht := Machine.runs_frameField fields [] 6 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate u.val true) at hu
  change (Machine.frameField 1).runs w (List.replicate v.val true) at hv
  change (Machine.frameField 3).runs w (graphWord G) at hg
  change (Machine.frameField 6).runs w (setWord (F ∪ J)) at ht
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hu
    (Machine.runs_pairOutput _ _ w _ _ hv (Machine.runs_pairOutput _ _ w _ _ hg ht)))
    (Machine.runs_pathMaskAt G (F ∪ J) u v)

private noncomputable def longOnChain : Machine :=
  let paid := (routeOnChain.pairOutput (Machine.frameField 5)).compose (Machine.zipMasks Bool.and)
  let number := paid.compose Machine.countFlags
  ((number.pairOutput (Machine.constantOutput (natWord 2))).compose Machine.lessNat).negateBit

private theorem runs_longOnChain (G : Graph) (F J : Edges G) (r : V G) (e : E G) :
    longOnChain.runs (endpointNumbersInput G F J r (G.ends e).1 (G.ends e).2)
      [decide (2 ≤ (G.route (F ∪ J) e ∩ J).card)] := by
  let A := G.route (F ∪ J) e
  let u := (G.ends e).1
  let v := (G.ends e).2
  let w := endpointNumbersInput G F J r u v
  let fields := [List.replicate u.val true,List.replicate v.val true,List.replicate r.val true,
    graphWord G,setWord F,setWord J,setWord (F ∪ J)]
  have hj := Machine.runs_frameField fields [] 5 (by simp [fields])
  change (Machine.frameField 5).runs w (setWord J) at hj
  have hz := Machine.runs_zipMasks Bool.and (setWord A) (setWord J) (by simp [setWord])
  rw [zipMasks_setWord Bool.and A J (A ∩ J) (by simp [Bool.decide_and])] at hz
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ (runs_routeOnChain G F J r e) hj) hz
  have hn := Machine.runs_countFlags (setWord (A ∩ J))
  rw [setWord_countP] at hn
  have hN := Machine.runs_compose _ _ _ _ _ h hn
  have hcmp := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hN
    (Machine.runs_constantOutput (natWord 2) w)) (Machine.runs_lessNat (A ∩ J).card 2)
  simpa only [longOnChain,← decide_not,not_lt] using Machine.runs_negateBit _ hcmp

private noncomputable def terminalOnChain : Machine :=
  let graph := Machine.frameField 3
  let edges := Machine.frameField 4
  let degree (i : ℕ) := ((Machine.frameField i).pairOutput (graph.pairOutput edges)).compose Machine.degreeAtMostOne
  (degree 0).andQuery (degree 1)

private theorem runs_terminalOnChain (G : Graph) (F J : Edges G) (r : V G) (e : E G) :
    terminalOnChain.runs (endpointNumbersInput G F J r (G.ends e).1 (G.ends e).2)
      [decide (G.localTerminals F e)] := by
  let u := (G.ends e).1
  let v := (G.ends e).2
  let w := endpointNumbersInput G F J r u v
  let fields := [List.replicate u.val true,List.replicate v.val true,List.replicate r.val true,
    graphWord G,setWord F,setWord J,setWord (F ∪ J)]
  have hu := Machine.runs_frameField fields [] 0 (by simp [fields])
  have hv := Machine.runs_frameField fields [] 1 (by simp [fields])
  have hg := Machine.runs_frameField fields [] 3 (by simp [fields])
  have hf := Machine.runs_frameField fields [] 4 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate u.val true) at hu
  change (Machine.frameField 1).runs w (List.replicate v.val true) at hv
  change (Machine.frameField 3).runs w (graphWord G) at hg
  change (Machine.frameField 4).runs w (setWord F) at hf
  have hF := Machine.runs_pairOutput _ _ w _ _ hg hf
  have hU := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hu hF) (Machine.runs_degreeAtMostOne G F u)
  have hV := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hv hF) (Machine.runs_degreeAtMostOne G F v)
  have h := Machine.runs_andQuery _ _ hU hV
  rw [← Bool.decide_and,show decide (G.degree F u ≤ 1 ∧ G.degree F v ≤ 1) = decide (G.localTerminals F e)
    from decide_eq_decide.mpr Iff.rfl] at h
  exact h

private noncomputable def chainCandidateBit (terminalOnly : Bool) : Machine :=
  let e := Machine.frameField 0
  let c := Machine.frameField 1
  let X := Machine.dropFrameFields 2
  let selected := (e.pairOutput X).compose Machine.bitAt
  let ends := (e.pairOutput c).compose Machine.chainEndpointsAt
  let long := ends.compose longOnChain
  let regular := if terminalOnly then ends.compose terminalOnChain else Machine.constantOutput [true]
  selected.andQuery (long.andQuery regular)

private theorem runs_chainCandidateBit (G : Graph) (F J X : Edges G) (r : V G) (terminalOnly : Bool) (e : E G) :
    (chainCandidateBit terminalOnly).runs (frameFields [List.replicate e.val true,chainContextWord G F J r] (setWord X))
      [decide (e ∈ G.chainCandidates F J X terminalOnly)] := by
  let fields := [List.replicate e.val true,chainContextWord G F J r]
  let w := frameFields fields (setWord X)
  have he := Machine.runs_frameField fields (setWord X) 0 (by simp [fields])
  have hc := Machine.runs_frameField fields (setWord X) 1 (by simp [fields])
  have hx := Machine.runs_dropFrameFields fields (setWord X) 2 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate e.val true) at he
  change (Machine.frameField 1).runs w (chainContextWord G F J r) at hc
  change (Machine.dropFrameFields 2).runs w (setWord X) at hx
  have hb := Machine.runs_bitAt (setWord X) e.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
  have hS := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hx) hb
  have hend := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hc) (Machine.runs_chainEndpointsAt G F J r e)
  have hL := Machine.runs_compose _ _ _ _ _ hend (runs_longOnChain G F J r e)
  have hR := Machine.runs_compose _ _ _ _ _ hend (runs_terminalOnChain G F J r e)
  cases terminalOnly
  · simpa only [chainCandidateBit,Graph.chainCandidates,mem_filter,Bool.false_eq_true,ite_false,
      false_implies,and_true,Bool.and_true,← Bool.decide_and] using
        Machine.runs_andQuery _ _ hS (Machine.runs_andQuery _ _ hL (Machine.runs_constantOutput [true] w))
  · simpa only [chainCandidateBit,Graph.chainCandidates,mem_filter,ite_true,true_implies,← Bool.decide_and] using
      Machine.runs_andQuery _ _ hS (Machine.runs_andQuery _ _ hL hR)

noncomputable def Machine.chainCandidateMask (terminalOnly : Bool) : Machine :=
  let count := Machine.keepFrameContext.compose Machine.longContextCount
  (count.pairOutput Machine.identityWord).compose (Machine.indexedBatch (chainCandidateBit terminalOnly))

theorem Machine.runs_chainCandidateMask (G : Graph) (F J X : Edges G) (r : V G) (terminalOnly : Bool) :
    (Machine.chainCandidateMask terminalOnly).runs (frameWord (chainContextWord G F J r) (setWord X))
      (setWord (G.chainCandidates F J X terminalOnly)) := by
  let c := chainContextWord G F J r
  let w := frameWord c (setWord X)
  have hm := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext c (setWord X)) (Machine.runs_longContextCount G F J r)
  have h := Machine.runs_indexedBatch (chainCandidateBit terminalOnly) G.m w _ (runs_chainCandidateBit G F J X r terminalOnly)
  rw [flatten_ofFn_singleton] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hm (Machine.runs_identityWord w)) h

end WeightedECSS
