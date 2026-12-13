module

public import Solution.Graph.ArcEncoding
import Solution.Graph.Connectivity
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FlagCounts
public import Solution.Machines.FrameFields
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskRanks
import Solution.Machines.NaturalComparison
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Read labelled endpoints and count path edges crossing a singleton. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

noncomputable def Machine.edgeEndpointsAt : Machine :=
  (Machine.keepFrameContext.pairOutput (Machine.takeFramePayload.compose Machine.arcEndpointTable)).compose
    Machine.batchAt

theorem Machine.runs_edgeEndpointsAt (G : Graph) (e : E G) :
    Machine.edgeEndpointsAt.runs (frameWord (List.replicate e.val true) (graphWord G))
      (frameWord (List.replicate (G.ends e).1.val true) (List.replicate (G.ends e).2.val true)) := by
  let i := List.replicate e.val true
  let rows := (arcOrder G).map (endpointFrame G)
  have ht := Machine.runs_arcEndpointTable G []
  rw [List.append_nil] at ht
  have hrows := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload i (graphWord G)) ht
  have hr := Machine.runs_batchAt rows e.val (by simp [rows,arcOrder_length]; omega)
  rw [show rows[e.val]'(by simp [rows,arcOrder_length]; omega) = endpointFrame G (e,false) by
    exact arcEndpointAt_edge G e] at hr
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_keepFrameContext i (graphWord G)) hrows) hr

private noncomputable def unaryWithEnd (m : Machine) : Machine :=
  m.concatOutput (Machine.mapWord (fun _ => []) [false])

private theorem runs_unaryWithEnd (m : Machine) {w : Word} {n : ℕ}
    (h : m.runs w (List.replicate n true)) : (unaryWithEnd m).runs w (unaryIndexWord n) := by
  have hb := Machine.runs_mapWord (fun _ => []) [false] w
  rw [show w.flatMap (fun _ => ([] : Word)) = [] by simp, List.nil_append] at hb
  exact Machine.runs_concatOutput _ _ _ _ _ h hb

private noncomputable def degreeBit : Machine :=
  let label := Machine.frameField 0
  let vertex := Machine.frameField 1
  let graph := Machine.frameField 2
  let selected := (label.pairOutput (Machine.dropFrameFields 3)).compose Machine.bitAt
  let endpoint := (label.pairOutput graph).compose Machine.edgeEndpointsAt
  let left := unaryWithEnd (endpoint.compose Machine.keepFrameContext)
  let right := unaryWithEnd (endpoint.compose Machine.takeFramePayload)
  let v := unaryWithEnd vertex
  selected.andQuery (Machine.combineBits Bool.xor (left.equalUnaryQuery v) (right.equalUnaryQuery v))

private theorem runs_degreeBit (G : Graph) (P : Edges G) (v : V G) (e : E G) :
    degreeBit.runs (frameFields [List.replicate e.val true,List.replicate v.val true,graphWord G] (setWord P))
      [decide (e ∈ G.cut P {v})] := by
  let fields := [List.replicate e.val true,List.replicate v.val true,graphWord G]
  let w := frameFields fields (setWord P)
  have he := Machine.runs_frameField fields (setWord P) 0 (by simp [fields])
  have hv := Machine.runs_frameField fields (setWord P) 1 (by simp [fields])
  have hg := Machine.runs_frameField fields (setWord P) 2 (by simp [fields])
  have hp := Machine.runs_dropFrameFields fields (setWord P) 3 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate e.val true) at he
  change (Machine.frameField 1).runs w (List.replicate v.val true) at hv
  change (Machine.frameField 2).runs w (graphWord G) at hg
  change (Machine.dropFrameFields 3).runs w (setWord P) at hp
  have hbit := Machine.runs_bitAt (setWord P) e.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hbit
  have hsel := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hp) hbit
  have hends := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hg)
    (Machine.runs_edgeEndpointsAt G e)
  let l := List.replicate (G.ends e).1.val true
  let r := List.replicate (G.ends e).2.val true
  have hl := runs_unaryWithEnd _ (Machine.runs_compose _ _ _ _ _ hends (Machine.runs_keepFrameContext l r))
  have hr := runs_unaryWithEnd _ (Machine.runs_compose _ _ _ _ _ hends (Machine.runs_takeFramePayload l r))
  have hv' := runs_unaryWithEnd _ hv
  have hl' := Machine.runs_equalUnaryQuery _ _ hl hv'
  have hr' := Machine.runs_equalUnaryQuery _ _ hr hv'
  have h := Machine.runs_andQuery _ _ hsel (Machine.runs_combineBits Bool.xor _ _ hl' hr')
  have hbool : (decide (e ∈ P) && Bool.xor (decide ((G.ends e).1.val = v.val))
        (decide ((G.ends e).2.val = v.val))) = decide (e ∈ G.cut P {v}) := by
    by_cases hL : (G.ends e).1 = v <;> by_cases hR : (G.ends e).2 = v <;>
      simp [G.mem_cut_iff, Fin.val_inj, hL, hR]
  rw [hbool] at h
  exact h

noncomputable def Machine.degreeOnMask : Machine :=
  let count := (Machine.frameField 1).compose Machine.edgeCount
  (count.pairOutput Machine.identityWord).compose ((Machine.indexedBatch degreeBit).compose Machine.countFlags)

theorem Machine.runs_degreeOnMask (G : Graph) (P : Edges G) (v : V G) :
    Machine.degreeOnMask.runs (frameFields [List.replicate v.val true,graphWord G] (setWord P))
      (natWord (G.degree P v)) := by
  let fields := [List.replicate v.val true,graphWord G]
  let w := frameFields fields (setWord P)
  have hg := Machine.runs_frameField fields (setWord P) 1 (by simp [fields])
  change (Machine.frameField 1).runs w (graphWord G) at hg
  have hn := Machine.runs_edgeCount G []
  rw [List.append_nil] at hn
  have hc := Machine.runs_compose _ _ _ _ _ hg hn
  have hb := Machine.runs_indexedBatch degreeBit G.m w (fun e => [decide (e ∈ G.cut P {v})])
    (runs_degreeBit G P v)
  rw [flatten_ofFn_singleton] at hb
  change (Machine.indexedBatch degreeBit).runs (frameWord (List.replicate G.m true) w) (setWord (G.cut P {v})) at hb
  have hf := Machine.runs_countFlags (setWord (G.cut P {v}))
  rw [setWord_countP] at hf
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hc (Machine.runs_identityWord w))
    (Machine.runs_compose _ _ _ _ _ hb hf)

noncomputable def Machine.degreeAtMostOne : Machine :=
  (Machine.degreeOnMask.pairOutput (Machine.mapWord (fun _ => []) (natWord 2))).compose Machine.lessNat

theorem Machine.runs_degreeAtMostOne (G : Graph) (P : Edges G) (v : V G) :
    Machine.degreeAtMostOne.runs (frameFields [List.replicate v.val true,graphWord G] (setWord P))
      [decide (G.degree P v ≤ 1)] := by
  let w := frameFields [List.replicate v.val true,graphWord G] (setWord P)
  have htwo := Machine.runs_mapWord (fun _ => []) (natWord 2) w
  rw [show w.flatMap (fun _ => ([] : Word)) = [] by simp, List.nil_append] at htwo
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ (Machine.runs_degreeOnMask G P v) htwo)
    (Machine.runs_lessNat (G.degree P v) 2)
  simpa only [Machine.degreeAtMostOne,Nat.lt_succ_iff] using h

end WeightedECSS
