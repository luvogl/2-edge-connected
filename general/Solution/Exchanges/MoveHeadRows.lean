module

public import Solution.Exchanges.MoveEquationEncoding
public import Solution.Graph.ArcEncoding
import Solution.Graph.BidirectedIndex
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FlagCounts
public import Solution.Machines.FrameFields
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.NaturalComparison
import Solution.Machines.UnaryLookups
import Mathlib.Tactic

/-! Emit the head equations from the endpoint table of the bidirected graph. -/

public section
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private def headMatches : Machine :=
  let e := Machine.frameField 0
  let v := Machine.frameField 1
  let table := Machine.dropFrameFields 2
  let row := (e.pairOutput table).compose Machine.batchAt
  let head := row.compose Machine.takeFramePayload
  ((v.compose Machine.countFlags).pairOutput (head.compose Machine.countFlags)).compose Machine.equalNat

private theorem runs_headMatches (G : Graph) (v : V G) (e : Fin (G.m+G.m)) :
    headMatches.runs (frameFields [List.replicate e.val true,List.replicate v.val true]
      (wordBatch ((arcOrder G).map (endpointFrame G))))
      [decide ((G.arcEnds (G.bidirectedArc e)).2 = v)] := by
  let entries := (arcOrder G).map (endpointFrame G)
  let table := wordBatch entries
  let fields := [List.replicate e.val true,List.replicate v.val true]
  let w := frameFields fields table
  have he := Machine.runs_frameField fields table 0 (by simp [fields])
  have hv := Machine.runs_frameField fields table 1 (by simp [fields])
  have ht := Machine.runs_dropFrameFields fields table 2 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate e.val true) at he
  change (Machine.frameField 1).runs w (List.replicate v.val true) at hv
  change (Machine.dropFrameFields 2).runs w table at ht
  have hidx : e.val < entries.length := by simpa only [entries,List.length_map,arcOrder_length] using e.isLt
  have hj := Machine.runs_batchAt entries e.val hidx
  have horder : arcOrder G = List.ofFn G.bidirectedArc := by
    simpa only [arcOrder,id_eq,Function.id_comp] using (G.ofFn_bidirectedArc id).symm
  have heq : entries[e.val] = endpointFrame G (G.bidirectedArc e) := by
    simp only [entries,List.getElem_map,horder,List.getElem_ofFn,Fin.eta]
  rw [heq] at hj
  have hrow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he ht) hj
  let a := G.bidirectedArc e
  have hh := Machine.runs_compose _ _ _ _ _ hrow
    (Machine.runs_takeFramePayload (List.replicate (G.arcEnds a).1.val true) (List.replicate (G.arcEnds a).2.val true))
  have hv' := Machine.runs_countFlags (List.replicate v.val true)
  have hh' := Machine.runs_countFlags (List.replicate (G.arcEnds a).2.val true)
  simp only [List.countP_replicate,id_eq,ite_true] at hv' hh'
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _
    (Machine.runs_compose _ _ _ _ _ hv hv') (Machine.runs_compose _ _ _ _ _ hh hh'))
    (Machine.runs_equalNat v.val (G.arcEnds a).2.val)
  have hbit : decide (v.val = (G.arcEnds a).2.val) = decide ((G.arcEnds a).2 = v) :=
    decide_eq_decide.mpr ⟨fun h => Fin.ext h.symm,fun h => congrArg Fin.val h.symm⟩
  rw [hbit] at h
  exact h

private def moveHeadMask : Machine :=
  let v := Machine.frameField 0
  let m := Machine.frameField 1
  let table := Machine.dropFrameFields 2
  (m.pairOutput (v.pairOutput table)).compose (Machine.indexedBatch headMatches)

private theorem runs_moveHeadMask (G : Graph) (v : V G) :
    moveHeadMask.runs (frameFields [List.replicate v.val true,List.replicate (G.m+G.m) true]
      (wordBatch ((arcOrder G).map (endpointFrame G))))
      (List.ofFn fun e : Fin (G.m+G.m) => decide ((G.arcEnds (G.bidirectedArc e)).2 = v)) := by
  let table := wordBatch ((arcOrder G).map (endpointFrame G))
  let fields := [List.replicate v.val true,List.replicate (G.m+G.m) true]
  let w := frameFields fields table
  have hv := Machine.runs_frameField fields table 0 (by simp [fields])
  have hm := Machine.runs_frameField fields table 1 (by simp [fields])
  have ht := Machine.runs_dropFrameFields fields table 2 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate v.val true) at hv
  change (Machine.frameField 1).runs w (List.replicate (G.m+G.m) true) at hm
  change (Machine.dropFrameFields 2).runs w table at ht
  have h := Machine.runs_indexedBatch headMatches (G.m+G.m) (frameWord (List.replicate v.val true) table)
    _ (runs_headMatches G v)
  rw [flatten_ofFn_singleton] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hm (Machine.runs_pairOutput _ _ w _ _ hv ht)) h

@[expose] def headRowsInput (G : Graph) (r : V G) (k : ℕ) : Word :=
  frameFields [List.replicate (k-(G.m+G.m)) true,List.replicate (G.m+G.m) true,
    wordBatch ((arcOrder G).map (endpointFrame G))] (natWord r.val)

private def moveHeadRow : Machine :=
  let v := Machine.frameField 0
  let pad := Machine.frameField 1
  let m := Machine.frameField 2
  let table := Machine.frameField 3
  let r := Machine.dropFrameFields 4
  let vValue := v.compose Machine.countFlags
  let atRoot := (vValue.pairOutput r).compose Machine.equalNat
  let rhs := atRoot.chooseQuery (Machine.constantWord (ratWord 0)) (Machine.constantWord (ratWord 2))
  let mask := (v.pairOutput (m.pairOutput table)).compose moveHeadMask
  (pad.pairOutput (rhs.pairOutput mask)).compose Machine.moveEquation

private theorem runs_moveHeadRow (G : Graph) (r v : V G) (k : ℕ) :
    moveHeadRow.runs (frameWord (List.replicate v.val true) (headRowsInput G r k))
      ((G.moveEquation k (fun e => decide ((G.arcEnds (G.bidirectedArc e)).2 = v)) (if v = r then 0 else 2)).flatMap
        RationalLP.rowWord) := by
  let vv := List.replicate v.val true
  let pad := List.replicate (k-(G.m+G.m)) true
  let m := List.replicate (G.m+G.m) true
  let table := wordBatch ((arcOrder G).map (endpointFrame G))
  let fields := [vv,pad,m,table]
  let w := frameFields fields (natWord r.val)
  have hv := Machine.runs_frameField fields (natWord r.val) 0 (by simp [fields])
  have hp := Machine.runs_frameField fields (natWord r.val) 1 (by simp [fields])
  have hm := Machine.runs_frameField fields (natWord r.val) 2 (by simp [fields])
  have ht := Machine.runs_frameField fields (natWord r.val) 3 (by simp [fields])
  have hr := Machine.runs_dropFrameFields fields (natWord r.val) 4 (by simp [fields])
  change (Machine.frameField 0).runs w vv at hv
  change (Machine.frameField 1).runs w pad at hp
  change (Machine.frameField 2).runs w m at hm
  change (Machine.frameField 3).runs w table at ht
  change (Machine.dropFrameFields 4).runs w (natWord r.val) at hr
  have ht' := Machine.runs_countFlags vv
  simp only [vv,List.countP_replicate,id_eq,ite_true] at ht'
  have hv' := Machine.runs_compose _ _ _ _ _ hv ht'
  have hroot := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hv' hr)
    (Machine.runs_equalNat v.val r.val)
  rw [show decide (v.val = r.val) = decide (v = r) from
    decide_eq_decide.mpr ⟨Fin.ext,congrArg Fin.val⟩] at hroot
  have hR : (((((Machine.frameField 0).compose Machine.countFlags).pairOutput (Machine.dropFrameFields 4)).compose
      Machine.equalNat).chooseQuery (Machine.constantWord (ratWord 0)) (Machine.constantWord (ratWord 2))).runs
      w (ratWord (if v = r then 0 else 2)) := Machine.runs_chooseQuery _ _ _ hroot
    (fun h => by simp only [ite_eq_left (of_decide_eq_true h)]; exact Machine.runs_constantWord w (ratWord 0))
    (fun h => by simp only [ite_eq_right (of_decide_eq_false h)]; exact Machine.runs_constantWord w (ratWord 2))
  have hMask := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hv
    (Machine.runs_pairOutput _ _ w _ _ hm ht)) (runs_moveHeadMask G v)
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hp (Machine.runs_pairOutput _ _ w _ _ hR hMask))
    (Machine.runs_moveEquation G k _ _)

def Machine.moveHeadRows : Machine := Machine.indexedBatch moveHeadRow

theorem Machine.runs_moveHeadRows (G : Graph) (r : V G) (k : ℕ) :
    Machine.moveHeadRows.runs (frameWord (List.replicate G.n true) (headRowsInput G r k))
      (List.flatMap RationalLP.rowWord ((List.finRange G.n).flatMap (fun v =>
        G.moveEquation k (fun e => decide ((G.arcEnds (G.bidirectedArc e)).2 = v)) (if v = r then 0 else 2)))) := by
  have h := Machine.runs_indexedBatch moveHeadRow G.n (headRowsInput G r k) _ (runs_moveHeadRow G r · k)
  simpa only [Machine.moveHeadRows,List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq,List.flatMap_assoc,
    Function.comp_def] using h

end WeightedECSS
