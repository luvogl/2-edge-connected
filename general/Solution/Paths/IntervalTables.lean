module

public import Solution.Paths.EndpointNumbers
public import Solution.Paths.LongIntervals
import Solution.Graph.DegreeEncoding
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskFamilies
import Solution.Machines.RationalComparison
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Solution.Optimization.ResidueTest

/-! Encode interval endpoints and their incidence masks over a fixed unary range. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

@[expose] def numbersRow (lo hi : ℕ) : Word := frameWord (ratWord lo) (ratWord hi)

@[expose] def intervalNumbersTable {m : ℕ} (lo hi : Fin m → ℕ) : Word :=
  wordBatch (List.ofFn fun e => numbersRow (lo e) (hi e))

noncomputable def Machine.intervalContains : Machine :=
  let p := (Machine.frameField 0).compose Machine.unaryRat
  let lo := Machine.frameField 1
  let hi := Machine.dropFrameFields 2
  let begins := (lo.concatOutput p).compose Machine.lessRat
  let past := (hi.concatOutput p).compose Machine.lessRat
  begins.andQuery past.negateBit

theorem Machine.runs_intervalContains (lo hi : ℕ) {w : ℕ} (p : Fin w) :
    Machine.intervalContains.runs (frameWord (List.replicate p.val true) (numbersRow lo hi))
      [decide (p.val ∈ Ioc lo hi)] := by
  let fields := [List.replicate p.val true,ratWord lo]
  let x := frameWord (List.replicate p.val true) (numbersRow lo hi)
  have hp := Machine.runs_frameField fields (ratWord hi) 0 (by simp [fields])
  have hl := Machine.runs_frameField fields (ratWord hi) 1 (by simp [fields])
  have hh := Machine.runs_dropFrameFields fields (ratWord hi) 2 (by simp [fields])
  change (Machine.frameField 0).runs x (List.replicate p.val true) at hp
  change (Machine.frameField 1).runs x (ratWord lo) at hl
  change (Machine.dropFrameFields 2).runs x (ratWord hi) at hh
  have hP := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_unaryRat p.val)
  have hL := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ x _ _ hl hP) (Machine.runs_lessRat lo p.val)
  have hH := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ x _ _ hh hP) (Machine.runs_lessRat hi p.val)
  have h := Machine.runs_andQuery _ _ hL (Machine.runs_negateBit _ hH)
  have he : (((lo : ℚ) < p.val) ∧ ¬ ((hi : ℚ) < p.val)) ↔ p.val ∈ Ioc lo hi := by
    simp only [mem_Ioc,not_lt]
    exact_mod_cast (Iff.rfl : lo < p.val ∧ p.val ≤ hi ↔ lo < p.val ∧ p.val ≤ hi)
  simp only [← decide_not,← Bool.decide_and,he] at h
  exact h

private noncomputable def intervalMaskRow : Machine := Machine.indexedBatch Machine.intervalContains

private theorem runs_intervalMaskRow {m : ℕ} (w : ℕ) (lo hi : Fin m → ℕ) (e : Fin m) :
    intervalMaskRow.runs (frameWord (List.replicate w true) (numbersRow (lo e) (hi e))) (setWord (intervalMask w lo hi e)) := by
  have h := Machine.runs_indexedBatch Machine.intervalContains w (numbersRow (lo e) (hi e))
    (fun p => [decide (p.val ∈ Ioc (lo e) (hi e))]) (Machine.runs_intervalContains _ _)
  rw [flatten_ofFn_singleton] at h
  have heq : (List.ofFn fun p : Fin w => decide (p.val ∈ Ioc (lo e) (hi e))) = setWord (intervalMask w lo hi e) := by
    unfold setWord
    apply congrArg List.ofFn
    funext p
    exact decide_eq_decide.mpr (by simp [intervalMask,interval])
  rwa [heq] at h

private noncomputable def intervalTableRow : Machine :=
  let label := Machine.frameField 0
  let width := Machine.frameField 1
  let row := (label.pairOutput (Machine.dropFrameFields 2)).compose Machine.batchAt
  ((width.pairOutput row).compose intervalMaskRow).compose Machine.frameEntry

private theorem runs_intervalTableRow {m : ℕ} (w : ℕ) (lo hi : Fin m → ℕ) (e : Fin m) :
    intervalTableRow.runs (frameFields [List.replicate e.val true,List.replicate w true] (intervalNumbersTable lo hi))
      (batchEntryWord (setWord (intervalMask w lo hi e))) := by
  let fields := [List.replicate e.val true,List.replicate w true]
  let t := intervalNumbersTable lo hi
  let x := frameFields fields t
  have he := Machine.runs_frameField fields t 0 (by simp [fields])
  have hw := Machine.runs_frameField fields t 1 (by simp [fields])
  have ht := Machine.runs_dropFrameFields fields t 2 (by simp [fields])
  change (Machine.frameField 0).runs x (List.replicate e.val true) at he
  change (Machine.frameField 1).runs x (List.replicate w true) at hw
  change (Machine.dropFrameFields 2).runs x t at ht
  have hb := Machine.runs_batchAt (List.ofFn fun e => numbersRow (lo e) (hi e)) e.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hb
  have hr := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ he ht) hb
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hw hr) (runs_intervalMaskRow w lo hi e)
  exact Machine.runs_compose _ _ _ _ _ h (by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (setWord (intervalMask w lo hi e)))

noncomputable def Machine.intervalMaskTable : Machine := Machine.indexedBatch intervalTableRow

theorem Machine.runs_intervalMaskTable {m : ℕ} (w : ℕ) (lo hi : Fin m → ℕ) :
    Machine.intervalMaskTable.runs (frameFields [List.replicate m true,List.replicate w true] (intervalNumbersTable lo hi))
      (maskFamilyWord (intervalMask w lo hi)) := by
  have h := Machine.runs_indexedBatch intervalTableRow m (frameWord (List.replicate w true) (intervalNumbersTable lo hi))
    (fun e => batchEntryWord (setWord (intervalMask w lo hi e))) (runs_intervalTableRow w lo hi)
  simpa only [Machine.intervalMaskTable,maskFamilyWord,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def,
    frameFields,List.foldr_cons,List.foldr_nil] using h

noncomputable def Machine.chainEndpointsAt : Machine :=
  let graph := Machine.frameField 2
  let e := Machine.frameField 0
  let endpoints := (e.pairOutput graph).compose Machine.edgeEndpointsAt
  let u := endpoints.compose Machine.keepFrameContext
  let v := endpoints.compose Machine.takeFramePayload
  let ctx := Machine.takeFramePayload
  u.pairOutput (v.pairOutput ctx)

theorem Machine.runs_chainEndpointsAt (G : Graph) (F J : Edges G) (r : V G) (e : E G) :
    Machine.chainEndpointsAt.runs (frameWord (List.replicate e.val true) (chainContextWord G F J r))
      (endpointNumbersInput G F J r (G.ends e).1 (G.ends e).2) := by
  let c := chainContextWord G F J r
  let l := List.replicate e.val true
  let x := frameWord l c
  let fields := [l,List.replicate r.val true,graphWord G,setWord F,setWord J,setWord (F ∪ J)]
  have hg := Machine.runs_frameField fields [] 2 (by simp [fields])
  change (Machine.frameField 2).runs x (graphWord G) at hg
  have he := Machine.runs_frameField fields [] 0 (by simp [fields])
  change (Machine.frameField 0).runs x l at he
  have hc := Machine.runs_takeFramePayload l c
  have hend := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ he hg) (Machine.runs_edgeEndpointsAt G e)
  let u := List.replicate (G.ends e).1.val true
  let v := List.replicate (G.ends e).2.val true
  have hu := Machine.runs_compose _ _ _ _ _ hend (Machine.runs_keepFrameContext u v)
  have hv := Machine.runs_compose _ _ _ _ _ hend (Machine.runs_takeFramePayload u v)
  exact Machine.runs_pairOutput _ _ x _ _ hu (Machine.runs_pairOutput _ _ x _ _ hv hc)

private noncomputable def chainLabelNumbers (expanded : Bool) : Machine :=
  Machine.chainEndpointsAt.compose ((Machine.endpointNumbers expanded).compose Machine.frameEntry)

private theorem runs_chainLabelNumbers (G : Graph) {F J : Edges G} {r : V G} (hT : G.tree (F ∪ J))
    (hO : G.ChainOrder (F ∪ J) r) (expanded : Bool) (e : E G) :
    (chainLabelNumbers expanded).runs (frameWord (List.replicate e.val true) (chainContextWord G F J r))
      (batchEntryWord (numbersRow (G.longLeft F J r expanded e) (G.longRight F J r expanded e))) := by
  have hn := Machine.runs_endpointNumbers G hT hO expanded e
  let out := numbersRow (G.longLeft F J r expanded e) (G.longRight F J r expanded e)
  have hf : Machine.frameEntry.runs out (batchEntryWord out) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry out
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_chainEndpointsAt G F J r e) (Machine.runs_compose _ _ _ _ _ hn hf)

noncomputable def Machine.chainNumbersTable (expanded : Bool) : Machine :=
  (((Machine.frameField 1).compose Machine.edgeCount).pairOutput Machine.identityWord).compose
    (Machine.indexedBatch (chainLabelNumbers expanded))

theorem Machine.runs_chainNumbersTable (G : Graph) {F J : Edges G} {r : V G} (hT : G.tree (F ∪ J))
    (hO : G.ChainOrder (F ∪ J) r) (expanded : Bool) :
    (Machine.chainNumbersTable expanded).runs (chainContextWord G F J r)
      (intervalNumbersTable (G.longLeft F J r expanded) (G.longRight F J r expanded)) := by
  let fields := [List.replicate r.val true,graphWord G,setWord F,setWord J,setWord (F ∪ J)]
  let w := chainContextWord G F J r
  have hg := Machine.runs_frameField fields [] 1 (by simp [fields])
  change (Machine.frameField 1).runs w (graphWord G) at hg
  have hn := Machine.runs_edgeCount G []
  rw [List.append_nil] at hn
  have hc := Machine.runs_compose _ _ _ _ _ hg hn
  have h := Machine.runs_indexedBatch (chainLabelNumbers expanded) G.m w _ (runs_chainLabelNumbers G hT hO expanded)
  have hb := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hc (Machine.runs_identityWord w)) h
  simpa only [Machine.chainNumbersTable,intervalNumbersTable,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def] using hb

end WeightedECSS
