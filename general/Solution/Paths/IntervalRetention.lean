module

public import Solution.Paths.IntervalTables
public import Solution.Paths.LongCoverage
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.MaskCover
import Solution.Machines.UnaryArithmetic

/-! Read the interval table and run the fixed-width deletion pass. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

open Graph

noncomputable def Machine.longContextCount : Machine := (Machine.frameField 1).compose Machine.edgeCount

theorem Machine.runs_longContextCount (G : Graph) (F J : Edges G) (r : V G) :
    Machine.longContextCount.runs (chainContextWord G F J r) (List.replicate G.m true) := by
  let fields := [List.replicate r.val true,graphWord G,setWord F,setWord J,setWord (F ∪ J)]
  have hg := Machine.runs_frameField fields [] 1 (by simp [fields])
  change (Machine.frameField 1).runs (chainContextWord G F J r) (graphWord G) at hg
  have hn := Machine.runs_edgeCount G []
  rw [List.append_nil] at hn
  exact Machine.runs_compose _ _ _ _ _ hg hn

noncomputable def Machine.longContextWidth : Machine := Machine.longContextCount.compose (Machine.unaryLengthAffine 2 2)

theorem Machine.runs_longContextWidth (G : Graph) (F J : Edges G) (r : V G) :
    Machine.longContextWidth.runs (chainContextWord G F J r) (List.replicate G.longWidth true) := by
  have h := Machine.runs_unaryLengthAffine 2 2 (List.replicate G.m true)
  simp only [List.length_replicate,mul_comm G.m 2,Graph.longWidth] at h ⊢
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_longContextCount G F J r) h

noncomputable def Machine.retainedIntervals (expanded : Bool) : Machine :=
  let ctx := Machine.keepFrameContext
  let m := ctx.compose Machine.longContextCount
  let w := ctx.compose Machine.longContextWidth
  let nums := ctx.compose (Machine.chainNumbersTable expanded)
  let rows := (m.pairOutput (w.pairOutput nums)).compose Machine.intervalMaskTable
  (m.pairOutput (w.pairOutput (rows.pairOutput Machine.takeFramePayload))).compose Machine.minimalMaskCover

theorem Machine.runs_retainedIntervals (G : Graph) {F J : Edges G} (X : Edges G) {r : V G}
    (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r) (expanded : Bool) :
    (Machine.retainedIntervals expanded).runs (frameWord (chainContextWord G F J r) (setWord X))
      (setWord (G.retainedLongLabels F J X r expanded)) := by
  let c := chainContextWord G F J r
  let x := frameWord c (setWord X)
  let lo := G.longLeft F J r expanded
  let hi := G.longRight F J r expanded
  have hc := Machine.runs_keepFrameContext c (setWord X)
  have hx := Machine.runs_takeFramePayload c (setWord X)
  have hm := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_longContextCount G F J r)
  have hw := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_longContextWidth G F J r)
  have hn := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_chainNumbersTable G hT hO expanded)
  have hr := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hm
    (Machine.runs_pairOutput _ _ x _ _ hw hn)) (Machine.runs_intervalMaskTable G.longWidth lo hi)
  have h := Machine.runs_pairOutput _ _ x _ _ hm (Machine.runs_pairOutput _ _ x _ _ hw
    (Machine.runs_pairOutput _ _ x _ _ hr hx))
  exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_minimalMaskCover (intervalMask G.longWidth lo hi) X)

end WeightedECSS
