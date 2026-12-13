module

public import Solution.Ascending.ResetInput
import Solution.Optimization.RationalArithmetic
import Solution.Machines.RationalComparison
import Solution.Machines.IndexedBatches
import Solution.Machines.FrameOperations
import Solution.Machines.Conditional
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Solution.Machines.Composition
import Mathlib.Tactic

/-! Read the rational pending mass in each band and multiply it by that
band's upper price. These scores determine the best reset residue. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS
open Graph

private noncomputable def pendingEntry : Machine :=
  let first := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let guides := rest.compose (rest.compose rest)
  let count := rest.compose first
  let appended := (count.pairOutput guides).compose Machine.dropRatWords
  let g := (first.pairOutput guides).compose Machine.ratWordAt
  let d := (first.pairOutput appended).compose Machine.ratWordAt
  let threshold := rest.compose (rest.compose first)
  let active := (threshold.concatOutput d).compose Machine.lessRat
  let zero := Machine.mapWord (fun _ => []) (ratWord 0)
  (active.chooseQuery g zero).compose Machine.frameEntry

private theorem runs_pendingEntry {G : Graph} (g d : Guide G) (q : ℚ) (e : E G) :
    pendingEntry.runs (frameWord (List.replicate e.val true) (frameWord (List.replicate G.m true)
      (frameWord (ratWord q) (guideWord g ++ guideWord d))))
      (batchEntryWord (ratWord (if q < d e then g e else 0))) := by
  let i := List.replicate e.val true
  let m := List.replicate G.m true
  let pair := guideWord g ++ guideWord d
  let c := frameWord (ratWord q) pair
  let w := frameWord i (frameWord m c)
  have h₀ := Machine.runs_takeFramePayload i (frameWord m c)
  have h₁ := Machine.runs_takeFramePayload m c
  have h₂ := Machine.runs_takeFramePayload (ratWord q) pair
  have hg := Machine.runs_compose _ _ w _ _ h₀ (Machine.runs_compose _ _ _ _ _ h₁ h₂)
  have hi := Machine.runs_keepFrameContext i (frameWord m c)
  have hm := Machine.runs_compose _ _ w _ _ h₀ (Machine.runs_keepFrameContext m c)
  have hq := Machine.runs_compose _ _ w _ _ h₀ (Machine.runs_compose _ _ _ _ _ h₁
    (Machine.runs_keepFrameContext (ratWord q) pair))
  have hG := Machine.runs_ratWordAt (List.ofFn g) (guideWord d) e.val (by simp)
  have hD := Machine.runs_ratWordAt (List.ofFn d) [] e.val (by simp)
  have hDrop := Machine.runs_dropRatWords (List.ofFn g) (guideWord d) G.m (by simp)
  simp only [List.getElem_ofFn] at hG
  simp only [← guideWord_flatMap,List.getElem_ofFn,List.append_nil] at hD
  simp only [guideWord_flatMap g,pair] at hg
  have hDrop' : Machine.dropRatWords.runs (frameWord m ((List.ofFn g).flatMap ratWord ++ guideWord d))
      (guideWord d) := by
    simpa only [m,(show (List.ofFn g).drop G.m = [] by simp),List.flatMap_nil,List.nil_append] using hDrop
  have hg' := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hi hg) hG
  have hd' := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hi
    (Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hm hg) hDrop')) hD
  have hcmp := Machine.runs_compose _ _ w _ _ (Machine.runs_concatOutput _ _ w _ _ hq hd')
    (Machine.runs_lessRat q (d e))
  have hzero := Machine.runs_mapWord (fun _ => []) (ratWord 0) w
  have hz : w.flatMap (fun _ => ([] : Word)) = [] := by simp
  rw [hz,List.nil_append] at hzero
  apply Machine.runs_compose _ _ _ (ratWord (if q < d e then g e else 0)) _ _
    (by simpa only [batchEntryWord,frameWord,List.append_nil] using
      Machine.runs_frameEntry (ratWord (if q < d e then g e else 0)))
  exact Machine.runs_chooseQuery _ _ _ hcmp
    (fun h => by simpa only [ite_eq_left (of_decide_eq_true h)] using hg')
    (fun h => by simpa only [ite_eq_right (of_decide_eq_false h)] using hzero)

private noncomputable def scoreBand : Machine :=
  let first := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let grid := rest.compose rest
  let exponent := first.compose (Machine.unaryPowerRat qGrid)
  let price := ((grid.compose first).pairOutput exponent).compose Machine.multiplyRat
  let threshold := (price.pairOutput (Machine.mapWord (fun _ => []) (ratWord qGrid))).compose Machine.divideRat
  let guides := grid.compose rest
  let count := rest.compose first
  let context := count.pairOutput (threshold.pairOutput guides)
  let terms := (count.pairOutput context).compose (Machine.indexedBatch pendingEntry)
  (price.pairOutput (terms.compose Machine.sumRat)).compose Machine.multiplyRat

private theorem runs_scoreBand (G : Graph) (g d : Guide G) (base : ℚ) (i : ℕ) :
    scoreBand.runs (frameWord (List.replicate i true) (frameWord (List.replicate G.m true)
      (frameWord (ratWord base) (guideWord g ++ guideWord d))))
      (ratWord ((base*qGrid^i) * ∑ e : E G, if base*qGrid^i/qGrid < d e then g e else 0)) := by
  let v (e : E G) := if base*qGrid^i/qGrid < d e then g e else 0
  let rows := List.ofFn v
  let p := base*qGrid^i
  let bs := List.replicate i true
  let m := List.replicate G.m true
  let pair := guideWord g ++ guideWord d
  let c := frameWord (ratWord base) pair
  let w := frameWord bs (frameWord m c)
  have h₀ := Machine.runs_takeFramePayload bs (frameWord m c)
  have h₁ := Machine.runs_takeFramePayload m c
  have hc := Machine.runs_compose _ _ w _ _ h₀ h₁
  have hi := Machine.runs_keepFrameContext bs (frameWord m c)
  have hm := Machine.runs_compose _ _ w _ _ h₀ (Machine.runs_keepFrameContext m c)
  have hbase := Machine.runs_compose _ _ w _ _ hc (Machine.runs_keepFrameContext (ratWord base) pair)
  have hpow' := Machine.runs_unaryPowerRat qGrid bs
  simp only [bs,List.length_replicate] at hpow'
  have hpow := Machine.runs_compose _ _ w _ _ hi hpow'
  have hp := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hbase hpow)
    (Machine.runs_multiplyRat base (qGrid^i))
  have hconst := Machine.runs_mapWord (fun _ => []) (ratWord qGrid) w
  have hz : w.flatMap (fun _ => ([] : Word)) = [] := by simp
  rw [hz,List.nil_append] at hconst
  have hq := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hp hconst)
    (Machine.runs_divideRat p qGrid (ne_of_gt (zero_lt_one.trans qGrid_gt_one)))
  have hg := Machine.runs_compose _ _ w _ _ hc (Machine.runs_takeFramePayload (ratWord base) pair)
  have hctx := Machine.runs_pairOutput _ _ w _ _ hm (Machine.runs_pairOutput _ _ w _ _ hq hg)
  have hfields := Machine.runs_pairOutput _ _ w _ _ hm hctx
  have ht := Machine.runs_indexedBatch pendingEntry G.m (frameWord m (frameWord (ratWord (p/qGrid)) pair))
    (fun e => batchEntryWord (ratWord (v e))) (runs_pendingEntry g d (p/qGrid))
  have he : (List.ofFn (fun e => batchEntryWord (ratWord (v e)))).flatten = wordBatch (rows.map ratWord) := by
    simp only [wordBatch,rows,List.map_ofFn,List.flatMap_def,Function.comp_def]
  rw [he] at ht
  have hs := Machine.runs_sumRat rows
  have hsum : rows.sum = ∑ e, v e := List.sum_ofFn
  rw [hsum] at hs
  have htotal := Machine.runs_compose _ _ w _ _ (Machine.runs_compose _ _ w _ _ hfields ht) hs
  exact Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hp htotal)
    (Machine.runs_multiplyRat p _)

noncomputable def Machine.resetBandScores : Machine :=
  let first := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let grid := rest.compose first
  let n := grid.compose first
  let b := grid.compose rest
  let guides := rest.compose rest
  let fields := first.pairOutput (b.pairOutput guides)
  (n.pairOutput (n.pairOutput fields)).compose (Machine.indexedBatch scoreBand).mapFramePayload

theorem Machine.runs_resetBandScores (G : Graph) (g d : Guide G) (p : Grid) :
    Machine.resetBandScores.runs
      (frameWord (List.replicate G.m true) (frameWord
        (frameWord (List.replicate p.count true) (ratWord (p.top 0))) (guideWord g ++ guideWord d)))
      (frameWord (List.replicate p.count true) ((List.ofFn fun i : Fin p.count =>
        ratWord (p.top i.val * ∑ e : E G, if p.top i.val/qGrid < d e then g e else 0)).flatten)) := by
  let m := List.replicate G.m true
  let n := List.replicate p.count true
  let b := ratWord (p.top 0)
  let pair := guideWord g ++ guideWord d
  let c := frameWord b pair
  let u := frameWord m c
  let grid := frameWord n b
  let w := frameWord m (frameWord grid pair)
  have h₀ := Machine.runs_takeFramePayload m (frameWord grid pair)
  have hgrid := Machine.runs_compose _ _ w _ _ h₀ (Machine.runs_keepFrameContext grid pair)
  have hn := Machine.runs_compose _ _ w _ _ hgrid (Machine.runs_keepFrameContext n b)
  have hb := Machine.runs_compose _ _ w _ _ hgrid (Machine.runs_takeFramePayload n b)
  have hm := Machine.runs_keepFrameContext m (frameWord grid pair)
  have hgd := Machine.runs_compose _ _ w _ _ h₀ (Machine.runs_takeFramePayload grid pair)
  have hf := Machine.runs_pairOutput _ _ w _ _ hm (Machine.runs_pairOutput _ _ w _ _ hb hgd)
  have hparams := Machine.runs_pairOutput _ _ w _ _ hn (Machine.runs_pairOutput _ _ w _ _ hn hf)
  have htop (i : ℕ) : p.top i = p.top 0*qGrid^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [p.top_succ,ih,pow_succ,mul_assoc]
  have hband (i : Fin p.count) : scoreBand.runs (frameWord (List.replicate i.val true) u)
      (ratWord (p.top i.val * ∑ e : E G, if p.top i.val/qGrid < d e then g e else 0)) := by
    rw [htop]
    exact runs_scoreBand G g d (p.top 0) i.val
  exact Machine.runs_compose _ _ w _ _ hparams
    (Machine.runs_mapFramePayload _ n (Machine.runs_indexedBatch _ p.count u _ hband))

end WeightedECSS
