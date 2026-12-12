module

public import Solution.Flow.PeelLPEncoding
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedQueries
import Solution.Machines.RationalComparison
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Solution.Optimization.RationalArithmetic

/-! Select the largest feasible removal amount, including the final full removal. -/

public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Flow

private noncomputable def weightedCapacityEqual : Machine :=
  let i := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let w := args.compose Machine.keepFrameContext
  let vectors := args.compose Machine.takeFramePayload
  let capacity := vectors.compose Machine.keepFrameContext
  let selected := vectors.compose Machine.takeFramePayload
  let p := (i.pairOutput capacity).compose Machine.ratWordAt
  let y := (i.pairOutput selected).compose Machine.ratWordAt
  let wy := (w.pairOutput y).compose Machine.multiplyRat
  let low := (wy.concatOutput p).compose Machine.lessRat
  let high := (p.concatOutput wy).compose Machine.lessRat
  (low.orQuery high).negateBit

private lemma runs_weightedCapacityEqual (N : RootedPurchaseNetwork) (p y : Fin N.m → ℚ) (w : ℚ) (e : Fin N.m) :
    weightedCapacityEqual.runs (frameWord (List.replicate e.val true)
      (frameWord (ratWord w) (frameWord (N.capacityWord p) (N.capacityWord y)))) [decide (w*y e = p e)] := by
  let i := List.replicate e.val true
  let pWord := N.capacityWord p
  let yWord := N.capacityWord y
  let vectors := frameWord pWord yWord
  let args := frameWord (ratWord w) vectors
  let input := frameWord i args
  have hi := Machine.runs_keepFrameContext i args
  have ha := Machine.runs_takeFramePayload i args
  have hW := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext (ratWord w) vectors)
  have hV := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload (ratWord w) vectors)
  have hPWord := Machine.runs_compose _ _ _ _ _ hV (Machine.runs_keepFrameContext pWord yWord)
  have hYWord := Machine.runs_compose _ _ _ _ _ hV (Machine.runs_takeFramePayload pWord yWord)
  have hAt (q : Fin N.m → ℚ) : Machine.ratWordAt.runs (frameWord i (N.capacityWord q)) (ratWord (q e)) := by
    have hRaw := Machine.runs_ratWordAt (List.ofFn q) [] e.val (by rw [List.length_ofFn]; exact e.isLt)
    simp only [List.append_nil,List.getElem_ofFn,Fin.eta] at hRaw
    exact hRaw
  have hp := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hPWord) (hAt p)
  have hy := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hYWord) (hAt y)
  have hWY := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hW hy) (Machine.runs_multiplyRat w (y e))
  have hLow := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hWY hp) (Machine.runs_lessRat (w*y e) (p e))
  have hHigh := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hp hWY) (Machine.runs_lessRat (p e) (w*y e))
  have h := Machine.runs_negateBit _ (Machine.runs_orQuery _ _ hLow hHigh)
  have he : (¬(w*y e < p e ∨ p e < w*y e)) ↔ w*y e = p e := by
    rw [not_or,not_lt,not_lt,le_antisymm_iff, and_comm]
  simpa only [weightedCapacityEqual,← Bool.decide_or,← decide_not,he] using h

private noncomputable def peelWholeQuery : Machine :=
  let n := Machine.keepFrameContext.compose Machine.rootedArcCount
  (n.pairOutput Machine.takeFramePayload).compose (Machine.indexedAll weightedCapacityEqual)

private lemma runs_peelWholeQuery (N : RootedPurchaseNetwork) (p y : Fin N.m → ℚ) (w : ℚ) :
    peelWholeQuery.runs (N.peelInput p y w) [decide (∀ e, w*y e = p e)] := by
  let args := frameWord (ratWord w) (frameWord (N.capacityWord p) (N.capacityWord y))
  let input := N.peelInput p y w
  have hn := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext N.word args) (Machine.runs_rootedArcCount N)
  have h := Machine.runs_indexedAll weightedCapacityEqual N.m args _ (runs_weightedCapacityEqual N p y w)
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hn (Machine.runs_takeFramePayload N.word args)) h

private noncomputable def peelPartial : Machine :=
  let network := Machine.keepFrameContext
  let base := network.compose Machine.encodeRootedFlowLP
  let width := (base.compose Machine.readLPFields).compose Machine.keepFrameContext
  let optimum := Machine.encodePeelLP.compose Machine.optimizeLinearProgram
  let u := (width.pairOutput optimum).compose Machine.ratWordAt
  let one := Machine.mapWord (fun _ => []) (ratWord 1)
  let remain := (one.pairOutput u).compose Machine.divideRat
  let total := Machine.takeFramePayload.compose Machine.keepFrameContext
  (total.pairOutput remain).compose Machine.subtractRat

private lemma runs_peelPartial (N : RootedPurchaseNetwork) (hEnabled : ∀ e, N.enabled e = true) (hPrice : ∀ e, N.price e = 0)
    (p y : Fin N.m → ℚ) (w : ℚ) (hw : 0 < w) (hp : N.cutSystem.scaledFeasible w p) (hy : N.cutSystem.inFace w p y)
    (hDiff : ∃ e, w*y e ≠ p e) :
    peelPartial.runs (N.peelInput p y w) (ratWord (N.cutSystem.peelAmount w p y)) := by
  let a := N.cutSystem.peelAmount w p y
  let u := 1/(w-a)
  let args := frameWord (ratWord w) (frameWord (N.capacityWord p) (N.capacityWord y))
  let input := N.peelInput p y w
  obtain ⟨v,hLen,hu,hMass,hOpt⟩ := N.optimizePeel hEnabled hPrice p y w hw hp hy hDiff
  have huPos : 0 < u := one_div_pos.mpr hMass
  have hi : N.lp.1.length < v.length := by
    rw [hLen]
    change N.lp.1.length < (N.lp.1 ++ [1]).length
    simp
  have hU := Machine.runs_ratWordAt v [] N.lp.1.length hi
  have hGet : v[N.lp.1.length]'hi = u := by
    simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using hu
  rw [List.append_nil,hGet] at hU
  have hpure := Machine.runs_compose _ _ _ _ _ (Machine.runs_encodePeelLP N p y w) hOpt
  have hN := Machine.runs_keepFrameContext N.word args
  have hB := Machine.runs_compose _ _ _ _ _ hN (Machine.runs_encodeRootedFlowLP N)
  have hF := Machine.runs_compose _ _ _ _ _ hB (Machine.runs_readLPFields N.lp)
  have hWidth := Machine.runs_compose _ _ _ _ _ hF (Machine.runs_keepFrameContext (List.replicate N.lp.1.length true)
    (frameWord (List.replicate N.lp.2.length true) (N.lp.records.flatMap ratWord)))
  have hU' := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hWidth hpure) hU
  have hOne := Machine.runs_mapWord (fun _ => []) (ratWord 1) input
  rw [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at hOne
  have hRemain := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hOne hU') (Machine.runs_divideRat 1 u huPos.ne')
  have hW := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload N.word args)
    (Machine.runs_keepFrameContext (ratWord w) (frameWord (N.capacityWord p) (N.capacityWord y)))
  have hInv : 1/u = w-a := by simp [u,one_div]
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hW hRemain) (Machine.runs_subtractRat w (1/u))
  simpa only [peelPartial,a,hInv,sub_sub_cancel] using h

noncomputable def Machine.peelAmount : Machine :=
  peelWholeQuery.chooseQuery (Machine.takeFramePayload.compose Machine.keepFrameContext) peelPartial

theorem Machine.runs_peelAmount (N : RootedPurchaseNetwork) (hEnabled : ∀ e, N.enabled e = true) (hPrice : ∀ e, N.price e = 0)
    (p y : Fin N.m → ℚ) (w : ℚ) (hw : 0 < w) (hp : N.cutSystem.scaledFeasible w p) (hy : N.cutSystem.inFace w p y) :
    Machine.peelAmount.runs (N.peelInput p y w) (ratWord (N.cutSystem.peelAmount w p y)) := by
  apply Machine.runs_chooseQuery _ _ _ (runs_peelWholeQuery N p y w)
  · intro h
    have he : ∀ e, w*y e = p e := of_decide_eq_true h
    have hR : N.cutSystem.scaledFeasible (w-w) (fun e => p e-w*y e) := by
      have heq : (fun e => p e-w*y e) = fun _ => (0:ℚ) := by funext e; rw [he,sub_self]
      rw [heq,sub_self,N.cutSystem.scaledFeasible_iff]
      simp [BoundedWeights.directedCutValue]
    obtain ⟨_,haw,_,hMax,_⟩ := N.cutSystem.peelAmount_spec hw hp hy
    have hEq : N.cutSystem.peelAmount w p y = w := le_antisymm haw (hMax w hR)
    rw [hEq]
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload N.word
      (frameWord (ratWord w) (frameWord (N.capacityWord p) (N.capacityWord y))))
      (Machine.runs_keepFrameContext (ratWord w) (frameWord (N.capacityWord p) (N.capacityWord y)))
  · intro h
    have he : ∃ e, w*y e ≠ p e := not_forall.mp (of_decide_eq_false h)
    exact runs_peelPartial N hEnabled hPrice p y w hw hp hy he

end BoundedWeights
