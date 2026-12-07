module

public import Solution.Flow.FaceOptimization
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Solution.Optimization.RationalArithmetic

/-! Assemble the flow blocks and the coupling equations from the current capacities. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def RootedPurchaseNetwork.capacityWord (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) : Word :=
  (List.ofFn p).flatMap ratWord

@[expose] def RootedPurchaseNetwork.faceInput (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w t : ℚ) : Word :=
  frameWord N.word (frameWord (ratWord w) (frameWord (ratWord t) (N.capacityWord p)))

noncomputable def Machine.rootedArcCount : Machine := Machine.keepFrameContext.compose Machine.takeFramePayload

theorem Machine.runs_rootedArcCount (N : RootedPurchaseNetwork) :
    Machine.rootedArcCount.runs N.word (List.replicate N.m true) := by
  let n := List.replicate N.n true
  let m := List.replicate N.m true
  let rest := frameWord (frameWord (natWord N.root.val) (ratWord N.demand)) (wordBatch (List.ofFn N.row))
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (frameWord n m) rest) (Machine.runs_takeFramePayload n m)

private def faceRowArgs (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w t : ℚ) : Word :=
  frameWord (List.replicate N.lp.1.length true) (frameWord (ratWord t) (frameWord (ratWord (w-t)) (N.capacityWord p)))

private noncomputable def faceEquationAt : Machine :=
  let i := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let cols := args.compose Machine.keepFrameContext
  let first := args.compose Machine.takeFramePayload
  let a := first.compose Machine.keepFrameContext
  let second := first.compose Machine.takeFramePayload
  let b := second.compose Machine.keepFrameContext
  let capacities := second.compose Machine.takeFramePayload
  let c := (i.pairOutput capacities).compose Machine.ratWordAt
  let j := cols.concatOutput i
  let width := cols.concatOutput cols
  (width.pairOutput (c.pairOutput (i.pairOutput (j.pairOutput (a.pairOutput b))))).compose Machine.twoTermEquation

private lemma runs_faceEquationAt (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w t : ℚ) (e : Fin N.m) :
    faceEquationAt.runs (frameWord (List.replicate e.val true) (faceRowArgs N p w t))
      ((twoTermEquation (faceFirst N e) (faceSecond N e) t (w-t) (p e)).flatMap RationalLP.rowWord) := by
  let i := List.replicate e.val true
  let cols := List.replicate N.lp.1.length true
  let pWord := N.capacityWord p
  let second := frameWord (ratWord (w-t)) pWord
  let first := frameWord (ratWord t) second
  let args := faceRowArgs N p w t
  let input := frameWord i args
  have hi := Machine.runs_keepFrameContext i args
  have hd := Machine.runs_takeFramePayload i args
  have hCols := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext cols first)
  have hF := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload cols first)
  have ha := Machine.runs_compose _ _ _ _ _ hF (Machine.runs_keepFrameContext (ratWord t) second)
  have hS := Machine.runs_compose _ _ _ _ _ hF (Machine.runs_takeFramePayload (ratWord t) second)
  have hb := Machine.runs_compose _ _ _ _ _ hS (Machine.runs_keepFrameContext (ratWord (w-t)) pWord)
  have hp := Machine.runs_compose _ _ _ _ _ hS (Machine.runs_takeFramePayload (ratWord (w-t)) pWord)
  have hAt := Machine.runs_ratWordAt (List.ofFn p) [] e.val (by simp)
  simp only [List.append_nil,List.getElem_ofFn,Fin.eta] at hAt
  have hc := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hp) hAt
  have hJ := Machine.runs_concatOutput _ _ input _ _ hCols hi
  have hWidth := Machine.runs_concatOutput _ _ input _ _ hCols hCols
  simp only [i,cols,List.replicate_append_replicate] at hJ hWidth
  have hPrep := Machine.runs_pairOutput _ _ input _ _ hWidth
    (Machine.runs_pairOutput _ _ input _ _ hc (Machine.runs_pairOutput _ _ input _ _ hi
      (Machine.runs_pairOutput _ _ input _ _ hJ (Machine.runs_pairOutput _ _ input _ _ ha hb))))
  exact Machine.runs_compose _ _ _ _ _ hPrep (Machine.runs_twoTermEquation (faceFirst N e) (faceSecond N e) t (w-t) (p e))

private lemma faceRows_length (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w t : ℚ) :
    (N.faceRows p w t).length = N.m+N.m := by
  simp only [RootedPurchaseNetwork.faceRows,List.length_flatMap,List.length_cons,List.length_nil,twoTermEquation,List.map_const',
    List.length_finRange,List.sum_replicate,nsmul_eq_mul,Nat.mul_succ,mul_zero,zero_add]
  rfl

noncomputable def Machine.encodeFaceLP : Machine :=
  let network := Machine.keepFrameContext
  let lp := network.compose Machine.encodeRootedFlowLP
  let product := (lp.pairOutput lp).compose Machine.productLP
  let cols := (lp.compose Machine.readLPFields).compose Machine.keepFrameContext
  let m := network.compose Machine.rootedArcCount
  let args := Machine.takeFramePayload
  let w := args.compose Machine.keepFrameContext
  let rest := args.compose Machine.takeFramePayload
  let t := rest.compose Machine.keepFrameContext
  let p := rest.compose Machine.takeFramePayload
  let beta := (w.pairOutput t).compose Machine.subtractRat
  let shared := cols.pairOutput (t.pairOutput (beta.pairOutput p))
  let dataWord := (m.pairOutput shared).compose (Machine.indexedBatch faceEquationAt)
  let extra := (m.concatOutput m).pairOutput dataWord
  (product.pairOutput extra).compose Machine.appendLPRows

theorem Machine.runs_encodeFaceLP (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w t : ℚ) :
    Machine.encodeFaceLP.runs (N.faceInput p w t) (N.faceLP p w t).word := by
  let pWord := N.capacityWord p
  let rest := frameWord (ratWord t) pWord
  let args := frameWord (ratWord w) rest
  let input := N.faceInput p w t
  let col := List.replicate N.lp.1.length true
  let dataWord := frameWord (List.replicate N.lp.2.length true) (N.lp.records.flatMap ratWord)
  have hN := Machine.runs_keepFrameContext N.word args
  have hLP := Machine.runs_compose _ _ _ _ _ hN (Machine.runs_encodeRootedFlowLP N)
  have hProd := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hLP hLP)
    (Machine.runs_productLP N.lp N.lp N.lp_rectangular N.lp_rectangular)
  have hFields := Machine.runs_compose _ _ _ _ _ hLP (Machine.runs_readLPFields N.lp)
  have hCols := Machine.runs_compose _ _ _ _ _ hFields (Machine.runs_keepFrameContext col dataWord)
  have hm := Machine.runs_compose _ _ _ _ _ hN (Machine.runs_rootedArcCount N)
  have hArgs := Machine.runs_takeFramePayload N.word args
  have hW := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_keepFrameContext (ratWord w) rest)
  have hR := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_takeFramePayload (ratWord w) rest)
  have hT := Machine.runs_compose _ _ _ _ _ hR (Machine.runs_keepFrameContext (ratWord t) pWord)
  have hP := Machine.runs_compose _ _ _ _ _ hR (Machine.runs_takeFramePayload (ratWord t) pWord)
  have hB := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hW hT) (Machine.runs_subtractRat w t)
  have hShare := Machine.runs_pairOutput _ _ input _ _ hCols
    (Machine.runs_pairOutput _ _ input _ _ hT (Machine.runs_pairOutput _ _ input _ _ hB hP))
  have h := Machine.runs_indexedBatch faceEquationAt N.m (faceRowArgs N p w t) _ (runs_faceEquationAt N p w t)
  have hRows : (List.ofFn fun e : Fin N.m => (BoundedWeights.twoTermEquation (faceFirst N e) (faceSecond N e) t (w-t) (p e)).flatMap RationalLP.rowWord).flatten =
      (N.faceRows p w t).flatMap RationalLP.rowWord := by
    simp only [RootedPurchaseNetwork.faceRows,List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,List.flatMap_assoc,id_eq]
  rw [hRows] at h
  have hData := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hm hShare) h
  have hCount := Machine.runs_concatOutput _ _ input _ _ hm hm
  rw [List.replicate_append_replicate,← faceRows_length N p w t] at hCount
  have hInput := Machine.runs_pairOutput _ _ input _ _ hProd (Machine.runs_pairOutput _ _ input _ _ hCount hData)
  exact Machine.runs_compose _ _ _ _ _ hInput (Machine.runs_appendLPRows (N.lp.product N.lp) (N.faceRows p w t))

end BoundedWeights
