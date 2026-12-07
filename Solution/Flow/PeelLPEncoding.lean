module

public import Solution.Flow.PeelOptimization
public import Solution.Flow.FaceLPEncoding
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordTransforms
import Solution.Optimization.RationalArithmetic

/-! Assemble the single flow block with a reciprocal-mass coordinate. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def RootedPurchaseNetwork.peelInput (N : RootedPurchaseNetwork) (p y : Fin N.m → ℚ) (w : ℚ) : Word :=
  frameWord N.word (frameWord (ratWord w) (frameWord (N.capacityWord p) (N.capacityWord y)))

private def peelRowArgs (N : RootedPurchaseNetwork) (p y : Fin N.m → ℚ) (w : ℚ) : Word :=
  frameWord (List.replicate N.lp.1.length true) (frameWord (ratWord w) (frameWord (N.capacityWord p) (N.capacityWord y)))

private noncomputable def peelEquationAt : Machine :=
  let i := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let cols := args.compose Machine.keepFrameContext
  let first := args.compose Machine.takeFramePayload
  let w := first.compose Machine.keepFrameContext
  let vectors := first.compose Machine.takeFramePayload
  let capacity := vectors.compose Machine.keepFrameContext
  let selected := vectors.compose Machine.takeFramePayload
  let p := (i.pairOutput capacity).compose Machine.ratWordAt
  let y := (i.pairOutput selected).compose Machine.ratWordAt
  let wy := (w.pairOutput y).compose Machine.multiplyRat
  let diff := (wy.pairOutput p).compose Machine.subtractRat
  let one := Machine.mapWord (fun _ => []) (ratWord 1)
  let width := cols.compose (Machine.unaryLengthAffine 1 1)
  (width.pairOutput (y.pairOutput (i.pairOutput (cols.pairOutput (one.pairOutput diff))))).compose Machine.twoTermEquation

set_option maxHeartbeats 600000 in
private lemma runs_peelEquationAt (N : RootedPurchaseNetwork) (p y : Fin N.m → ℚ) (w : ℚ) (e : Fin N.m) :
    peelEquationAt.runs (frameWord (List.replicate e.val true) (peelRowArgs N p y w))
      ((twoTermEquation (peelFirst N e) (peelLast N) 1 (w*y e-p e) (y e)).flatMap RationalLP.rowWord) := by
  let i := List.replicate e.val true
  let cols := List.replicate N.lp.1.length true
  let pWord := N.capacityWord p
  let yWord := N.capacityWord y
  let vectors := frameWord pWord yWord
  let first := frameWord (ratWord w) vectors
  let args := peelRowArgs N p y w
  let input := frameWord i args
  have hi := Machine.runs_keepFrameContext i args
  have hd := Machine.runs_takeFramePayload i args
  have hCols := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext cols first)
  have hF := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload cols first)
  have hW := Machine.runs_compose _ _ _ _ _ hF (Machine.runs_keepFrameContext (ratWord w) vectors)
  have hV := Machine.runs_compose _ _ _ _ _ hF (Machine.runs_takeFramePayload (ratWord w) vectors)
  have hPWord := Machine.runs_compose _ _ _ _ _ hV (Machine.runs_keepFrameContext pWord yWord)
  have hYWord := Machine.runs_compose _ _ _ _ _ hV (Machine.runs_takeFramePayload pWord yWord)
  have hAt (q : Fin N.m → ℚ) : Machine.ratWordAt.runs (frameWord i (N.capacityWord q)) (ratWord (q e)) := by
    have hRaw := Machine.runs_ratWordAt (List.ofFn q) [] e.val (by rw [List.length_ofFn]; exact e.isLt)
    simp only [List.append_nil,List.getElem_ofFn,Fin.eta] at hRaw
    exact hRaw
  have hp := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hPWord) (hAt p)
  have hy := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hYWord) (hAt y)
  have hWY := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hW hy) (Machine.runs_multiplyRat w (y e))
  have hDiff := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hWY hp) (Machine.runs_subtractRat (w*y e) (p e))
  have hOne := Machine.runs_mapWord (fun _ => []) (ratWord 1) input
  rw [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at hOne
  have hWidth' := Machine.runs_unaryLengthAffine 1 1 cols
  simp only [cols,List.length_replicate,Nat.mul_one] at hWidth'
  have hWidth := Machine.runs_compose _ _ _ _ _ hCols hWidth'
  have hPrep := Machine.runs_pairOutput _ _ input _ _ hWidth
    (Machine.runs_pairOutput _ _ input _ _ hy (Machine.runs_pairOutput _ _ input _ _ hi
      (Machine.runs_pairOutput _ _ input _ _ hCols (Machine.runs_pairOutput _ _ input _ _ hOne hDiff))))
  exact Machine.runs_compose _ _ _ _ _ hPrep
    (Machine.runs_twoTermEquation (peelFirst N e) (peelLast N) 1 (w*y e-p e) (y e))

private lemma peelRows_length (N : RootedPurchaseNetwork) (p y : Fin N.m → ℚ) (w : ℚ) :
    (N.peelRows p y w).length = N.m+N.m := by
  simp only [RootedPurchaseNetwork.peelRows,List.length_flatMap,List.length_cons,List.length_nil,twoTermEquation,List.map_const',
    List.length_finRange,List.sum_replicate,nsmul_eq_mul,Nat.mul_succ,mul_zero,zero_add]
  rfl

noncomputable def Machine.encodePeelLP : Machine :=
  let network := Machine.keepFrameContext
  let lp := network.compose Machine.encodeRootedFlowLP
  let scalar := Machine.mapWord (fun _ => []) peelScalarLP.word
  let product := (lp.pairOutput scalar).compose Machine.productLP
  let cols := (lp.compose Machine.readLPFields).compose Machine.keepFrameContext
  let count := network.compose Machine.rootedArcCount
  let args := Machine.takeFramePayload
  let dataWord := (count.pairOutput (cols.pairOutput args)).compose (Machine.indexedBatch peelEquationAt)
  let extra := (count.concatOutput count).pairOutput dataWord
  (product.pairOutput extra).compose Machine.appendLPRows

theorem Machine.runs_encodePeelLP (N : RootedPurchaseNetwork) (p y : Fin N.m → ℚ) (w : ℚ) :
    Machine.encodePeelLP.runs (N.peelInput p y w) (N.peelLP p y w).word := by
  let args := frameWord (ratWord w) (frameWord (N.capacityWord p) (N.capacityWord y))
  let input := N.peelInput p y w
  let col := List.replicate N.lp.1.length true
  let dataWord := frameWord (List.replicate N.lp.2.length true) (N.lp.records.flatMap ratWord)
  have hN := Machine.runs_keepFrameContext N.word args
  have hLP := Machine.runs_compose _ _ _ _ _ hN (Machine.runs_encodeRootedFlowLP N)
  have hScalar := Machine.runs_mapWord (fun _ => []) peelScalarLP.word input
  rw [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at hScalar
  have hRect : ∀ r ∈ peelScalarLP.2, r.2.length = peelScalarLP.1.length := by simp [peelScalarLP]
  have hProd := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hLP hScalar)
    (Machine.runs_productLP N.lp peelScalarLP N.lp_rectangular hRect)
  have hFields := Machine.runs_compose _ _ _ _ _ hLP (Machine.runs_readLPFields N.lp)
  have hCols := Machine.runs_compose _ _ _ _ _ hFields (Machine.runs_keepFrameContext col dataWord)
  have hm := Machine.runs_compose _ _ _ _ _ hN (Machine.runs_rootedArcCount N)
  have hArgs := Machine.runs_takeFramePayload N.word args
  have h := Machine.runs_indexedBatch peelEquationAt N.m (peelRowArgs N p y w) _ (runs_peelEquationAt N p y w)
  have hRows : (List.ofFn fun e : Fin N.m => (BoundedWeights.twoTermEquation (peelFirst N e) (peelLast N) 1 (w*y e-p e) (y e)).flatMap RationalLP.rowWord).flatten =
      (N.peelRows p y w).flatMap RationalLP.rowWord := by
    simp only [RootedPurchaseNetwork.peelRows,List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,List.flatMap_assoc,id_eq]
  rw [hRows] at h
  have hData := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hm
    (Machine.runs_pairOutput _ _ input _ _ hCols hArgs)) h
  have hCount := Machine.runs_concatOutput _ _ input _ _ hm hm
  rw [List.replicate_append_replicate,← peelRows_length N p y w] at hCount
  have hInput := Machine.runs_pairOutput _ _ input _ _ hProd (Machine.runs_pairOutput _ _ input _ _ hCount hData)
  exact Machine.runs_compose _ _ _ _ _ hInput (Machine.runs_appendLPRows (N.lp.product peelScalarLP) (N.peelRows p y w))

end BoundedWeights
