module

public import Solution.Optimization.VectorArithmetic
public import Solution.Flow.PeelAmountMachine
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.RationalComparison
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Solution.Optimization.RationalArithmetic

/-! Update the current capacity vector and encode the positive coordinates of a peeled point. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

private def releaseArgs {m : ℕ} (p y : Fin m → ℚ) (a : ℚ) : Word :=
  frameWord (ratWord a) (frameWord (vectorWord p) (vectorWord y))

private noncomputable def releaseAt : Machine :=
  let i := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let a := args.compose Machine.keepFrameContext
  let dataWord := args.compose Machine.takeFramePayload
  let pVector := dataWord.compose Machine.keepFrameContext
  let yVector := dataWord.compose Machine.takeFramePayload
  let p := (i.pairOutput pVector).compose Machine.ratWordAt
  let y := (i.pairOutput yVector).compose Machine.ratWordAt
  let used := (a.pairOutput y).compose Machine.multiplyRat
  (p.pairOutput used).compose Machine.subtractRat

private lemma runs_releaseAt {m : ℕ} (p y : Fin m → ℚ) (a : ℚ) (e : Fin m) :
    releaseAt.runs (frameWord (List.replicate e.val true) (releaseArgs p y a)) (ratWord (p e-a*y e)) := by
  let i := List.replicate e.val true
  let pWord := vectorWord p
  let yWord := vectorWord y
  let dataWord := frameWord pWord yWord
  let args := releaseArgs p y a
  let w := frameWord i args
  have hi := Machine.runs_keepFrameContext i args
  have ha := Machine.runs_takeFramePayload i args
  have hA := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext (ratWord a) dataWord)
  have hData := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload (ratWord a) dataWord)
  have hP := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_keepFrameContext pWord yWord)
  have hY := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_takeFramePayload pWord yWord)
  have hAt (q : Fin m → ℚ) : Machine.ratWordAt.runs (frameWord i (vectorWord q)) (ratWord (q e)) := by
    have h := Machine.runs_ratWordAt (List.ofFn q) [] e.val (by rw [List.length_ofFn]; exact e.isLt)
    simp only [List.append_nil,List.getElem_ofFn,Fin.eta] at h
    exact h
  have hp := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hP) (hAt p)
  have hy := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hY) (hAt y)
  have hUsed := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hA hy) (Machine.runs_multiplyRat a (y e))
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hp hUsed) (Machine.runs_subtractRat (p e) (a*y e))

noncomputable def Machine.releaseCapacity : Machine := Machine.indexedBatch releaseAt

theorem Machine.runs_releaseVector {m : ℕ} (p y : Fin m → ℚ) (a : ℚ) :
    Machine.releaseCapacity.runs (frameWord (List.replicate m true)
      (frameWord (ratWord a) (frameWord (vectorWord p) (vectorWord y))))
      (vectorWord (fun e => p e-a*y e)) := by
  simpa only [Machine.releaseCapacity,vectorWord,releaseArgs,List.flatMap_def,List.map_ofFn,Function.comp_def] using
    Machine.runs_indexedBatch releaseAt m (releaseArgs p y a) _ (runs_releaseAt p y a)

private noncomputable def capacityPositiveBit : Machine :=
  let zero := Machine.mapWord (fun _ => []) (ratWord 0)
  (zero.concatOutput Machine.ratWordAt).compose Machine.lessRat

private lemma runs_capacityPositiveBit {m : ℕ} (p : Fin m → ℚ) (e : Fin m) :
    capacityPositiveBit.runs (frameWord (List.replicate e.val true) (vectorWord p)) [decide (0 < p e)] := by
  let w := frameWord (List.replicate e.val true) (vectorWord p)
  have hp := Machine.runs_ratWordAt (List.ofFn p) [] e.val (by simp)
  simp only [List.append_nil,List.getElem_ofFn,Fin.eta] at hp
  have h0 := Machine.runs_mapWord (fun _ => []) (ratWord 0) w
  rw [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at h0
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ h0 hp) (Machine.runs_lessRat 0 (p e))

@[expose] def positiveVectorMask {m : ℕ} (p : Fin m → ℚ) : Finset (Fin m) :=
  univ.filter fun i => 0 < p i

noncomputable def Machine.capacityMask : Machine := Machine.indexedBatch capacityPositiveBit

theorem Machine.runs_positiveVectorMask {m : ℕ} (p : Fin m → ℚ) :
    Machine.capacityMask.runs (frameWord (List.replicate m true) (vectorWord p)) (setWord (positiveVectorMask p)) := by
  have h := Machine.runs_indexedBatch capacityPositiveBit m (vectorWord p) _ (runs_capacityPositiveBit p)
  rw [flatten_ofFn_singleton] at h
  simpa only [Machine.capacityMask,positiveVectorMask,setWord,mem_filter,mem_univ,true_and] using h

@[expose] def RootedPurchaseNetwork.capMask (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) : Finset (Fin N.m) :=
  positiveVectorMask p

theorem Machine.runs_releaseCapacity (N : RootedPurchaseNetwork) (p y : Fin N.m → ℚ) (a : ℚ) :
    Machine.releaseCapacity.runs (frameWord (List.replicate N.m true)
      (frameWord (ratWord a) (frameWord (N.capacityWord p) (N.capacityWord y))))
      (N.capacityWord (fun e => p e-a*y e)) :=
  Machine.runs_releaseVector p y a

theorem Machine.runs_capacityMask (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) :
    Machine.capacityMask.runs (frameWord (List.replicate N.m true) (N.capacityWord p)) (setWord (N.capMask p)) :=
  Machine.runs_positiveVectorMask p

end BoundedWeights
