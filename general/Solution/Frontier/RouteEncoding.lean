module

public import Solution.Frontier.SegmentRoutes
public import Solution.Optimization.VectorArithmetic
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.RecordProducts
import Solution.Machines.Composition
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryLookups
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Encode the route instance with one row per stop and two memory
indices per transition. The size of the network is polynomial in the
sizes of the stop table and the physical label set. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.SegmentRoutes

variable (a : SegmentRoutes)

@[expose] def stopRow (i : a.StopId) : Word :=
  frameWord (List.replicate (a.start i).val true) (frameWord (List.replicate (a.finish i).val true)
    (frameWord [a.available i] (frameWord [a.demand i]
      (frameWord (List.ofFn (a.works i)) (ratWord (a.base i))))))

@[reducible, expose] def input : Word :=
  frameWord (List.replicate a.width true) (frameWord (List.replicate a.stops true)
    (frameWord (List.replicate a.labels true) (frameWord (vectorWord a.label) (wordBatch (List.ofFn a.stopRow)))))

private abbrev StopJob := (a : SegmentRoutes) × a.StopId
private abbrev PairJob := (x : StopJob) × (x.1.Memory × x.1.Memory)

@[reducible] private def stopJob (x : StopJob) : Word :=
  frameWord (List.replicate x.2.val true) x.1.input

@[reducible] private def pairJob (x : PairJob) : Word :=
  frameWord (indexPairWord x.2) (stopJob x.1)

private def readStop : WordQuery stopJob (fun x => x.1.stopRow x.2) :=
  let raw := WordQuery.id stopJob
  raw.left.batchLookup (n := fun x : StopJob => x.1.stops) (i := fun x => x.2)
    (record := fun x i => x.1.stopRow i) raw.right.right.right.right.right

private def unaryMultiply {T : Type} {input : T → Word} {m n : T → ℕ}
    (l : WordQuery input (fun a => List.replicate (m a) true))
    (r : WordQuery input (fun a => List.replicate (n a) true)) :
    WordQuery input (fun a => List.replicate (m a * n a) true) :=
  (l.pair r).mapOutput Machine.repeatWord fun a => Machine.runs_multiplyUnary (m a) (n a)

private def unaryAdd {T : Type} {input : T → Word} {m n : T → ℕ}
    (l : WordQuery input (fun a => List.replicate (m a) true))
    (r : WordQuery input (fun a => List.replicate (n a) true)) :
    WordQuery input (fun a => List.replicate (m a + n a) true) :=
  (l.append r).castOutput fun a => List.replicate_append_replicate

private lemma node_value (p : a.LeafPos) (e : a.Memory) :
    (a.node p e).val = p.val * (a.labels+1) + e.val := by
  change e.val + (a.labels+1)*p.val = _
  ac_rfl

private def nodeValue {T : Type} {input : T → Word} {a : T → SegmentRoutes}
    {p : (x : T) → (a x).LeafPos} {e : (x : T) → (a x).Memory}
    (size : WordQuery input (fun x => List.replicate ((a x).labels+1) true))
    (pos : WordQuery input (fun x => List.replicate (p x).val true))
    (mem : WordQuery input (fun x => List.replicate (e x).val true)) :
    WordQuery input (fun x => natWord ((a x).node (p x) (e x)).val) :=
  (unaryAdd (unaryMultiply pos size) mem).natValue.castOutput fun x => by rw [node_value]

private def readPairStop : WordQuery pairJob (fun s => s.1.1.stopRow s.1.2) :=
  (WordQuery.id pairJob).right.pipe (readStop.reindex (fun s : PairJob => s.1))

private def stepFlag : WordQuery pairJob (fun s => [s.1.1.stepEnabled (s.1.2,s.2)]) :=
  let raw := WordQuery.id pairJob
  let row := readPairStop
  let available : WordQuery pairJob (fun s => [s.1.1.available s.1.2]) := row.right.right.left
  let hasDemand : WordQuery pairJob (fun s => [s.1.1.demand s.1.2]) := row.right.right.right.left
  let ok : WordQuery pairJob (fun s => [s.1.1.works s.1.2 s.2.2]) :=
    (raw.left.right.pair row.right.right.right.right.left).mapOutput Machine.bitAt fun s => by
      have h := Machine.runs_bitAt (List.ofFn (s.1.1.works s.1.2)) s.2.2.val (by simpa only [List.length_ofFn] using s.2.2.isLt)
      simpa only [List.getElem_ofFn,Fin.eta] using h
  let eq := raw.left.left.natValue.eqNat raw.left.right.natValue
  let good := hasDemand.choose ok eq
  let checked : WordQuery pairJob (fun s => [if s.1.1.demand s.1.2 then
      s.1.1.works s.1.2 s.2.2 else decide (s.2.1 = s.2.2)]) :=
    good.castOutput fun s => by
      by_cases h : s.1.1.demand s.1.2 = true <;> simp [h,Fin.val_inj]
  available.andBit checked

private def stepPrice : WordQuery pairJob (fun s => ratWord (s.1.1.stepCharge (s.1.2,s.2))) :=
  let raw := WordQuery.id pairJob
  let table : WordQuery pairJob (fun s => vectorWord s.1.1.label) := raw.right.right.right.right.right.left
  let v : WordQuery pairJob (fun s => ratWord (s.1.1.label s.2.2)) :=
    (raw.left.right.pair table).mapOutput Machine.ratWordAt (fun s => by
      have h := Machine.runs_ratWordAt (List.ofFn s.1.1.label) [] s.2.2.val
        (by simpa only [List.length_ofFn] using s.2.2.isLt)
      simpa only [vectorWord,List.append_nil,List.getElem_ofFn,Fin.eta] using h)
  let eq : WordQuery pairJob (fun s => [decide (s.2.1.val = s.2.2.val)]) :=
    raw.left.left.natValue.eqNat raw.left.right.natValue
  let pay : WordQuery pairJob (fun s => ratWord (2500*s.1.1.label s.2.2)) :=
    ((WordQuery.const pairJob (ratWord 2500)).pair v).mapOutput Machine.multiplyRat
      (fun s => Machine.runs_multiplyRat 2500 (s.1.1.label s.2.2))
  let z := WordQuery.const pairJob (ratWord 0)
  let choose : WordQuery pairJob (fun s => if decide (s.2.1.val = s.2.2.val) then ratWord 0
      else ratWord (2500*s.1.1.label s.2.2)) := eq.choose z pay
  let priceChange : WordQuery pairJob (fun s => ratWord (s.1.1.increment s.2.1 s.2.2)) :=
    choose.castOutput (fun s => by by_cases h : s.2.1 = s.2.2 <;> simp [h,Fin.val_inj,increment])
  let base : WordQuery pairJob (fun s => ratWord (s.1.1.base s.1.2)) := readPairStop.right.right.right.right.right
  let arg : WordQuery pairJob (fun s => frameWord (ratWord (s.1.1.base s.1.2))
      (ratWord (s.1.1.increment s.2.1 s.2.2))) :=
    WordQuery.pair (input := pairJob) (first := fun s => ratWord (s.1.1.base s.1.2))
      (second := fun s => ratWord (s.1.1.increment s.2.1 s.2.2)) base priceChange
  ⟨arg.machine.compose Machine.addRat,fun s => by
    refine Machine.runs_compose _ _ _ _ _ (arg.runs s) ?_
    unfold stepCharge
    exact Machine.runs_addRat _ _⟩

private def stepRowWord (s : PairJob) : Word :=
  frameWord (natWord (s.1.1.node (s.1.1.start s.1.2) s.2.1).val)
    (frameWord (natWord (s.1.1.node (s.1.1.finish s.1.2) s.2.2).val)
      (frameWord [s.1.1.stepEnabled (s.1.2,s.2)] (ratWord (s.1.1.stepCharge (s.1.2,s.2)))))

private def stepRow : WordQuery pairJob stepRowWord :=
  let raw := WordQuery.id pairJob
  let n : WordQuery pairJob (fun s => List.replicate (s.1.1.labels+1) true) :=
    raw.right.right.right.right.left.nextTicks
  let src := nodeValue (a := fun s => s.1.1) (p := fun s => s.1.1.start s.1.2) (e := fun s => s.2.1)
    n readPairStop.left raw.left.left
  let dest := nodeValue (a := fun s => s.1.1) (p := fun s => s.1.1.finish s.1.2) (e := fun s => s.2.2)
    n readPairStop.right.left raw.left.right
  (src.pair (dest.pair (stepFlag.pair stepPrice))).castOutput (right := stepRowWord)
    (fun s => by unfold stepRowWord; rfl)

private def jobList (a : SegmentRoutes) : List a.Job :=
  (List.finRange a.stops).flatMap fun i => (indexPairs (a.labels+1)).map fun p => (i,p)

private lemma jobList_eq (a : SegmentRoutes) :
    a.jobList = List.ofFn ((Equiv.prodCongr (Equiv.refl a.StopId) finProdFinEquiv |>.trans finProdFinEquiv).symm) := by
  change a.jobList = List.ofFn ((fun p : a.StopId × Fin ((a.labels+1)*(a.labels+1)) =>
      (p.1,finProdFinEquiv.symm p.2)) ∘ finProdFinEquiv.symm)
  rw [ofFn_prod]
  simp only [jobList]
  congr 1
  funext i
  have h : (fun j : Fin ((a.labels+1)*(a.labels+1)) => (i,finProdFinEquiv.symm j)) =
      (fun p : a.Memory × a.Memory => (i,p)) ∘ finProdFinEquiv.symm := rfl
  rw [h,ofFn_prod]
  simp only [indexPairs,List.map_flatMap,List.map_ofFn,Function.comp_def,id_eq,← List.ofFn_id]

private def perStop {f : PairJob → Word} (r : WordQuery pairJob f) :
    WordQuery stopJob (fun x => wordBatch ((indexPairs (x.1.labels+1)).map fun p => f ⟨x,p⟩)) :=
  let raw := WordQuery.id stopJob
  let size : WordQuery stopJob (fun x => List.replicate (x.1.labels+1) true) := raw.right.right.right.left.nextTicks
  let pairs := size.mapOutput Machine.listIndexPairs fun x => Machine.runs_listIndexPairs (x.1.labels+1)
  (raw.pair pairs).mapOutput (Machine.mapSharedRecords r.frame.machine) fun x => by
    have h := Machine.runs_mapSharedRecords r.frame.machine (stopJob x) (indexPairs (x.1.labels+1)) indexPairWord
      (fun p => batchEntryWord (f ⟨x,p⟩)) (fun p _ => r.frame.runs ⟨x,p⟩)
    simpa only [wordBatch,List.flatMap_map,Function.comp_def] using h

private def collectJobs {f : PairJob → Word} (r : WordQuery pairJob f) :
    WordQuery input (fun a => wordBatch (a.jobList.map fun j => f ⟨⟨a,j.1⟩,j.2⟩)) :=
  let raw := WordQuery.id input
  ((raw.right.left.pair raw).indexed (dataWord := input) (entry := fun a i =>
    wordBatch ((indexPairs (a.labels+1)).map fun p => f ⟨⟨a,i⟩,p⟩)) (perStop r)).castOutput fun a => by
    rw [List.ofFn_eq_map,← List.flatMap_def]
    simp only [jobList,wordBatch,List.flatMap_map,List.flatMap_assoc,Function.comp_def]

private def fallbackPrice : WordQuery input (fun a => ratWord (1 + ∑ j : a.Job,a.stepCharge j)) :=
  let terms := collectJobs stepPrice
  let total : WordQuery input (fun a => ratWord (∑ j : a.Job,a.stepCharge j)) :=
    terms.mapOutput Machine.sumRat fun a => by
      have h := Machine.runs_sumRat (a.jobList.map a.stepCharge)
      rw [jobList_eq,List.map_ofFn,List.sum_ofFn] at h
      have hSum := Fintype.sum_equiv
        (Equiv.prodCongr (Equiv.refl a.StopId) finProdFinEquiv |>.trans finProdFinEquiv).symm
        (a.stepCharge ∘ (Equiv.prodCongr (Equiv.refl a.StopId) finProdFinEquiv |>.trans finProdFinEquiv).symm)
        a.stepCharge (fun _ => rfl)
      rw [hSum] at h
      simpa only [jobList_eq,List.map_ofFn,Function.comp_def,stepPrice] using h
  (WordQuery.const input (ratWord 1)).addRat total

private def nodeCount : WordQuery input (fun a => List.replicate ((a.width+1)*(a.labels+1)+1) true) :=
  let raw := WordQuery.id input
  (unaryMultiply raw.left.nextTicks raw.right.right.left.nextTicks).nextTicks

private def sinkValue : WordQuery input (fun a => natWord a.sink.val) :=
  let raw := WordQuery.id input
  (unaryMultiply raw.left.nextTicks raw.right.right.left.nextTicks).natValue

private def sourceValue : WordQuery input (fun a => natWord a.source.val) :=
  ((WordQuery.id input).right.right.left.natValue).castOutput fun a => by
    simp [source,node_value]

@[expose] def rootRow (a : SegmentRoutes) (j : a.Ways) : Word :=
  frameWord (natWord (a.rawTail j).val) (frameWord (natWord (a.rawHead j).val)
    (frameWord [a.rawEnabled j] (ratWord (a.rawPrice j))))

private def fallbackRow : WordQuery input (fun a => a.rootRow (.inr (.inr 0))) :=
  sourceValue.pair (sinkValue.pair ((WordQuery.const input [true]).pair fallbackPrice))

private abbrev FinishJob := (a : SegmentRoutes) × a.Memory

@[reducible] private def finishJob (x : FinishJob) : Word := frameWord (List.replicate x.2.val true) x.1.input

private def finishRow : WordQuery finishJob (fun x => x.1.rootRow (.inr (.inl x.2))) :=
  let raw := WordQuery.id finishJob
  let size : WordQuery finishJob (fun x => List.replicate (x.1.labels+1) true) := raw.right.right.right.left.nextTicks
  let p := nodeValue (a := fun x => x.1) (p := fun x => Fin.last x.1.width) (e := fun x => x.2) size raw.right.left raw.left
  (p.pair ((raw.right.pipe (sinkValue.reindex (fun x : FinishJob => x.1))).pair
    ((WordQuery.const finishJob [true]).pair (WordQuery.const finishJob (ratWord 0))))).castOutput
      (right := fun x => x.1.rootRow (.inr (.inl x.2))) (fun x => by rw [rootRow]; rfl)

private abbrev FreeJob := (a : SegmentRoutes) × a.Node

@[reducible] private def freeJob (x : FreeJob) : Word := frameWord (List.replicate x.2.val true) x.1.input
private def freeRowWord (x : FreeJob) : Word :=
  frameWord (natWord x.1.sink.val) (frameWord (natWord x.2.val) (frameWord [true] (ratWord 0)))

private def freeRow : WordQuery freeJob freeRowWord :=
  let raw := WordQuery.id freeJob
  (raw.right.pipe (sinkValue.reindex (fun x : FreeJob => x.1))).pair
    (raw.left.natValue.pair ((WordQuery.const freeJob [true]).pair (WordQuery.const freeJob (ratWord 0))))

private def transitionCount : WordQuery input (fun a => List.replicate a.network.m true) :=
  let raw := WordQuery.id input
  let memory := raw.right.right.left.nextTicks
  let stop := raw.right.left
  unaryAdd (unaryMultiply stop (unaryMultiply memory memory)) memory.nextTicks

private lemma rooted_rows (a : SegmentRoutes) :
    wordBatch (List.ofFn (a.network.rooted a.network.spend a.network.enabled).row) =
      wordBatch (a.jobList.map fun j => stepRowWord ⟨⟨a,j.1⟩,j.2⟩) ++
      (wordBatch (List.ofFn fun e : a.Memory => a.rootRow (.inr (.inl e))) ++
        (batchEntryWord (a.rootRow (.inr (.inr 0))) ++ wordBatch (List.ofFn fun v : a.Node => freeRowWord ⟨a,v⟩))) := by
  have hRow (i : a.Transition) : (a.network.rooted a.network.spend a.network.enabled).row (i.castAdd a.network.n) =
      a.rootRow (a.code.symm i) := by
    simp only [RootedPurchaseNetwork.row,RouteNetwork.rooted,Fin.addCases_left,rootRow,network,Function.comp_apply]
  have hFree (i : a.Node) : (a.network.rooted a.network.spend a.network.enabled).row (i.natAdd a.network.m) = freeRowWord ⟨a,i⟩ := by
    simp only [RootedPurchaseNetwork.row,RouteNetwork.rooted,Fin.addCases_right,freeRowWord,network,id_eq]
  have hAll : (a.network.rooted a.network.spend a.network.enabled).row =
      Fin.append (fun i : a.Transition => a.rootRow (a.code.symm i)) (fun i : a.Node => freeRowWord ⟨a,i⟩) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left,hRow]
    · intro j
      rw [Fin.append_right,hFree]
  rw [hAll,List.ofFn_fin_append]
  let K := a.stops*((a.labels+1)*(a.labels+1))
  have hWay : (fun i : a.Transition => a.rootRow (a.code.symm i)) =
      Fin.append (fun i : Fin K => stepRowWord ⟨⟨a,((Equiv.prodCongr (Equiv.refl a.StopId) finProdFinEquiv |>.trans finProdFinEquiv).symm i).1⟩,
        ((Equiv.prodCongr (Equiv.refl a.StopId) finProdFinEquiv |>.trans finProdFinEquiv).symm i).2⟩)
        (Fin.append (fun j : a.Memory => a.rootRow (.inr (.inl j))) (fun _ : Fin 1 => a.rootRow (.inr (.inr 0)))) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      simp only [code,Equiv.symm_trans_apply,finSumFinEquiv_symm_apply_castAdd,Equiv.sumCongr_symm,Equiv.sumCongr_apply,Sum.map_inl]
      rfl
    · intro j
      rw [Fin.append_right]
      refine Fin.addCases ?_ ?_ j
      · intro t
        rw [Fin.append_left]
        simp only [code,Equiv.symm_trans_apply,finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_symm,Equiv.sumCongr_apply,Sum.map_inr,finSumFinEquiv_symm_apply_castAdd]
      · intro t
        obtain rfl : t = (0 : Fin 1) := Subsingleton.elim _ _
        rw [Fin.append_right]
        simp [code,Equiv.symm_trans_apply,finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_symm,Equiv.sumCongr_apply,Sum.map_inr,rawHead,rawTail,rawPrice,rawEnabled,rootRow]
  rw [hWay,List.ofFn_fin_append,List.ofFn_fin_append,jobList_eq,List.map_ofFn]
  simp only [wordBatch,List.flatMap_append,List.ofFn_succ,List.ofFn_zero,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,Function.comp_def]
  rfl

def routeQuery : WordQuery input (fun a => a.network.word) :=
  let raw := WordQuery.id input
  let ways := transitionCount
  let nodes := nodeCount
  let steps := collectJobs stepRow
  let closes := (raw.right.right.left.nextTicks.pair raw).indexedFramed (dataWord := input)
    (entry := fun a i => a.rootRow (.inr (.inl i))) finishRow
  let free := (nodes.pair raw).indexedFramed (dataWord := input) (entry := fun a i => freeRowWord ⟨a,i⟩) freeRow
  let headers := (nodes.pair (unaryAdd ways nodes)).pair
    ((sourceValue.pair (WordQuery.const input (ratWord 1))).pair (steps.append (closes.append (fallbackRow.frame.append free))))
  (ways.pair headers).castOutput (right := fun a => a.network.word) fun a => by
    unfold RouteNetwork.word RootedPurchaseNetwork.word
    rw [rooted_rows]
    rfl

end WeightedECSS.Frontier.SegmentRoutes
