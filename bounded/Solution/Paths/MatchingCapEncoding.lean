module

public import Solution.Paths.MatchingFaces
public import Solution.Optimization.VectorArithmetic
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.NaturalComparison
import Solution.Machines.RationalComparison
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Cap the weight of each arc by the total weight at its selected endpoint. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

@[expose] def MatchingSystem.rankRecord {m k : ℕ} (B : MatchingSystem (Fin m) (Fin k) (Fin k)) (a : Fin m) : Word :=
  frameWord (natWord (B.left a).val) (natWord (B.right a).val)

@[expose] def MatchingSystem.rankTable {m k : ℕ} (B : MatchingSystem (Fin m) (Fin k) (Fin k)) : Word :=
  wordBatch (List.ofFn B.rankRecord)

@[expose] def MatchingSystem.side {m k : ℕ} (B : MatchingSystem (Fin m) (Fin k) (Fin k)) (tail : Bool) :=
  if tail then B.left else B.right

private noncomputable def weightInFiber (tail : Bool) : Machine :=
  let i := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let key := args.compose Machine.keepFrameContext
  let body := args.compose Machine.takeFramePayload
  let ranks := body.compose Machine.keepFrameContext
  let ps := body.compose Machine.takeFramePayload
  let label := ((i.pairOutput ranks).compose Machine.batchAt).compose
    (if tail then Machine.keepFrameContext else Machine.takeFramePayload)
  let value := (i.pairOutput ps).compose Machine.ratWordAt
  let same := (label.pairOutput key).compose Machine.equalNat
  same.runWhen (value.compose Machine.frameEntry)

private lemma runs_weightInFiber {m k : ℕ} (B : MatchingSystem (Fin m) (Fin k) (Fin k)) (tail : Bool)
    (p : Fin m → ℚ) (v : Fin k) (i : Fin m) :
    (weightInFiber tail).runs (frameWord (List.replicate i.val true)
      (frameWord (natWord v.val) (frameWord B.rankTable (vectorWord p))))
      (if B.side tail i = v then batchEntryWord (ratWord (p i)) else []) := by
  let index := List.replicate i.val true
  let row := B.rankRecord i
  let ctx := frameWord B.rankTable (vectorWord p)
  let args := frameWord (natWord v.val) ctx
  let input := frameWord index args
  have hi := Machine.runs_keepFrameContext index args
  have ha := Machine.runs_takeFramePayload index args
  have hk := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext (natWord v.val) ctx)
  have hCtx := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload (natWord v.val) ctx)
  have hT := Machine.runs_compose _ _ _ _ _ hCtx (Machine.runs_keepFrameContext B.rankTable (vectorWord p))
  have hp := Machine.runs_compose _ _ _ _ _ hCtx (Machine.runs_takeFramePayload B.rankTable (vectorWord p))
  have hAt := Machine.runs_batchAt (List.ofFn B.rankRecord) i.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hAt
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hT) hAt
  have hLabel : ((if tail then Machine.keepFrameContext else Machine.takeFramePayload)).runs row (natWord (B.side tail i).val) := by
    cases tail
    · exact Machine.runs_takeFramePayload (natWord (B.left i).val) (natWord (B.right i).val)
    · exact Machine.runs_keepFrameContext (natWord (B.left i).val) (natWord (B.right i).val)
  have hl := Machine.runs_compose _ _ _ _ _ hRow hLabel
  have hSame := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hl hk)
    (Machine.runs_equalNat (B.side tail i).val v.val)
  simp only [Fin.val_inj] at hSame
  have hAtP := Machine.runs_ratWordAt (List.ofFn p) [] i.val (by simp)
  simp only [List.append_nil,List.getElem_ofFn,Fin.eta] at hAtP
  have hP := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hp) hAtP
  have hFrame := Machine.runs_frameEntry (ratWord (p i))
  have he : frameWord (ratWord (p i)) [] = batchEntryWord (ratWord (p i)) := by simp [frameWord,batchEntryWord]
  rw [he] at hFrame
  have h := Machine.runs_runWhen _ _ hSame (fun _ => Machine.runs_compose _ _ _ _ _ hP hFrame)
  simpa only [weightInFiber,decide_eq_true_eq] using h

private noncomputable def matchingLoadMachine (tail : Bool) : Machine :=
  (Machine.indexedBatch (weightInFiber tail)).compose Machine.sumRat

private lemma runs_matchingLoadMachine {m k : ℕ} (B : MatchingSystem (Fin m) (Fin k) (Fin k)) (tail : Bool)
    (p : Fin m → ℚ) (v : Fin k) :
    (matchingLoadMachine tail).runs (frameWord (List.replicate m true)
      (frameWord (natWord v.val) (frameWord B.rankTable (vectorWord p))))
      (ratWord (matchingLoad (B.side tail) p v)) := by
  let good := (List.finRange m).filter (fun i => decide (B.side tail i = v))
  have hWord : (List.ofFn fun i : Fin m => if B.side tail i = v then batchEntryWord (ratWord (p i)) else []).flatten =
      wordBatch (good.map (fun i => ratWord (p i))) := by
    rw [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map]
    simp only [wordBatch,good,List.flatMap_map,id_eq]
    generalize List.finRange m = xs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      by_cases hi : B.side tail i = v <;> simp [hi,ih]
  have hBatch := Machine.runs_indexedBatch (weightInFiber tail) m
    (frameWord (natWord v.val) (frameWord B.rankTable (vectorWord p))) _ (runs_weightInFiber B tail p v)
  rw [hWord] at hBatch
  have hSum : (good.map p).sum = matchingLoad (B.side tail) p v := by
    let U := (univ : Finset (Fin m)).filter (fun i => B.side tail i = v)
    have hg : good.toFinset = U := by ext i; simp [good,U]
    have hn := (List.nodup_finRange m).filter (fun i => decide (B.side tail i = v))
    rw [← List.sum_toFinset p hn,hg]
    apply sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp [U]
  have hs := Machine.runs_sumRat (good.map p)
  simp only [hSum,List.map_map,Function.comp_def] at hs
  exact Machine.runs_compose _ _ _ _ _ hBatch hs

private noncomputable def floorAtOne : Machine :=
  let one := Machine.constantWord (ratWord 1)
  let q := (Machine.identityWord.concatOutput one).compose Machine.lessRat
  q.chooseQuery one Machine.identityWord

private lemma runs_floorAtOne (p : ℚ) : floorAtOne.runs (ratWord p) (ratWord (max 1 p)) := by
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ _ _ _
    (Machine.runs_identityWord (ratWord p)) (Machine.runs_constantWord (ratWord p) (ratWord 1))) (Machine.runs_lessRat p 1)
  exact Machine.runs_chooseQuery _ _ _ h
    (fun h => by simpa only [max_eq_left (of_decide_eq_true h).le] using Machine.runs_constantWord (ratWord p) (ratWord 1))
    (fun h => by simpa only [max_eq_right (le_of_not_gt (of_decide_eq_false h))] using Machine.runs_identityWord (ratWord p))

private noncomputable def capMatchingAt (tail : Bool) : Machine :=
  let i := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let dim := rest.compose Machine.keepFrameContext
  let ctx := rest.compose Machine.takeFramePayload
  let labels := ctx.compose Machine.keepFrameContext
  let weights := ctx.compose Machine.takeFramePayload
  let row := (i.pairOutput labels).compose Machine.batchAt
  let label := row.compose (if tail then Machine.keepFrameContext else Machine.takeFramePayload)
  let p := (i.pairOutput weights).compose Machine.ratWordAt
  let load := (dim.pairOutput (label.pairOutput ctx)).compose ((matchingLoadMachine tail).compose floorAtOne)
  (p.pairOutput load).compose Machine.divideRat

private lemma runs_capMatchingAt {m k : ℕ} (B : MatchingSystem (Fin m) (Fin k) (Fin k)) (tail : Bool)
    (p : Fin m → ℚ) (i : Fin m) :
    (capMatchingAt tail).runs (frameWord (List.replicate i.val true)
      (frameWord (List.replicate m true) (frameWord B.rankTable (vectorWord p))))
      (ratWord (capSide (B.side tail) p i)) := by
  let index := List.replicate i.val true
  let width := List.replicate m true
  let ctx := frameWord B.rankTable (vectorWord p)
  let rest := frameWord width ctx
  let input := frameWord index rest
  have hi := Machine.runs_keepFrameContext index rest
  have hd := Machine.runs_takeFramePayload index rest
  have hn := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext width ctx)
  have hc := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload width ctx)
  have ht := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_keepFrameContext B.rankTable (vectorWord p))
  have hw := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_takeFramePayload B.rankTable (vectorWord p))
  have hAt := Machine.runs_batchAt (List.ofFn B.rankRecord) i.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hAt
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi ht) hAt
  have hl : (if tail then Machine.keepFrameContext else Machine.takeFramePayload).runs
      (B.rankRecord i) (natWord (B.side tail i).val) := by
    cases tail
    · exact Machine.runs_takeFramePayload (natWord (B.left i).val) (natWord (B.right i).val)
    · exact Machine.runs_keepFrameContext (natWord (B.left i).val) (natWord (B.right i).val)
  have hLabel := Machine.runs_compose _ _ _ _ _ hRow hl
  have hArgs := Machine.runs_pairOutput _ _ input _ _ hn (Machine.runs_pairOutput _ _ input _ _ hLabel hc)
  have hLoad := runs_matchingLoadMachine B tail p (B.side tail i)
  have hDen := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_compose _ _ _ _ _ hLoad
    (runs_floorAtOne (matchingLoad (B.side tail) p (B.side tail i))))
  have hAtP := Machine.runs_ratWordAt (List.ofFn p) [] i.val (by simp)
  simp only [List.append_nil,List.getElem_ofFn,Fin.eta] at hAtP
  have hP := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hw) hAtP
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hP hDen)
    (Machine.runs_divideRat (p i) _ ((zero_lt_one.trans_le (le_max_left _ _)).ne'))

/-- Cap one side of a rational matching vector. -/
noncomputable def Machine.capMatching (tail : Bool) : Machine :=
  (Machine.keepFrameContext.pairOutput Machine.identityWord).compose (Machine.indexedBatch (capMatchingAt tail))

theorem Machine.runs_capMatching {m k : ℕ} (B : MatchingSystem (Fin m) (Fin k) (Fin k)) (tail : Bool)
    (p : Fin m → ℚ) :
    (Machine.capMatching tail).runs (frameWord (List.replicate m true) (frameWord B.rankTable (vectorWord p)))
      (vectorWord (capSide (B.side tail) p)) := by
  let width := List.replicate m true
  let ctx := frameWord B.rankTable (vectorWord p)
  let input := frameWord width ctx
  have h := Machine.runs_indexedBatch (capMatchingAt tail) m input _ (runs_capMatchingAt B tail p)
  have hOut := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _
    (Machine.runs_keepFrameContext width ctx) (Machine.runs_identityWord input)) h
  simpa only [Machine.capMatching,input,width,ctx,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def] using hOut

end BoundedWeights
