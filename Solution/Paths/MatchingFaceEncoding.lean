module

public import Solution.Paths.MatchingSlackEncoding
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.RationalComparison
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryBounds
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Solution.Optimization.LPFields

/-! Write the normal and tight inequalities of the bipartite matching face. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def MatchingSystem.affineRecord {m : ℕ} {L R : Type} (B : MatchingSystem (Fin m) L R)
    (i : MatchingSystem.Row (A := Fin m) (L := L) (R := R)) : Word :=
  let c := MatchingSystem.rowConstant i
  let d := B.rowCoefficient i
  frameWord (affineRowWord c d) (frameWord (affineRowWord (-c) d) (affineRowWord c (fun a => -d a)))

@[expose] def MatchingSystem.matchingTable {m n : ℕ} {L R : Type} (B : MatchingSystem (Fin m) L R)
    (order : Fin n ≃ MatchingSystem.Row (A := Fin m) (L := L) (R := R)) : Word :=
  frameWord (List.replicate m true)
    (frameWord (List.replicate n true) (wordBatch (List.ofFn fun i => B.affineRecord (order i))))

private noncomputable def faceBoundRow : Machine :=
  let dim := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let current := rest.compose Machine.keepFrameContext
  let w := current.compose Machine.keepFrameContext
  let p := current.compose Machine.takeFramePayload
  let row := rest.compose Machine.takeFramePayload
  let affine := row.compose Machine.keepFrameContext
  let inequalities := row.compose Machine.takeFramePayload
  let normal := inequalities.compose Machine.keepFrameContext
  let reverse := inequalities.compose Machine.takeFramePayload
  let value := (dim.pairOutput (w.pairOutput (p.pairOutput affine))).compose Machine.affineValue
  let zero := Machine.constantWord (ratWord 0)
  let active := (zero.concatOutput value).compose Machine.lessRat
  let zeroRow := ((dim.compose (Machine.unaryLengthAffine 1 1)).pairOutput zero).compose Machine.repeatWord
  normal.concatOutput (active.chooseQuery zeroRow reverse)

private lemma runs_faceBoundRow {m : ℕ} {L R : Type} (B : MatchingSystem (Fin m) L R)
    (w : ℚ) (p : Fin m → ℚ) (hp : B.scaledFeasible w p) (i : MatchingSystem.Row (A := Fin m) (L := L) (R := R)) :
    faceBoundRow.runs (frameWord (List.replicate m true) (frameWord (frameWord (ratWord w) (vectorWord p)) (B.affineRecord i)))
      ((B.faceRows w p i).flatMap RationalLP.rowWord) := by
  let width := List.replicate m true
  let current := frameWord (ratWord w) (vectorWord p)
  let row := B.affineRecord i
  let c := MatchingSystem.rowConstant i
  let d := B.rowCoefficient i
  let affine := affineRowWord c d
  let normal := affineRowWord (-c) d
  let reverse := affineRowWord c (fun a => -d a)
  let comp := frameWord normal reverse
  let rest := frameWord current row
  let input := frameWord width rest
  have hDim := Machine.runs_keepFrameContext width rest
  have hRest := Machine.runs_takeFramePayload width rest
  have hCur := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_keepFrameContext current row)
  have hW := Machine.runs_compose _ _ _ _ _ hCur (Machine.runs_keepFrameContext (ratWord w) (vectorWord p))
  have hP := Machine.runs_compose _ _ _ _ _ hCur (Machine.runs_takeFramePayload (ratWord w) (vectorWord p))
  have hRow := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_takeFramePayload current row)
  have hAffine := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_keepFrameContext affine comp)
  have hComp := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_takeFramePayload affine comp)
  have hNorm := Machine.runs_compose _ _ _ _ _ hComp (Machine.runs_keepFrameContext normal reverse)
  have hRev := Machine.runs_compose _ _ _ _ _ hComp (Machine.runs_takeFramePayload normal reverse)
  have hQ := Machine.runs_pairOutput _ _ input _ _ hDim (Machine.runs_pairOutput _ _ input _ _ hW
    (Machine.runs_pairOutput _ _ input _ _ hP hAffine))
  have hSlack := Machine.runs_compose _ _ _ _ _ hQ (Machine.runs_matchingSlack B w p i)
  have hZero := Machine.runs_constantWord input (ratWord 0)
  have hTest := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hZero hSlack)
    (Machine.runs_lessRat 0 (B.slack w p i))
  have hLength := Machine.runs_unaryLengthAffine 1 1 width
  simp only [width,List.length_replicate,Nat.mul_one] at hLength
  have hExtra := Machine.runs_compose _ _ _ _ _ hDim hLength
  have hz := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hExtra hZero)
    (Machine.runs_repeatWord (m+1) (ratWord 0))
  have hzForm : (List.replicate (m+1) (ratWord 0)).flatten = RationalLP.rowWord (0,List.replicate m 0) := by
    simp only [List.replicate_succ,List.flatten_cons,RationalLP.rowWord,List.flatMap_def,List.map_replicate]
  rw [hzForm] at hz
  have hChoice := Machine.runs_chooseQuery _ _ _
    (out := RationalLP.rowWord (if B.slack w p i = 0 then (c,List.ofFn (fun a => -d a)) else (0,List.replicate m 0))) hTest
    (fun h => by simpa only [ite_eq_right (ne_of_gt (of_decide_eq_true h))] using hz)
    (fun h => by
      have hz' : B.slack w p i = 0 := le_antisymm (le_of_not_gt (of_decide_eq_false h)) (hp i)
      simpa only [ite_eq_left hz',RationalLP.rowWord,reverse,affineRowWord,vectorWord] using hRev)
  have h := Machine.runs_concatOutput _ _ input _ _ hNorm hChoice
  by_cases hz' : B.slack w p i = 0
  · simpa only [faceBoundRow,MatchingSystem.faceRows,hz',ite_true,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      RationalLP.rowWord,normal,affineRowWord,vectorWord,input,width,rest,current,row,c,d] using h
  · simpa only [faceBoundRow,MatchingSystem.faceRows,ite_eq_right hz',List.flatMap_cons,List.flatMap_nil,List.append_nil,
      RationalLP.rowWord,normal,affineRowWord,vectorWord,input,width,rest,current,row,c,d] using h

noncomputable def Machine.matchingRowArgs : Machine :=
  let index := Machine.keepFrameContext
  let dataWord := Machine.takeFramePayload
  let width := dataWord.compose Machine.keepFrameContext
  let rest := dataWord.compose Machine.takeFramePayload
  let current := rest.compose Machine.keepFrameContext
  let rows := rest.compose Machine.takeFramePayload
  let row := (index.pairOutput rows).compose Machine.batchAt
  width.pairOutput (current.pairOutput row)

theorem Machine.runs_matchingRowArgs {n : ℕ} (rows : Fin n → Word) (width dataWord : Word) (j : Fin n) :
    Machine.matchingRowArgs.runs (frameWord (List.replicate j.val true)
      (frameWord width (frameWord dataWord (wordBatch (List.ofFn rows)))))
      (frameWord width (frameWord dataWord (rows j))) := by
  let rows := List.ofFn rows
  let table := wordBatch rows
  let cur := dataWord
  let shared := frameWord width (frameWord cur table)
  let pos := List.replicate j.val true
  let wIn := frameWord pos shared
  have hi := Machine.runs_keepFrameContext pos shared
  have hd := Machine.runs_takeFramePayload pos shared
  have hn := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext width (frameWord cur table))
  have hRest := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload width (frameWord cur table))
  have hc := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_keepFrameContext cur table)
  have ht := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_takeFramePayload cur table)
  have ha := Machine.runs_batchAt rows j.val (by simpa only [rows,List.length_ofFn] using j.isLt)
  simp only [rows,List.getElem_ofFn,Fin.eta] at ha
  have hr := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ wIn _ _ hi ht) ha
  exact Machine.runs_pairOutput _ _ wIn _ _ hn (Machine.runs_pairOutput _ _ wIn _ _ hc hr)

private noncomputable def readFaceBoundRow : Machine := Machine.matchingRowArgs.compose faceBoundRow

private lemma runs_readFaceBoundRow {m n : ℕ} {L R : Type} (B : MatchingSystem (Fin m) L R)
    (order : Fin n ≃ MatchingSystem.Row (A := Fin m) (L := L) (R := R))
    (w : ℚ) (p : Fin m → ℚ) (hp : B.scaledFeasible w p) (j : Fin n) :
    readFaceBoundRow.runs (frameWord (List.replicate j.val true)
      (frameWord (List.replicate m true) (frameWord (frameWord (ratWord w) (vectorWord p))
        (wordBatch (List.ofFn fun i => B.affineRecord (order i))))))
      ((B.faceRows w p (order j)).flatMap RationalLP.rowWord) :=
  Machine.runs_compose _ _ _ _ _
    (Machine.runs_matchingRowArgs (fun i => B.affineRecord (order i)) (List.replicate m true)
      (frameWord (ratWord w) (vectorWord p)) j)
    (runs_faceBoundRow B w p hp (order j))

noncomputable def Machine.matchingFaceLP : Machine :=
  let system := Machine.keepFrameContext
  let dim := system.compose Machine.keepFrameContext
  let rows := system.compose Machine.takeFramePayload
  let n := rows.compose Machine.keepFrameContext
  let table := rows.compose Machine.takeFramePayload
  let cur := Machine.takeFramePayload
  let natM := dim.compose Machine.unaryToNat
  let natN := (n.compose (Machine.unaryLengthAffine 2 0)).compose Machine.unaryToNat
  let cost := (dim.pairOutput (Machine.constantWord (ratWord 0))).compose Machine.repeatWord
  let inequalities := (n.pairOutput (dim.pairOutput (cur.pairOutput table))).compose
    (Machine.indexedBatch readFaceBoundRow)
  natM.concatOutput (natN.concatOutput (cost.concatOutput inequalities))

theorem Machine.runs_matchingFaceLP {m n : ℕ} {L R : Type} (B : MatchingSystem (Fin m) L R)
    (order : Fin n ≃ MatchingSystem.Row (A := Fin m) (L := L) (R := R))
    (w : ℚ) (p : Fin m → ℚ) (hp : B.scaledFeasible w p) :
    Machine.matchingFaceLP.runs (frameWord (B.matchingTable order) (frameWord (ratWord w) (vectorWord p)))
      (B.faceLP order w p).word := by
  let width := List.replicate m true
  let count := List.replicate n true
  let table := wordBatch (List.ofFn fun j => B.affineRecord (order j))
  let system := frameWord width (frameWord count table)
  let cur := frameWord (ratWord w) (vectorWord p)
  let input := frameWord system cur
  have hSys := Machine.runs_keepFrameContext system cur
  have hDim := Machine.runs_compose _ _ _ _ _ hSys (Machine.runs_keepFrameContext width (frameWord count table))
  have hTail := Machine.runs_compose _ _ _ _ _ hSys (Machine.runs_takeFramePayload width (frameWord count table))
  have hN := Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_keepFrameContext count table)
  have hTable := Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_takeFramePayload count table)
  have hCur := Machine.runs_takeFramePayload system cur
  have hM := Machine.runs_compose _ _ _ _ _ hDim (Machine.runs_unaryToNat m)
  have hTwo := Machine.runs_unaryLengthAffine 2 0 count
  simp only [count,List.length_replicate,Nat.add_zero] at hTwo
  have hn := Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hN hTwo)
    (Machine.runs_unaryToNat (n*2))
  have hCost := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hDim
    (Machine.runs_constantWord input (ratWord 0))) (Machine.runs_repeatWord m (ratWord 0))
  have hPrep := Machine.runs_pairOutput _ _ input _ _ hN
    (Machine.runs_pairOutput _ _ input _ _ hDim (Machine.runs_pairOutput _ _ input _ _ hCur hTable))
  have hRows := Machine.runs_compose _ _ _ _ _ hPrep
    (Machine.runs_indexedBatch readFaceBoundRow n (frameWord width (frameWord cur table)) _
      (runs_readFaceBoundRow B order w p hp))
  have hWord : (List.ofFn fun j => (B.faceRows w p (order j)).flatMap RationalLP.rowWord).flatten =
      ((List.ofFn order).flatMap (B.faceRows w p)).flatMap RationalLP.rowWord := by
    rw [List.flatMap_assoc,List.flatMap_def,List.map_ofFn]
    rfl
  rw [hWord] at hRows
  have hNum : ((List.ofFn order).flatMap (B.faceRows w p)).length = n*2 := by
    simp only [List.length_flatMap,List.map_ofFn,Function.comp_def,MatchingSystem.faceRows,List.length_cons,List.length_nil,
      List.ofFn_const,List.sum_replicate,nsmul_eq_mul]
    rfl
  have h := Machine.runs_concatOutput _ _ input _ _ hM (Machine.runs_concatOutput _ _ input _ _ hn
    (Machine.runs_concatOutput _ _ input _ _ hCost hRows))
  rw [RationalLP.word_eq]
  simp only [MatchingSystem.faceLP,List.length_replicate,hNum]
  simpa only [Machine.matchingFaceLP,MatchingSystem.matchingTable,List.flatMap_def,List.map_replicate,
    List.append_assoc,input,system,width,count,table,cur] using h

end BoundedWeights
