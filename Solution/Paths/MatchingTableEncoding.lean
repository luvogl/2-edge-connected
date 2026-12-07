module

public import Solution.Paths.MatchingCapEncoding
public import Solution.Paths.MatchingFaceEncoding
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.NaturalComparison
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryBounds
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Build dense matching inequality rows from the two endpoint labels of each arc. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def matchingRowOrder (m k : ℕ) : Fin (1+(m+(k+k))) ≃ MatchingSystem.Row (A := Fin m) (L := Fin k) (R := Fin k) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finOneEquiv (finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)))

private inductive RowKind
  | mass | edge | tail | head

private def RowKind.const : RowKind → ℚ
  | .edge => 0
  | _ => 1

private def RowKind.nonzero : RowKind → ℚ
  | .edge => 1
  | _ => -1

private def rowFrom {m k : ℕ} : (t : RowKind) → Fin (match t with
    | .mass => 1
    | .edge => m
    | _ => k) → MatchingSystem.Row (A := Fin m) (L := Fin k) (R := Fin k)
  | .mass,_ => .inl ()
  | .edge,e => .inr (.inl e)
  | .tail,v => .inr (.inr (.inl v))
  | .head,v => .inr (.inr (.inr v))

private noncomputable def coeffValue (t : RowKind) (negate : Bool) : Machine :=
  let a := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let i := rest.compose Machine.keepFrameContext
  let table := (rest.compose Machine.takeFramePayload).compose Machine.takeFramePayload
  let row := (a.pairOutput table).compose Machine.batchAt
  let endpoint := match t with
    | .mass => Machine.constantWord (natWord 0)
    | .edge => a.compose Machine.unaryToNat
    | .tail => row.compose Machine.keepFrameContext
    | .head => row.compose Machine.takeFramePayload
  let key := i.compose Machine.unaryToNat
  let test := (endpoint.pairOutput key).compose Machine.equalNat
  let value := if negate then -t.nonzero else t.nonzero
  match t with
  | .mass => Machine.constantWord (ratWord 0)
  | _ => test.chooseQuery (Machine.constantWord (ratWord value)) (Machine.constantWord (ratWord 0))

private lemma runs_coeffValue {m k : ℕ} (B : MatchingSystem (Fin m) (Fin k) (Fin k)) (t : RowKind) (negate : Bool)
    (i : Fin (match t with | .mass => 1 | .edge => m | _ => k)) (a : Fin m) :
    let c := B.rowCoefficient (rowFrom t i) a
    (coeffValue t negate).runs (frameWord (List.replicate a.val true)
      (frameWord (List.replicate i.val true) (frameWord (List.replicate m true) B.rankTable)))
      (ratWord (if negate then -c else c)) := by
  let index := List.replicate a.val true
  let key := List.replicate i.val true
  let n := List.replicate m true
  let body := frameWord n B.rankTable
  let rest := frameWord key body
  let input := frameWord index rest
  have ha := Machine.runs_keepFrameContext index rest
  have hR := Machine.runs_takeFramePayload index rest
  have hi := Machine.runs_compose _ _ _ _ _ hR (Machine.runs_keepFrameContext key body)
  have hKey := Machine.runs_compose _ _ _ _ _ hi (Machine.runs_unaryToNat i.val)
  have hTail := Machine.runs_compose _ _ _ _ _ hR (Machine.runs_takeFramePayload key body)
  have ht := Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_takeFramePayload n B.rankTable)
  have hAt := Machine.runs_batchAt (List.ofFn B.rankRecord) a.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hAt
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ ha ht) hAt
  have hA := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_unaryToNat a.val)
  have hLeft := Machine.runs_compose _ _ _ _ _ hRow
    (Machine.runs_keepFrameContext (natWord (B.left a).val) (natWord (B.right a).val))
  have hRight := Machine.runs_compose _ _ _ _ _ hRow
    (Machine.runs_takeFramePayload (natWord (B.left a).val) (natWord (B.right a).val))
  have choose {query : Machine} {b : Bool} (h : query.runs input [b]) (value : ℚ) :
      (query.chooseQuery (Machine.constantWord (ratWord value)) (Machine.constantWord (ratWord 0))).runs
        input (ratWord (if b then value else 0)) :=
    Machine.runs_chooseQuery _ _ _ h
      (fun ht => by simpa only [ht,ite_true] using Machine.runs_constantWord input (ratWord value))
      (fun hf => by simpa only [hf,Bool.false_eq_true,ite_false] using Machine.runs_constantWord input (ratWord 0))
  unfold coeffValue
  cases t with
  | mass => simpa only [rowFrom,MatchingSystem.rowCoefficient,neg_zero,ite_self] using
      Machine.runs_constantWord input (ratWord 0)
  | edge =>
    have h := choose (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hA hKey)
      (Machine.runs_equalNat a.val i.val)) (if negate then -(1:ℚ) else 1)
    by_cases he : a = i <;> cases negate <;>
      simpa [rowFrom,MatchingSystem.rowCoefficient,RowKind.nonzero,Fin.val_inj,he,input,index,rest,key,body,n] using h
  | tail =>
    have h := choose (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hLeft hKey)
      (Machine.runs_equalNat (B.left a).val i.val)) (if negate then -(-1:ℚ) else -1)
    by_cases he : B.left a = i <;> cases negate <;>
      simpa [rowFrom,MatchingSystem.rowCoefficient,RowKind.nonzero,Fin.val_inj,he,input,index,rest,key,body,n] using h
  | head =>
    have h := choose (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hRight hKey)
      (Machine.runs_equalNat (B.right a).val i.val)) (if negate then -(-1:ℚ) else -1)
    by_cases he : B.right a = i <;> cases negate <;>
      simpa [rowFrom,MatchingSystem.rowCoefficient,RowKind.nonzero,Fin.val_inj,he,input,index,rest,key,body,n] using h

private noncomputable def rowVector (t : RowKind) (negate : Bool) : Machine :=
  let m := Machine.takeFramePayload.compose Machine.keepFrameContext
  (m.pairOutput Machine.identityWord).compose (Machine.indexedBatch (coeffValue t negate))

private lemma runs_rowVector {m k : ℕ} (B : MatchingSystem (Fin m) (Fin k) (Fin k)) (t : RowKind) (negate : Bool)
    (i : Fin (match t with | .mass => 1 | .edge => m | _ => k)) :
    (rowVector t negate).runs (frameWord (List.replicate i.val true)
      (frameWord (List.replicate m true) B.rankTable))
      (vectorWord (fun a => if negate then -B.rowCoefficient (rowFrom t i) a else B.rowCoefficient (rowFrom t i) a)) := by
  let width := List.replicate m true
  let key := List.replicate i.val true
  let rest := frameWord width B.rankTable
  let input := frameWord key rest
  have hWidth := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload key rest)
    (Machine.runs_keepFrameContext width B.rankTable)
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hWidth (Machine.runs_identityWord input))
    (Machine.runs_indexedBatch (coeffValue t negate) m input _ (runs_coeffValue B t negate i))
  simpa only [rowVector,input,key,rest,width,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def] using h

private noncomputable def emitMatchingRow (t : RowKind) : Machine :=
  let c := Machine.constantWord (ratWord t.const)
  let negC := Machine.constantWord (ratWord (-t.const))
  let v := rowVector t false
  let w := rowVector t true
  (((c.concatOutput v).pairOutput ((negC.concatOutput v).pairOutput (c.concatOutput w))).compose Machine.frameEntry)

private lemma runs_emitMatchingRow {m k : ℕ} (B : MatchingSystem (Fin m) (Fin k) (Fin k)) (t : RowKind)
    (i : Fin (match t with | .mass => 1 | .edge => m | _ => k)) :
    (emitMatchingRow t).runs (frameWord (List.replicate i.val true) (frameWord (List.replicate m true) B.rankTable))
      (batchEntryWord (B.affineRecord (rowFrom t i))) := by
  let input := frameWord (List.replicate i.val true) (frameWord (List.replicate m true) B.rankTable)
  have hConst : t.const = MatchingSystem.rowConstant (rowFrom (m := m) (k := k) t i) := by cases t <;> rfl
  have hc := Machine.runs_constantWord input (ratWord t.const)
  have hn := Machine.runs_constantWord input (ratWord (-t.const))
  have hv := runs_rowVector B t false i
  have hw := runs_rowVector B t true i
  simp only [Bool.false_eq_true,ite_false] at hv
  simp only [ite_true] at hw
  have h := Machine.runs_pairOutput _ _ input _ _ (Machine.runs_concatOutput _ _ input _ _ hc hv)
    (Machine.runs_pairOutput _ _ input _ _ (Machine.runs_concatOutput _ _ input _ _ hn hv)
      (Machine.runs_concatOutput _ _ input _ _ hc hw))
  let d := B.rowCoefficient (rowFrom t i)
  have he : frameWord (ratWord t.const ++ vectorWord d)
      (frameWord (ratWord (-t.const) ++ vectorWord d) (ratWord t.const ++ vectorWord (fun a => -d a))) = B.affineRecord (rowFrom t i) := by
    rw [hConst]
    rfl
  rw [he] at h
  exact Machine.runs_compose _ _ _ _ _ h (by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (B.affineRecord (rowFrom t i)))

noncomputable def Machine.assembleMatchingRows : Machine :=
  let m := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let k := args.compose Machine.keepFrameContext
  let rank := args.compose Machine.takeFramePayload
  let shared := m.pairOutput rank
  let width := (Machine.constantWord [true]).concatOutput (m.concatOutput (k.concatOutput k))
  let mass := ((Machine.constantWord []).pairOutput shared).compose (emitMatchingRow .mass)
  let edge := (m.pairOutput shared).compose (Machine.indexedBatch (emitMatchingRow .edge))
  let left := (k.pairOutput shared).compose (Machine.indexedBatch (emitMatchingRow .tail))
  let right := (k.pairOutput shared).compose (Machine.indexedBatch (emitMatchingRow .head))
  m.pairOutput (width.pairOutput (mass.concatOutput (edge.concatOutput (left.concatOutput right))))

set_option maxHeartbeats 650000 in
theorem Machine.runs_assembleMatchingRows {m k : ℕ} (B : MatchingSystem (Fin m) (Fin k) (Fin k)) :
    Machine.assembleMatchingRows.runs (frameWord (List.replicate m true) (frameWord (List.replicate k true) B.rankTable))
      (B.matchingTable (matchingRowOrder m k)) := by
  let mWord := List.replicate m true
  let kWord := List.replicate k true
  let args := frameWord kWord B.rankTable
  let input := frameWord mWord args
  let shared := frameWord mWord B.rankTable
  have hm := Machine.runs_keepFrameContext mWord args
  have ha := Machine.runs_takeFramePayload mWord args
  have hk := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext kWord B.rankTable)
  have hR := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload kWord B.rankTable)
  have hs := Machine.runs_pairOutput _ _ input _ _ hm hR
  have hCount := Machine.runs_concatOutput _ _ input _ _ (Machine.runs_constantWord input [true])
    (Machine.runs_concatOutput _ _ input _ _ hm (Machine.runs_concatOutput _ _ input _ _ hk hk))
  have hc : [true] ++ (mWord ++ (kWord ++ kWord)) = List.replicate (1+(m+(k+k))) true := by
    simp only [mWord,kWord,List.replicate_append_replicate,List.singleton_append,List.replicate_succ,Nat.add_comm 1]
  rw [hc] at hCount
  have hMass := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _
    (Machine.runs_constantWord input []) hs) (runs_emitMatchingRow B .mass (0 : Fin 1))
  have hEdge := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hm hs)
    (Machine.runs_indexedBatch (emitMatchingRow .edge) m shared _ (runs_emitMatchingRow B .edge))
  have hLeft := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hk hs)
    (Machine.runs_indexedBatch (emitMatchingRow .tail) k shared _ (runs_emitMatchingRow B .tail))
  have hRight := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hk hs)
    (Machine.runs_indexedBatch (emitMatchingRow .head) k shared _ (runs_emitMatchingRow B .head))
  have h := Machine.runs_concatOutput _ _ input _ _ hMass (Machine.runs_concatOutput _ _ input _ _ hEdge
    (Machine.runs_concatOutput _ _ input _ _ hLeft hRight))
  have hOrder : (List.ofFn fun i => B.affineRecord (matchingRowOrder m k i)) =
      B.affineRecord (.inl ()) :: ((List.ofFn fun e : Fin m => B.affineRecord (.inr (.inl e))) ++
        (List.ofFn fun u : Fin k => B.affineRecord (.inr (.inr (.inl u)))) ++
        (List.ofFn fun v : Fin k => B.affineRecord (.inr (.inr (.inr v))))) := by
    have hf : (fun i => B.affineRecord (matchingRowOrder m k i)) =
        Fin.append (fun _ : Fin 1 => B.affineRecord (.inl ()))
          (Fin.append (fun e : Fin m => B.affineRecord (.inr (.inl e)))
            (Fin.append (fun u : Fin k => B.affineRecord (.inr (.inr (.inl u))))
              (fun v : Fin k => B.affineRecord (.inr (.inr (.inr v)))))) := by
      funext i
      refine Fin.addCases ?_ (fun j => Fin.addCases ?_ (fun q => Fin.addCases ?_ ?_ q) j) i
      · intro j
        simp [matchingRowOrder,Fin.append_left]
      · intro j
        simp [matchingRowOrder,Fin.append_left,Fin.append_right]
      · intro j
        simp [matchingRowOrder,Fin.append_left,Fin.append_right]
      · intro j
        simp [matchingRowOrder,Fin.append_right]
        rw [← Fin.natAdd_eq_addNat k j,finSumFinEquiv_symm_apply_natAdd,Fin.append_right]
    rw [hf,List.ofFn_fin_append,List.ofFn_fin_append,List.ofFn_fin_append]
    simp only [List.ofFn_const,List.replicate_one,List.singleton_append,List.append_assoc]
  have hTableWord : batchEntryWord (B.affineRecord (rowFrom .mass (0 : Fin 1))) ++
      ((List.ofFn fun i : Fin m => batchEntryWord (B.affineRecord (rowFrom .edge i))).flatten ++
        ((List.ofFn fun i : Fin k => batchEntryWord (B.affineRecord (rowFrom .tail i))).flatten ++
          (List.ofFn fun i : Fin k => batchEntryWord (B.affineRecord (rowFrom .head i))).flatten)) =
      wordBatch (List.ofFn fun i => B.affineRecord (matchingRowOrder m k i)) := by
    rw [hOrder]
    simp only [wordBatch,List.flatMap_def,List.map_cons,List.map_append,List.flatten_cons,List.flatten_append,
      List.map_ofFn,Function.comp_def,rowFrom,List.append_assoc]
  rw [hTableWord] at h
  exact Machine.runs_pairOutput _ _ input _ _ hm (Machine.runs_pairOutput _ _ input _ _ hCount h)

end BoundedWeights
