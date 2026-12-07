module

public import Solution.Optimization.LPFields
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.EdgeEndpoints
import Solution.Machines.FlagCounts
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Form the product of two LPs, with each block of constraints on its own coordinates. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def RationalLP.padRow (left : Bool) (n : ℕ) (r : ℚ × List ℚ) : ℚ × List ℚ :=
  (r.1, if left then List.replicate n 0 ++ r.2 else r.2 ++ List.replicate n 0)

@[expose] def RationalLP.product (P Q : RationalLP) : RationalLP :=
  (P.1 ++ Q.1, P.2.map (padRow false Q.1.length) ++ Q.2.map (padRow true P.1.length))

lemma lpDot_zero (p : List ℚ) (n : ℕ) : lpDot (List.replicate n 0) p = 0 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    cases p with
    | nil => simp [lpDot]
    | cons a p =>
      simpa only [lpDot,List.replicate_succ,List.zipWith_cons_cons,List.sum_cons,zero_mul,zero_add] using ih p

lemma lpDot_append (a b p q : List ℚ) (h : a.length = p.length) :
    lpDot (a ++ b) (p ++ q) = lpDot a p + lpDot b q := by
  simp only [lpDot,List.zipWith_append h,List.sum_append]

lemma RationalLP.product_feasible_append (P Q : RationalLP)
    (hP : ∀ row ∈ P.2, row.2.length = P.1.length) (_hQ : ∀ row ∈ Q.2, row.2.length = Q.1.length)
    (p q : List ℚ) (hp : p.length = P.1.length) (hq : q.length = Q.1.length) :
    (P.product Q).feasible (p ++ q) ↔ P.feasible p ∧ Q.feasible q := by
  have h₁ (row : ℚ × List ℚ) (hr : row ∈ P.2) :
      lpDot (row.2 ++ List.replicate Q.1.length 0) (p ++ q) = lpDot row.2 p := by
    rw [lpDot_append _ _ _ _ ((hP row hr).trans hp.symm),lpDot_zero,add_zero]
  have h₂ (row : ℚ × List ℚ) :
      lpDot (List.replicate P.1.length 0 ++ row.2) (p ++ q) = lpDot row.2 q := by
    rw [lpDot_append _ _ _ _ (by simp [hp]),lpDot_zero,zero_add]
  constructor
  · intro h
    refine ⟨⟨hp,fun r hr => ?_⟩,⟨hq,fun r hr => ?_⟩⟩
    · have hRow := h.2 ⟨r.1,r.2 ++ List.replicate Q.1.length 0⟩ (List.mem_append_left _
        (List.mem_map.mpr ⟨r,hr,rfl⟩))
      rwa [h₁ r hr] at hRow
    · have hRow := h.2 ⟨r.1,List.replicate P.1.length 0 ++ r.2⟩ (List.mem_append_right _
        (List.mem_map.mpr ⟨r,hr,rfl⟩))
      rwa [h₂ r] at hRow
  · rintro ⟨hPf,hQf⟩
    refine ⟨by simp [product,hp,hq],?_⟩
    intro row hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨r,hm,rfl⟩ := List.mem_map.mp h
      simpa only [padRow,Bool.false_eq_true,ite_false,h₁ r hm] using hPf.2 r hm
    · obtain ⟨r,hm,rfl⟩ := List.mem_map.mp h
      simpa only [padRow,ite_true,h₂ r] using hQf.2 r hm

lemma RationalLP.product_rectangular (P Q : RationalLP)
    (hP : ∀ row ∈ P.2, row.2.length = P.1.length) (hQ : ∀ row ∈ Q.2, row.2.length = Q.1.length) :
    ∀ row ∈ (P.product Q).2, row.2.length = (P.product Q).1.length := by
  intro row hr
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨r,hm,rfl⟩ := List.mem_map.mp h
    simp [padRow,product,hP r hm]
  · obtain ⟨r,hm,rfl⟩ := List.mem_map.mp h
    simp [padRow,product,hQ r hm]

lemma RationalLP.product_split (P Q : RationalLP)
    (hP : ∀ row ∈ P.2, row.2.length = P.1.length) (hQ : ∀ row ∈ Q.2, row.2.length = Q.1.length)
    (z : List ℚ) (hz : (P.product Q).feasible z) :
    ∃ p q, z = p ++ q ∧ P.feasible p ∧ Q.feasible q := by
  let p := z.take P.1.length
  let q := z.drop P.1.length
  have hlen : z.length = P.1.length + Q.1.length := hz.1.trans List.length_append
  have hp : p.length = P.1.length := List.length_take_of_le (by omega)
  have hq : q.length = Q.1.length := by simp only [q,List.length_drop,hlen,Nat.add_sub_cancel_left]
  have he : p ++ q = z := List.take_append_drop _ _
  exact ⟨p,q,he.symm,(P.product_feasible_append Q hP hQ p q hp hq).mp (he.symm ▸ hz)⟩

lemma RationalLP.product_bounded (P Q : RationalLP)
    (hP : ∀ row ∈ P.2, row.2.length = P.1.length) (hQ : ∀ row ∈ Q.2, row.2.length = Q.1.length)
    (hp : P.bounded) (hq : Q.bounded) : (P.product Q).bounded := by
  obtain ⟨b,hb⟩ := hp
  obtain ⟨c,hc⟩ := hq
  refine ⟨max b c,fun z hz u hu => ?_⟩
  obtain ⟨p,q,rfl,hp',hq'⟩ := P.product_split Q hP hQ z hz
  rcases List.mem_append.mp hu with h | h
  · exact (hb p hp' u h).trans (le_max_left _ _)
  · exact (hc q hq' u h).trans (le_max_right _ _)

private lemma runs_countUnary (n : ℕ) : Machine.countFlags.runs (List.replicate n true) (natWord n) := by
  simpa only [List.countP_replicate,id_eq,ite_true] using Machine.runs_countFlags (List.replicate n true)

private noncomputable def padRowAt (left : Bool) : Machine :=
  let i := Machine.contextUnaryField
  let args := Machine.takeFramePayload
  let size := args.compose Machine.keepFrameContext
  let fields := args.compose Machine.takeFramePayload
  let n := fields.compose Machine.keepFrameContext
  let dataWord := (fields.compose Machine.takeFramePayload).compose Machine.takeFramePayload
  let row := (i.concatOutput (n.pairOutput dataWord)).compose Machine.lpRowAt
  let rhs := row.compose Machine.readRatWord
  let coeffs := row.compose Machine.dropRatWord
  let zero := size.compose (Machine.mapWord (fun _ => ratWord 0) [])
  if left then rhs.concatOutput (zero.concatOutput coeffs) else row.concatOutput zero

private lemma runs_padRowAt (left : Bool) (n : ℕ) (P : RationalLP)
    (hP : ∀ row ∈ P.2, row.2.length = P.1.length) (i : Fin P.2.length) :
    (padRowAt left).runs (frameWord (List.replicate i.val true) (frameWord (List.replicate n true) P.fields))
      (RationalLP.rowWord (RationalLP.padRow left n P.2[i.val])) := by
  let iWord := List.replicate i.val true
  let size := List.replicate n true
  let nWord := List.replicate P.1.length true
  let mWord := List.replicate P.2.length true
  let dataWord := P.records.flatMap ratWord
  let tail := frameWord mWord dataWord
  let args := frameWord size P.fields
  let w := frameWord iWord args
  let row := P.2[i.val]
  have hi := Machine.runs_contextUnaryField i.val args
  have ha := Machine.runs_takeFramePayload iWord args
  have hs := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext size P.fields)
  have hf := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload size P.fields)
  have hn := Machine.runs_compose _ _ _ _ _ hf (Machine.runs_keepFrameContext nWord tail)
  have ht := Machine.runs_compose _ _ _ _ _ hf (Machine.runs_takeFramePayload nWord tail)
  have hd := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_takeFramePayload mWord dataWord)
  have hRow := Machine.runs_compose _ _ _ _ _
    (Machine.runs_concatOutput _ _ w _ _ hi (Machine.runs_pairOutput _ _ w _ _ hn hd))
    (Machine.runs_lpRowAt P hP i)
  have hz := Machine.runs_mapWord (fun _ => ratWord 0) [] size
  have hZ : size.flatMap (fun _ => ratWord 0) = (List.replicate n (0:ℚ)).flatMap ratWord := by
    simp only [size,List.flatMap_replicate]
  rw [hZ,List.append_nil] at hz
  have hZero := Machine.runs_compose _ _ _ _ _ hs hz
  cases left
  · simpa only [padRowAt,RationalLP.padRow,RationalLP.rowWord,Bool.false_eq_true,ite_false,List.flatMap_append,List.append_assoc]
      using Machine.runs_concatOutput _ _ w _ _ hRow hZero
  · have hr := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_readRatWord row.1 (row.2.flatMap ratWord))
    have hc := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_dropRatWord row.1 (row.2.flatMap ratWord))
    simpa only [padRowAt,RationalLP.padRow,RationalLP.rowWord,ite_true,List.flatMap_append] using
      Machine.runs_concatOutput _ _ w _ _ hr (Machine.runs_concatOutput _ _ w _ _ hZero hc)

private noncomputable def padLPRows (left : Bool) : Machine :=
  let fields := Machine.takeFramePayload
  let m := (fields.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  (m.pairOutput Machine.identityWord).compose (Machine.indexedBatch (padRowAt left))

private lemma runs_padLPRows (left : Bool) (n : ℕ) (P : RationalLP) (hP : ∀ row ∈ P.2, row.2.length = P.1.length) :
    (padLPRows left).runs (frameWord (List.replicate n true) P.fields)
      ((P.2.map (RationalLP.padRow left n)).flatMap RationalLP.rowWord) := by
  let size := List.replicate n true
  let args := frameWord size P.fields
  let bound := List.replicate P.1.length true
  let m := List.replicate P.2.length true
  let records := P.records.flatMap ratWord
  have h := Machine.runs_takeFramePayload size P.fields
  have hm := Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ h
    (Machine.runs_takeFramePayload bound (frameWord m records))) (Machine.runs_keepFrameContext m records)
  have hb := Machine.runs_indexedBatch (padRowAt left) P.2.length args _ (runs_padRowAt left n P hP)
  have he : (List.ofFn fun i : Fin P.2.length => RationalLP.rowWord (RationalLP.padRow left n P.2[i.val])).flatten =
      (P.2.map (RationalLP.padRow left n)).flatMap RationalLP.rowWord := by
    rw [List.flatMap_def,List.map_map]
    congr 1
    simpa only [List.map_ofFn,Function.comp_def] using
      congrArg (List.map (RationalLP.rowWord ∘ RationalLP.padRow left n)) (List.ofFn_getElem (xs := P.2))
  rw [he] at hb
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ args _ _ hm (Machine.runs_identityWord args)) hb

private noncomputable def lpObjective : Machine :=
  let n := Machine.keepFrameContext
  let dataWord := (Machine.takeFramePayload.compose Machine.takeFramePayload)
  (n.pairOutput dataWord).compose Machine.takeRatWords

private lemma runs_lpObjective (P : RationalLP) :
    lpObjective.runs P.fields (P.1.flatMap ratWord) := by
  let bound := List.replicate P.1.length true
  let m := List.replicate P.2.length true
  let records := P.records.flatMap ratWord
  let tail := frameWord m records
  have hn := Machine.runs_keepFrameContext bound tail
  have h := Machine.runs_takeFramePayload bound tail
  have hD := Machine.runs_compose _ _ _ _ _ h (Machine.runs_takeFramePayload m records)
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ P.fields _ _ hn hD)
    (Machine.runs_takeRatWords P.1 _)

noncomputable def Machine.productLP : Machine :=
  let p := Machine.keepFrameContext.compose Machine.readLPFields
  let q := Machine.takeFramePayload.compose Machine.readLPFields
  let colP := p.compose Machine.keepFrameContext
  let colQ := q.compose Machine.keepFrameContext
  let rowP := (p.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let rowQ := (q.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let cols := (colP.concatOutput colQ).compose Machine.countFlags
  let rows := (rowP.concatOutput rowQ).compose Machine.countFlags
  let obj := (p.compose lpObjective).concatOutput (q.compose lpObjective)
  let first := (colQ.pairOutput p).compose (padLPRows false)
  let second := (colP.pairOutput q).compose (padLPRows true)
  cols.concatOutput (rows.concatOutput (obj.concatOutput (first.concatOutput second)))

theorem Machine.runs_productLP (P Q : RationalLP) (hP : ∀ row ∈ P.2, row.2.length = P.1.length)
    (hQ : ∀ row ∈ Q.2, row.2.length = Q.1.length) :
    Machine.productLP.runs (frameWord P.word Q.word) (P.product Q).word := by
  let w := frameWord P.word Q.word
  let nP := List.replicate P.1.length true
  let nQ := List.replicate Q.1.length true
  let mP := List.replicate P.2.length true
  let mQ := List.replicate Q.2.length true
  let tailP := frameWord mP (P.records.flatMap ratWord)
  let tailQ := frameWord mQ (Q.records.flatMap ratWord)
  have hp := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext P.word Q.word) (Machine.runs_readLPFields P)
  have hq := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload P.word Q.word) (Machine.runs_readLPFields Q)
  have hColP := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_keepFrameContext nP tailP)
  have hColQ := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_keepFrameContext nQ tailQ)
  have hTailP := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_takeFramePayload nP tailP)
  have hTailQ := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_takeFramePayload nQ tailQ)
  have hRowP := Machine.runs_compose _ _ _ _ _ hTailP (Machine.runs_keepFrameContext mP (P.records.flatMap ratWord))
  have hRowQ := Machine.runs_compose _ _ _ _ _ hTailQ (Machine.runs_keepFrameContext mQ (Q.records.flatMap ratWord))
  have hCols := Machine.runs_concatOutput _ _ w _ _ hColP hColQ
  have hRows := Machine.runs_concatOutput _ _ w _ _ hRowP hRowQ
  simp only [nP,nQ,mP,mQ,List.replicate_append_replicate] at hCols hRows
  have hCols' := Machine.runs_compose _ _ _ _ _ hCols (runs_countUnary (P.1.length+Q.1.length))
  have hRows' := Machine.runs_compose _ _ _ _ _ hRows (runs_countUnary (P.2.length+Q.2.length))
  have hObj := Machine.runs_concatOutput _ _ w _ _ (Machine.runs_compose _ _ _ _ _ hp (runs_lpObjective P))
    (Machine.runs_compose _ _ _ _ _ hq (runs_lpObjective Q))
  have hFirst := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hColQ hp)
    (runs_padLPRows false Q.1.length P hP)
  have hSecond := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hColP hq)
    (runs_padLPRows true P.1.length Q hQ)
  have h := Machine.runs_concatOutput _ _ w _ _ hCols' (Machine.runs_concatOutput _ _ w _ _ hRows'
    (Machine.runs_concatOutput _ _ w _ _ hObj (Machine.runs_concatOutput _ _ w _ _ hFirst hSecond)))
  simpa only [Machine.productLP,w,RationalLP.word_eq,RationalLP.product,List.length_append,List.length_map,List.flatMap_append,List.append_assoc] using h

end BoundedWeights
