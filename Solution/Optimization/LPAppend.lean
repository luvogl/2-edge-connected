module

public import Solution.Optimization.LPFields
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.FlagCounts
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryLookups

/-! Append extra constraints without changing the existing LP variables. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def RationalLP.appendRows (P : RationalLP) (rows : List (ℚ × List ℚ)) : RationalLP :=
  (P.1,P.2 ++ rows)

lemma RationalLP.appendRows_feasible (P : RationalLP) (rows : List (ℚ × List ℚ)) (p : List ℚ) :
    (P.appendRows rows).feasible p ↔ P.feasible p ∧ ∀ row ∈ rows, row.1 ≤ lpDot row.2 p := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun row hr => h.2 row (List.mem_append_left _ hr)⟩,fun row hr => h.2 row (List.mem_append_right _ hr)⟩
  · rintro ⟨h,hnew⟩
    exact ⟨h.1,fun row hr => (List.mem_append.mp hr).elim (h.2 row) (hnew row)⟩

lemma RationalLP.appendRows_rectangular (P : RationalLP) (rows : List (ℚ × List ℚ))
    (hP : ∀ r ∈ P.2, r.2.length = P.1.length) (hR : ∀ r ∈ rows, r.2.length = P.1.length) :
    ∀ row ∈ (P.appendRows rows).2, row.2.length = (P.appendRows rows).1.length :=
  fun row h => (List.mem_append.mp h).elim (hP row) (hR row)

lemma RationalLP.appendRows_bounded (P : RationalLP) (rows : List (ℚ × List ℚ)) (hp : P.bounded) :
    (P.appendRows rows).bounded := by
  obtain ⟨b,hb⟩ := hp
  exact ⟨b,fun p h => hb p ((P.appendRows_feasible rows p).mp h).1⟩

noncomputable def Machine.appendLPRows : Machine :=
  let lp := Machine.keepFrameContext
  let cols := lp.compose Machine.readNatWord
  let rest := Machine.takeFramePayload
  let extra := rest.compose Machine.keepFrameContext
  let dataWord := rest.compose Machine.takeFramePayload
  let rows := ((lp.compose Machine.readLPFields).compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let count := (rows.concatOutput extra).compose Machine.countFlags
  let body := lp.compose (Machine.dropNatWord.compose Machine.dropNatWord)
  cols.concatOutput (count.concatOutput (body.concatOutput dataWord))

theorem Machine.runs_appendLPRows (P : RationalLP) (rows : List (ℚ × List ℚ)) :
    Machine.appendLPRows.runs (frameWord P.word (frameWord (List.replicate rows.length true) (rows.flatMap RationalLP.rowWord)))
      (P.appendRows rows).word := by
  let extra := List.replicate rows.length true
  let more := rows.flatMap RationalLP.rowWord
  let tail := frameWord extra more
  let w := frameWord P.word tail
  let body := P.1.flatMap ratWord ++ P.2.flatMap RationalLP.rowWord
  have hp := Machine.runs_keepFrameContext P.word tail
  have hs := Machine.runs_takeFramePayload P.word tail
  have hx := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_keepFrameContext extra more)
  have hd := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_takeFramePayload extra more)
  have hw : P.word = natWord P.1.length ++ (natWord P.2.length ++ body) := by
    simp only [RationalLP.word_eq,body,List.append_assoc]
  have hRead := Machine.runs_readNatWord P.1.length (natWord P.2.length ++ body)
  rw [← hw] at hRead
  have hCols := Machine.runs_compose _ _ _ _ _ hp hRead
  have hDrop := Machine.runs_compose _ _ _ _ _ (Machine.runs_dropNatWord P.1.length (natWord P.2.length ++ body))
    (Machine.runs_dropNatWord P.2.length body)
  rw [← hw] at hDrop
  have hBody := Machine.runs_compose _ _ _ _ _ hp hDrop
  have hF := Machine.runs_compose _ _ _ _ _ hp (Machine.runs_readLPFields P)
  have hR := Machine.runs_compose _ _ _ _ _ hF (Machine.runs_takeFramePayload (List.replicate P.1.length true)
    (frameWord (List.replicate P.2.length true) (P.records.flatMap ratWord)))
  have hRows := Machine.runs_compose _ _ _ _ _ hR (Machine.runs_keepFrameContext (List.replicate P.2.length true)
    (P.records.flatMap ratWord))
  have hCount := Machine.runs_concatOutput _ _ w _ _ hRows hx
  simp only [extra,List.replicate_append_replicate] at hCount
  have hN := Machine.runs_countFlags (List.replicate (P.2.length+rows.length) true)
  simp only [List.countP_replicate,id_eq,ite_true] at hN
  have h := Machine.runs_concatOutput _ _ w _ _ hCols (Machine.runs_concatOutput _ _ w _ _ (Machine.runs_compose _ _ _ _ _ hCount hN)
    (Machine.runs_concatOutput _ _ w _ _ hBody hd))
  simpa only [Machine.appendLPRows,RationalLP.word_eq,RationalLP.appendRows,List.length_append,List.flatMap_append,List.append_assoc,body,w,tail]
    using h

end BoundedWeights
