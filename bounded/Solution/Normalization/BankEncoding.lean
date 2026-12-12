module

public import Solution.Normalization.QuotientRows
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FlagCounts
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskRanks
import Solution.Machines.NaturalComparison
import Solution.Machines.RationalComparison
import Solution.Machines.SmallCounts
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Keep a nonloop quotient label when fewer than two labels of its bank precede it. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

private noncomputable def Machine.equalNaturals (a b : Machine) : Machine :=
  (a.pairOutput b).compose Machine.equalNat

private lemma Machine.runs_equalNaturals (a b : Machine) {w : Word} {i j : ℕ}
    (ha : a.runs w (natWord i)) (hb : b.runs w (natWord j)) :
    (a.equalNaturals b).runs w [decide (i = j)] :=
  Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ ha hb) (Machine.runs_equalNat i j)

private def bankQueryInput (G : Graph) (e f : E G) :=
  frameWord (List.replicate f.val true) (frameWord (List.replicate e.val true)
    (frameWord (List.replicate G.m true) (wordBatch (quotientRows G))))

private noncomputable def readQuotientRow (current : Bool) : Machine :=
  let first := Machine.keepFrameContext
  let outer := Machine.takeFramePayload
  let second := outer.compose Machine.keepFrameContext
  let table := (outer.compose Machine.takeFramePayload).compose Machine.takeFramePayload
  ((if current then second else first).pairOutput table).compose Machine.batchAt

private lemma runs_readQuotientRow (G : Graph) (e f : E G) (current : Bool) :
    (readQuotientRow current).runs (bankQueryInput G e f) (quotientRow G (if current then e else f)) := by
  let rows := wordBatch (quotientRows G)
  let count := frameWord (List.replicate G.m true) rows
  let a := List.replicate e.val true
  let b := List.replicate f.val true
  let args := frameWord a count
  let input := bankQueryInput G e f
  have ha := Machine.runs_keepFrameContext b args
  have ht := Machine.runs_takeFramePayload b args
  have hb := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_keepFrameContext a count)
  have hc := Machine.runs_compose _ _ _ _ _ ht (Machine.runs_takeFramePayload a count)
  have hd := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_takeFramePayload (List.replicate G.m true) rows)
  have h (i : E G) := Machine.runs_batchAt (quotientRows G) i.val (by simp [quotientRows])
  simp only [quotientRows,List.getElem_ofFn,Fin.eta] at h
  cases current
  · exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ ha hd) (h f)
  · exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hb hd) (h e)

private noncomputable def quotientEnd (current last : Bool) : Machine :=
  let row := readQuotientRow current
  let r := if last then row.compose Machine.takeFramePayload else row
  r.compose Machine.keepFrameContext

private lemma runs_quotientEnd (G : Graph) (e f : E G) (current last : Bool) :
    (quotientEnd current last).runs (bankQueryInput G e f)
      (natWord (if last then (G.quotientEnds (if current then e else f)).2.val
        else (G.quotientEnds (if current then e else f)).1.val)) := by
  let i := if current then e else f
  let a := natWord (G.quotientEnds i).1.val
  let b := natWord (G.quotientEnds i).2.val
  let c := ratWord (G.c i)
  have h := runs_readQuotientRow G e f current
  cases last
  · exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_keepFrameContext a (frameWord b c))
  · exact Machine.runs_compose _ _ _ _ _
      (Machine.runs_compose _ _ _ _ _ h (Machine.runs_takeFramePayload a (frameWord b c)))
      (Machine.runs_keepFrameContext b c)

private noncomputable def sameQuotientBank : Machine :=
  let a := quotientEnd false false
  let b := quotientEnd false true
  let c := quotientEnd true false
  let d := quotientEnd true true
  ((a.equalNaturals c).andQuery (b.equalNaturals d)).orQuery
    ((a.equalNaturals d).andQuery (b.equalNaturals c))

private lemma runs_sameQuotientBank (G : Graph) (e f : E G) :
    sameQuotientBank.runs (bankQueryInput G e f) [decide (sameBank (G.quotientEnds f) (G.quotientEnds e))] := by
  have ha := runs_quotientEnd G e f false false
  have hb := runs_quotientEnd G e f false true
  have hc := runs_quotientEnd G e f true false
  have hd := runs_quotientEnd G e f true true
  simp only [Bool.false_eq_true,ite_false,ite_true] at ha hb hc hd
  simpa only [sameQuotientBank,← Bool.decide_and,← Bool.decide_or,Fin.val_inj,sameBank,Prod.ext_iff,
    Prod.fst_swap,Prod.snd_swap] using Machine.runs_orQuery _ _
      (Machine.runs_andQuery _ _ (Machine.runs_equalNaturals _ _ ha hc) (Machine.runs_equalNaturals _ _ hb hd))
      (Machine.runs_andQuery _ _ (Machine.runs_equalNaturals _ _ ha hd) (Machine.runs_equalNaturals _ _ hb hc))

private noncomputable def readPrice (current : Bool) : Machine :=
  ((readQuotientRow current).compose Machine.takeFramePayload).compose Machine.takeFramePayload

private lemma runs_readPrice (G : Graph) (e f : E G) (current : Bool) :
    (readPrice current).runs (bankQueryInput G e f) (ratWord (G.c (if current then e else f))) := by
  let i := if current then e else f
  let a := natWord (G.quotientEnds i).1.val
  let b := natWord (G.quotientEnds i).2.val
  let c := ratWord (G.c i)
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ (runs_readQuotientRow G e f current) (Machine.runs_takeFramePayload a (frameWord b c)))
    (Machine.runs_takeFramePayload b c)

private noncomputable def priorityBefore : Machine :=
  let less := ((readPrice false).concatOutput (readPrice true)).compose Machine.lessRat
  let greater := ((readPrice true).concatOutput (readPrice false)).compose Machine.lessRat
  let a := Machine.keepFrameContext.compose Machine.countFlags
  let b := (Machine.takeFramePayload.compose Machine.keepFrameContext).compose Machine.countFlags
  let labelBefore := (a.pairOutput b).compose Machine.lessNat
  less.orQuery (greater.negateBit.andQuery labelBefore)

private lemma runs_priorityBefore (G : Graph) (e f : E G) :
    priorityBefore.runs (bankQueryInput G e f) [decide (edgePriority G f < edgePriority G e)] := by
  let rows := frameWord (List.replicate G.m true) (wordBatch (quotientRows G))
  let a := List.replicate e.val true
  let b := List.replicate f.val true
  let args := frameWord a rows
  let input := bankQueryInput G e f
  have hp := runs_readPrice G e f false
  have hq := runs_readPrice G e f true
  simp only [Bool.false_eq_true,ite_false,ite_true] at hp hq
  have hlt := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hp hq) (Machine.runs_lessRat _ _)
  have hgt := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hq hp) (Machine.runs_lessRat _ _)
  have ha := Machine.runs_countFlags a
  have hb := Machine.runs_countFlags b
  simp only [a,b,List.countP_replicate,id_eq,ite_true] at ha hb
  have hA := Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload b args) (Machine.runs_keepFrameContext a rows)) ha
  have hB := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext b args) hb
  have hLabel := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hB hA)
    (Machine.runs_lessNat f.val e.val)
  have h := Machine.runs_orQuery _ _ hlt (Machine.runs_andQuery _ _ (Machine.runs_negateBit _ hgt) hLabel)
  have he : (decide (G.c f < G.c e) || (!decide (G.c e < G.c f) && decide (f.val < e.val))) =
      decide (edgePriority G f < edgePriority G e) := by
    simp only [← decide_not,← Bool.decide_and,← Bool.decide_or,decide_eq_decide,edgePriority_lt_iff]
    change (_ ∨ ¬G.c e < G.c f ∧ f < e) ↔ _
    constructor
    · rintro (h | ⟨h,hf⟩)
      · exact Or.inl h
      · rcases eq_or_lt_of_le (le_of_not_gt h) with he | hlt
        · exact Or.inr ⟨he,hf⟩
        · exact Or.inl hlt
    · rintro (h | ⟨h,hf⟩)
      · exact Or.inl h
      · exact Or.inr ⟨by rw [h]; exact lt_irrefl _,hf⟩
  rw [he] at h
  exact h

private noncomputable def earlierInBank : Machine := sameQuotientBank.andQuery priorityBefore

private lemma runs_earlierInBank (G : Graph) (e f : E G) :
    earlierInBank.runs (bankQueryInput G e f)
      [decide (sameBank (G.quotientEnds f) (G.quotientEnds e) ∧ edgePriority G f < edgePriority G e)] := by
  simpa only [earlierInBank,Bool.decide_and] using
    Machine.runs_andQuery _ _ (runs_sameQuotientBank G e f) (runs_priorityBefore G e f)

private noncomputable def keepQuotientEdge : Machine :=
  let dataWord := Machine.takeFramePayload
  let count := dataWord.compose Machine.keepFrameContext
  let rows := dataWord.compose Machine.takeFramePayload
  let edge := Machine.keepFrameContext
  let row := (edge.pairOutput rows).compose Machine.batchAt
  let a := row.compose Machine.keepFrameContext
  let b := (row.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let nonloop := (a.equalNaturals b).negateBit
  let cheap := (count.pairOutput Machine.identityWord).compose
    ((Machine.indexedBatch earlierInBank).compose Machine.fewerThanTwo)
  nonloop.andQuery cheap

private lemma runs_keepQuotientEdge (G : Graph) (e : E G) :
    keepQuotientEdge.runs (frameWord (List.replicate e.val true) (frameWord (List.replicate G.m true) (wordBatch (quotientRows G))))
      [decide (e ∈ G.keptLabels)] := by
  let rows := wordBatch (quotientRows G)
  let count := List.replicate G.m true
  let index := List.replicate e.val true
  let shared := frameWord count rows
  let input := frameWord index shared
  have hi := Machine.runs_keepFrameContext index shared
  have hData := Machine.runs_takeFramePayload index shared
  have hn := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_keepFrameContext count rows)
  have hr := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_takeFramePayload count rows)
  have hget := Machine.runs_batchAt (quotientRows G) e.val (by simp [quotientRows])
  simp only [quotientRows,List.getElem_ofFn,Fin.eta] at hget
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hr) hget
  let a := (G.quotientEnds e).1
  let b := (G.quotientEnds e).2
  let p := ratWord (G.c e)
  have hA := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_keepFrameContext (natWord a.val) (frameWord (natWord b.val) p))
  have hTail := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_takeFramePayload (natWord a.val) (frameWord (natWord b.val) p))
  have hB := Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_keepFrameContext (natWord b.val) p)
  have hDiff := Machine.runs_negateBit _ (Machine.runs_equalNaturals _ _ hA hB)
  rw [← decide_not,decide_eq_decide.mpr (not_congr Fin.val_inj)] at hDiff
  let bank : Edges G := univ.filter fun f => sameBank (G.quotientEnds f) (G.quotientEnds e) ∧
    edgePriority G f < edgePriority G e
  have hBatch := Machine.runs_indexedBatch earlierInBank G.m input (fun f => [decide (f ∈ bank)]) (fun f => by
    simpa only [bank,bankQueryInput,input,index,shared,count,rows,mem_filter,mem_univ,true_and] using
      runs_earlierInBank G e f)
  rw [flatten_ofFn_singleton] at hBatch
  have hCount := Machine.runs_fewerThanTwo (setWord bank)
  rw [setWord_countP] at hCount
  have hCheap := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hn (Machine.runs_identityWord input))
    (Machine.runs_compose _ _ _ _ _ hBatch hCount)
  have h := Machine.runs_andQuery _ _ hDiff hCheap
  have he : (decide (¬ a = b) && decide (bank.card < 2)) = decide (e ∈ G.keptLabels) := by
    rw [← Bool.decide_and]
    exact decide_eq_decide.mpr (G.keptLabels_iff e).symm
  rw [he] at h
  exact h

/-- Mark the surviving original labels in the quotient graph. -/
noncomputable def Machine.keptEdgeMask : Machine :=
  let dataWord := Machine.edgeCount.pairOutput Machine.readQuotientRows
  let prepare := Machine.keepFrameContext.pairOutput Machine.identityWord
  dataWord.compose (prepare.compose (Machine.indexedBatch keepQuotientEdge))

theorem Machine.runs_keptEdgeMask (G : Graph) :
    Machine.keptEdgeMask.runs (graphWord G) (setWord G.keptLabels) := by
  let width := List.replicate G.m true
  let rows := wordBatch (quotientRows G)
  let shared := frameWord width rows
  have hn := Machine.runs_edgeCount G []
  rw [List.append_nil] at hn
  have hInit := Machine.runs_pairOutput _ _ _ _ _ hn (Machine.runs_readQuotientRows G)
  have h := Machine.runs_pairOutput _ _ shared _ _ (Machine.runs_keepFrameContext width rows) (Machine.runs_identityWord shared)
  have hb := Machine.runs_indexedBatch keepQuotientEdge G.m shared (fun e => [decide (e ∈ G.keptLabels)]) (runs_keepQuotientEdge G)
  rw [flatten_ofFn_singleton] at hb
  exact Machine.runs_compose _ _ _ _ _ hInit (Machine.runs_compose _ _ _ _ _ h hb)

end BoundedWeights
