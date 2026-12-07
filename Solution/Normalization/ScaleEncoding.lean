module

public import Solution.Normalization.BankEncoding
import Solution.Machines.Composition
import Solution.Machines.FilterWords
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.PositiveMinimum
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Select the least positive price of the retained labels. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

private noncomputable def priceRecord : Machine :=
  let index := Machine.keepFrameContext
  let bank := Machine.takeFramePayload
  let keep := bank.compose Machine.keepFrameContext
  let rows := bank.compose Machine.takeFramePayload
  let flag := (index.pairOutput keep).compose Machine.bitAt
  let row := (index.pairOutput rows).compose Machine.batchAt
  let price := (row.compose Machine.takeFramePayload).compose Machine.takeFramePayload
  (flag.concatOutput (price.compose Machine.frameEntry)).compose Machine.keepWhenBit

private lemma runs_priceRecord (G : Graph) (e : E G) :
    priceRecord.runs (frameWord (List.replicate e.val true) (frameWord (setWord G.keptLabels) (wordBatch (quotientRows G))))
      (if e ∈ G.keptLabels then batchEntryWord (ratWord (G.c e)) else []) := by
  let mask := setWord G.keptLabels
  let rows := wordBatch (quotientRows G)
  let bank := frameWord mask rows
  let i := List.replicate e.val true
  let input := frameWord i bank
  have hi := Machine.runs_keepFrameContext i bank
  have hb := Machine.runs_takeFramePayload i bank
  have hm := Machine.runs_compose _ _ _ _ _ hb (Machine.runs_keepFrameContext mask rows)
  have ht := Machine.runs_compose _ _ _ _ _ hb (Machine.runs_takeFramePayload mask rows)
  have hbit := Machine.runs_bitAt mask e.val (by simp [mask,setWord])
  simp only [mask,setWord,List.getElem_ofFn,Fin.eta] at hbit
  have hf := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi hm) hbit
  have hAt := Machine.runs_batchAt (quotientRows G) e.val (by simp [quotientRows])
  simp only [quotientRows,List.getElem_ofFn,Fin.eta] at hAt
  have hR := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hi ht) hAt
  let a := natWord (G.quotientEnds e).1.val
  let b := natWord (G.quotientEnds e).2.val
  let p := ratWord (G.c e)
  have hFirst := Machine.runs_compose _ _ _ _ _ hR (Machine.runs_takeFramePayload a (frameWord b p))
  have hCost := Machine.runs_compose _ _ _ _ _ hFirst (Machine.runs_takeFramePayload b p)
  have hFrame : Machine.frameEntry.runs p (batchEntryWord p) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry p
  have hOut := Machine.runs_concatOutput _ _ input _ _ hf (Machine.runs_compose _ _ _ _ _ hCost hFrame)
  have h := Machine.runs_compose _ _ _ _ _ hOut (Machine.runs_keepWhenBit (decide (e ∈ G.keptLabels)) (batchEntryWord p))
  simpa only [priceRecord,input,bank,mask,rows,i,p,decide_eq_true_eq] using h

private def retainedCosts (G : Graph) : List ℚ :=
  ((List.finRange G.m).filter fun e => e ∈ G.keptLabels).map G.c

private noncomputable def readRetainedCosts : Machine :=
  (Machine.edgeCount.pairOutput (Machine.keptEdgeMask.pairOutput Machine.readQuotientRows)).compose
    (Machine.indexedBatch priceRecord)

private lemma runs_readRetainedCosts (G : Graph) :
    readRetainedCosts.runs (graphWord G) (wordBatch ((retainedCosts G).map ratWord)) := by
  have hn := Machine.runs_edgeCount G []
  rw [List.append_nil] at hn
  have hData := Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_keptEdgeMask G) (Machine.runs_readQuotientRows G)
  have h := Machine.runs_indexedBatch priceRecord G.m _ _ (runs_priceRecord G)
  have he : (List.ofFn fun e : E G =>
      if e ∈ G.keptLabels then batchEntryWord (ratWord (G.c e)) else []).flatten =
        wordBatch ((retainedCosts G).map ratWord) := by
    rw [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map]
    simp only [retainedCosts,wordBatch,List.flatMap_map,id_eq]
    induction List.finRange G.m with
    | nil => rfl
    | cons e rest ih =>
      by_cases h : e ∈ G.keptLabels <;> simp [h,ih]
  rw [he] at h
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hn hData) h

@[expose] def minimumKeptPrice (G : Graph) : ℚ :=
  if h : G.positiveKeptCosts.Nonempty then G.positiveKeptCosts.min' h else 0

private lemma minimumKeptPrice_eq_fold (G : Graph) :
    (retainedCosts G).foldl choosePositiveRat 0 = minimumKeptPrice G := by
  have hMem (p : ℚ) : p ∈ G.positiveKeptCosts ↔ p ∈ retainedCosts G ∧ 0 < p := by
    simp only [positiveKeptCosts,retainedCosts,mem_image,mem_filter,List.mem_map,List.mem_filter,List.mem_finRange,
      true_and,decide_eq_true_eq]
    constructor
    · exact fun ⟨e,⟨he,hp⟩,heq⟩ => ⟨⟨e,he,heq⟩,heq ▸ hp⟩
    · exact fun ⟨⟨e,he,heq⟩,hp⟩ => ⟨e,⟨he,heq.symm ▸ hp⟩,heq⟩
  let a := (retainedCosts G).foldl choosePositiveRat 0
  rcases minimumPositiveRat_spec (retainedCosts G) 0 le_rfl with h | h
  · have hn : ¬G.positiveKeptCosts.Nonempty := fun ⟨p,hp⟩ =>
      h.2 ⟨p,List.mem_cons_of_mem _ ((hMem p).mp hp).1,((hMem p).mp hp).2⟩
    simpa only [minimumKeptPrice,dite_eq_right hn] using h.1
  · have ha : a ∈ G.positiveKeptCosts := (hMem a).mpr ⟨(List.mem_cons.mp h.2.1).resolve_left h.1.ne',h.1⟩
    have hn : G.positiveKeptCosts.Nonempty := ⟨a,ha⟩
    rw [minimumKeptPrice,dite_eq_left hn]
    have hp := (hMem _).mp (min'_mem G.positiveKeptCosts hn)
    exact le_antisymm (h.2.2 _ (List.mem_cons_of_mem _ hp.1) hp.2) (min'_le _ _ ha)

noncomputable def Machine.leastRetainedPrice : Machine :=
  readRetainedCosts.compose Machine.minimumPositiveRat

theorem Machine.runs_leastRetainedPrice (G : Graph) :
    Machine.leastRetainedPrice.runs (graphWord G) (ratWord (minimumKeptPrice G)) := by
  have h := Machine.runs_minimumPositiveRat (retainedCosts G)
  rw [minimumKeptPrice_eq_fold] at h
  exact Machine.runs_compose _ _ _ _ _ (runs_readRetainedCosts G) h

end BoundedWeights
