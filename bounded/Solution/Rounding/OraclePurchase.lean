module

public import Solution.Optimization.RationalQueries
public import Solution.Rounding.OracleInput
public import Solution.Machines.Composition
public import Solution.Machines.RecordProducts
import Solution.Machines.Conditional
import Solution.Machines.WordTransforms

/-! Emit a purchase reply only when its exact price meets the budget guarantee. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.OracleInput

open Graph

abbrev PurchaseInput := (a : OracleInput) × Edges a.G

@[expose] def purchaseWord (x : PurchaseInput) : Word := frameWord (setWord x.2) x.1.word

@[expose] def purchaseAffordable (K : ℚ) (a : OracleInput) (H : Edges a.G) : Prop :=
  a.G.price H ≤ (2-4*sigma K)*a.budget

instance (K : ℚ) (a : OracleInput) (H : Edges a.G) : Decidable (purchaseAffordable K a H) :=
  inferInstanceAs (Decidable (a.G.price H ≤ (2-4*sigma K)*a.budget))

private def checksPrice (K : ℚ) : WordQuery purchaseWord (fun x => [decide (purchaseAffordable K x.1 x.2)]) :=
  let fields := WordQuery.id purchaseWord
  let prices : WordQuery word (fun a => vectorWord a.G.c) := ⟨Machine.graphPriceVector,fun a => Machine.runs_graphPriceVector a.G _⟩
  let spend : WordQuery purchaseWord (fun x => ratWord (x.1.G.price x.2)) :=
    fields.left.sumOn (fields.right.pipe (prices.reindex Sigma.fst))
  let limit := (WordQuery.const purchaseWord (ratWord (2-4*sigma K))).mulRat
    (fields.right.pipe (budgetField.reindex Sigma.fst))
  (limit.lessRat spend).notBit.castOutput fun _ => by congr 1

private def payReply : WordQuery purchaseWord (fun x => Reply.word x.1.G (.buy x.2)) :=
  (WordQuery.const purchaseWord (natWord 5)).append (WordQuery.id purchaseWord).left

def purchaseRecord (K : ℚ) : Machine :=
  (checksPrice K).machine.runWhen payReply.frame.machine

theorem runs_purchaseRecord (K : ℚ) (a : OracleInput) (H : Edges a.G) :
    (purchaseRecord K).runs (purchaseWord ⟨a,H⟩)
      (if purchaseAffordable K a H then batchEntryWord (Reply.word a.G (.buy H)) else []) := by
  let x : PurchaseInput := ⟨a,H⟩
  have h := Machine.runs_runWhen _ _ ((checksPrice K).runs x) (fun _ => payReply.frame.runs x)
  by_cases h' : purchaseAffordable K a H <;>
    simpa only [purchaseRecord,x,h',decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false] using h

lemma purchaseAffordable_iff (K : ℚ) (a : OracleInput) (H : Edges a.G) :
    purchaseAffordable K a H ↔ (a.G.price H : ℝ) ≤ (2-4*sigma K)*(a.budget : ℝ) := by
  simp only [purchaseAffordable,← Rat.cast_ofNat (α := ℝ),← Rat.cast_mul,← Rat.cast_sub,Rat.cast_le]

theorem exists_firstReply {α : Type} {G : Graph} (M : Machine) (dataWord : Word) (xs : List α) (enc : α → Word)
    (answers : α → Option (G.Reply))
    (h : ∀ t ∈ xs, M.runs (frameWord (enc t) dataWord) ((answers t).elim [] (fun r => batchEntryWord (r.word G))))
    (hFound : ∃ t ∈ xs, (answers t).isSome) :
    ∃ r : G.Reply, (∃ t ∈ xs, answers t = some r) ∧
      ((Machine.mapSharedRecords M).compose Machine.keepFrameContext).runs (frameWord dataWord (wordBatch (xs.map enc))) (r.word G) := by
  have hRun := Machine.runs_mapSharedRecords M dataWord xs enc
    (fun t => (answers t).elim [] (fun r => batchEntryWord (r.word G))) h
  have he (ys : List α) : ys.flatMap (fun t => (answers t).elim [] (fun r => batchEntryWord (r.word G))) =
      wordBatch ((ys.filterMap answers).map (Reply.word G)) := by
    induction ys with
    | nil => rfl
    | cons t ts ih => cases h : answers t <;> simp [h,ih,wordBatch]
  rw [he] at hRun
  cases hr : xs.filterMap answers with
  | nil =>
    obtain ⟨t,ht,hr'⟩ := hFound
    obtain ⟨r,hr'⟩ := Option.isSome_iff_exists.mp hr'
    have hMem := List.mem_filterMap.mpr ⟨t,ht,hr'⟩
    simp only [hr,List.not_mem_nil] at hMem
  | cons r rs =>
    have hMem : r ∈ xs.filterMap answers := hr.symm ▸ List.mem_cons_self
    rw [hr] at hRun
    refine ⟨r,List.mem_filterMap.mp hMem,Machine.runs_compose _ _ _ _ _ hRun ?_⟩
    simpa only [List.map_cons,wordBatch,List.flatMap_cons,batchEntryWord,frameWord,List.append_assoc,List.cons_append] using
      Machine.runs_keepFrameContext (r.word G) (wordBatch (rs.map (Reply.word G)))

end BoundedWeights.OracleInput
