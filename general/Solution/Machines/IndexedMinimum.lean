module

public import Solution.Machines.IndexedChoice
import Solution.Machines.IndexedQueries
import Solution.Machines.RationalComparison
import Solution.Machines.FrameOperations
import Solution.Machines.Conditional
import Solution.Machines.Composition
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Minimize rational scores over a unary range of candidates. A separate
machine emits the record of the first minimum in enumeration order. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

private noncomputable def compareIndexedScores (score : Machine) : Machine :=
  let first := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let ctx := rest.compose (rest.compose rest)
  let index₂ := rest.compose first
  let smaller := (first.pairOutput ctx).compose score
  let larger := (index₂.pairOutput ctx).compose score
  (smaller.concatOutput larger).compose (Machine.lessRat.compose (Machine.mapWord (fun b => [!b]) []))

private theorem runs_compareIndexedScores (score : Machine) {n : ℕ} (ctx : Word) (q : Fin n → ℚ)
    (hq : ∀ i, score.runs (frameWord (List.replicate i.val true) ctx) (ratWord (q i))) (i j : Fin n) :
    (compareIndexedScores score).runs
      (frameWord (List.replicate j.val true) (frameWord (List.replicate i.val true)
        (frameWord (List.replicate n true) ctx))) [decide (q i ≤ q j)] := by
  let I := List.replicate i.val true
  let J := List.replicate j.val true
  let N := List.replicate n true
  let W := frameWord N ctx
  let V := frameWord I W
  let U := frameWord J V
  have h₀ := Machine.runs_takeFramePayload J V
  have h₁ := Machine.runs_takeFramePayload I W
  have h₂ := Machine.runs_takeFramePayload N ctx
  have hi := Machine.runs_compose _ _ _ _ _ h₀ (Machine.runs_keepFrameContext I W)
  have hj := Machine.runs_keepFrameContext J V
  have hctx := Machine.runs_compose _ _ _ _ _ h₀ (Machine.runs_compose _ _ _ _ _ h₁ h₂)
  have hFirst := Machine.runs_compose _ _ U _ _ (Machine.runs_pairOutput _ _ U _ _ hj hctx) (hq j)
  have hSecond := Machine.runs_compose _ _ U _ _ (Machine.runs_pairOutput _ _ U _ _ hi hctx) (hq i)
  have hboth := Machine.runs_concatOutput _ _ U _ _ hFirst hSecond
  have hcmp := Machine.runs_lessRat (q j) (q i)
  have hflip := Machine.runs_mapWord (fun b => [!b]) [] [decide (q j < q i)]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at hflip
  have he : (!decide (q j < q i)) = decide (q i ≤ q j) := by
    by_cases h : q j < q i <;> simp [h,le_of_not_gt]
  rw [he] at hflip
  exact Machine.runs_compose _ _ _ _ _ hboth (Machine.runs_compose _ _ _ _ _ hcmp hflip)

private noncomputable def isIndexedMinimum (score : Machine) : Machine :=
  ((Machine.takeFramePayload.compose Machine.keepFrameContext).pairOutput Machine.identityWord).compose
    (Machine.indexedAll (compareIndexedScores score))

private theorem runs_isIndexedMinimum (score : Machine) {n : ℕ} (ctx : Word) (q : Fin n → ℚ)
    (hq : ∀ i, score.runs (frameWord (List.replicate i.val true) ctx) (ratWord (q i))) (i : Fin n) :
    (isIndexedMinimum score).runs (frameWord (List.replicate i.val true) (frameWord (List.replicate n true) ctx))
      [decide (∀ j, q i ≤ q j)] := by
  let V := frameWord (List.replicate i.val true) (frameWord (List.replicate n true) ctx)
  have hn := Machine.runs_compose _ _ V _ _
    (Machine.runs_takeFramePayload (List.replicate i.val true) (frameWord (List.replicate n true) ctx))
    (Machine.runs_keepFrameContext (List.replicate n true) ctx)
  exact Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ V _ _ hn (Machine.runs_identityWord V))
    (Machine.runs_indexedAll _ n V (fun j => q i ≤ q j) (runs_compareIndexedScores score ctx q hq i))

noncomputable def Machine.indexedMinimum (score record : Machine) : Machine :=
  let saveCount := Machine.keepFrameContext.pairOutput Machine.identityWord
  let stripCount := Machine.keepFrameContext.pairOutput (Machine.takeFramePayload.compose Machine.takeFramePayload)
  saveCount.compose (Machine.indexedFirst (isIndexedMinimum score) (stripCount.compose record))

theorem Machine.runs_indexedMinimum_at (score record : Machine) {n : ℕ}
    (ctx : Word) (q : Fin n → ℚ) (out : Fin n → Word)
    (hq : ∀ i, score.runs (frameWord (List.replicate i.val true) ctx) (ratWord (q i)))
    (hout : ∀ i, record.runs (frameWord (List.replicate i.val true) ctx) (out i))
    {i : Fin n} (hi : (List.finRange n).find? (fun i => decide (∀ j, q i ≤ q j)) = some i) :
    (Machine.indexedMinimum score record).runs (frameWord (List.replicate n true) ctx) (out i) := by
  let P (i : Fin n) := decide (∀ j, q i ≤ q j)
  let N := List.replicate n true
  let V := frameWord N ctx
  have hsave := Machine.runs_pairOutput _ _ V _ _ (Machine.runs_keepFrameContext N ctx) (Machine.runs_identityWord V)
  apply Machine.runs_compose _ _ _ _ _ hsave
  apply Machine.runs_indexedFirst _ _ n V P out i (runs_isIndexedMinimum score ctx q hq) _ hi
  intro j _
  have h₀ := Machine.runs_keepFrameContext (List.replicate j.val true) V
  have h₁ := Machine.runs_takeFramePayload (List.replicate j.val true) V
  have h₂ := Machine.runs_takeFramePayload N ctx
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ h₀
    (Machine.runs_compose _ _ _ _ _ h₁ h₂)) (hout j)

theorem Machine.runs_indexedMinimum (score record : Machine) {n : ℕ} (hn : 0 < n)
    (ctx : Word) (q : Fin n → ℚ) (out : Fin n → Word)
    (hq : ∀ i, score.runs (frameWord (List.replicate i.val true) ctx) (ratWord (q i)))
    (hout : ∀ i, record.runs (frameWord (List.replicate i.val true) ctx) (out i)) :
    ∃ i : Fin n, (∀ j, q i ≤ q j) ∧
      (Machine.indexedMinimum score record).runs (frameWord (List.replicate n true) ctx) (out i) := by
  let P (i : Fin n) := decide (∀ j, q i ≤ q j)
  have hn' : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image univ q hn'
  have hp : P k = true := decide_eq_true (fun j => hk j (mem_univ _))
  have hi : ∃ i, (List.finRange n).find? P = some i := by
    cases h : (List.finRange n).find? P with
    | none => have hf := List.find?_eq_none.mp h k (List.mem_finRange k); simp [hp] at hf
    | some i => exact ⟨i,rfl⟩
  obtain ⟨i,hi⟩ := hi
  have hiP : P i = true := List.find?_some hi
  refine ⟨i,of_decide_eq_true hiP,?_⟩
  exact Machine.runs_indexedMinimum_at score record ctx q out hq hout hi

end WeightedECSS
