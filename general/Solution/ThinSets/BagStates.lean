module

public import Solution.ThinSets.ShadowBank
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A fixed number of slots represents every bounded-cardinality bag. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace WeightedECSS

abbrev BagState (q b : ℕ) := (Fin b → Option (Fin q)) × Bool

@[expose] def bagSlots (q : ℕ) : (b : ℕ) → Fin ((q+1)^b) ≃ (Fin b → Option (Fin q))
  | 0 =>
    { toFun := fun _ i => i.elim0
      invFun := fun _ => 0
      left_inv := fun i => by
        apply Fin.ext
        have h := i.isLt
        simp only [pow_zero] at h
        exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)).symm
      right_inv := fun f => funext fun i => i.elim0 }
  | b+1 => (finCongr (pow_succ' (q+1) b)).trans (finProdFinEquiv.symm.trans
    (((@finSuccEquivLast q).prodCongr (bagSlots q b)).trans
      { toFun := fun x => Fin.cons x.1 x.2
        invFun := fun f => (f 0,fun i => f i.succ)
        left_inv := by rintro ⟨a,f⟩; simp
        right_inv := by intro f; funext i; exact Fin.cases (by simp) (fun j => by simp) i }))

@[expose] def bagStateCode (q b : ℕ) : Fin ((q+1)^b*2) ≃ BagState q b :=
  finProdFinEquiv.symm.trans ((bagSlots q b).prodCongr finTwoEquiv)

@[expose] def BagState.indices {q b : ℕ} (s : BagState q b) : Finset (Fin q) :=
  univ.biUnion fun i => (s.1 i).toFinset

lemma BagState.mem_indices {q b : ℕ} (s : BagState q b) (i : Fin q) :
    i ∈ s.indices ↔ ∃ j : Fin b, s.1 j = some i := by
  simp only [BagState.indices,mem_biUnion,mem_univ,true_and,Option.mem_toFinset,← Option.mem_def]

lemma BagState.card_indices {q b : ℕ} (s : BagState q b) : s.indices.card ≤ b := by
  unfold BagState.indices
  calc
    _ ≤ ∑ i : Fin b, (s.1 i).toFinset.card := card_biUnion_le
    _ ≤ ∑ _ : Fin b, 1 := sum_le_sum fun i _ => by cases s.1 i <;> simp
    _ = _ := by simp

lemma BagState.exists_indices {q b : ℕ} (A : Finset (Fin q)) (hA : A.card ≤ b) (flag : Bool) :
    ∃ s : BagState q b, s.indices = A ∧ s.2 = flag := by
  let iso := A.orderIsoOfFin rfl
  let f (i : Fin b) : Option (Fin q) := if h : i.val < A.card then some (iso ⟨i.val,h⟩).val else none
  refine ⟨(f,flag),?_,rfl⟩
  ext a
  rw [BagState.mem_indices]
  constructor
  · rintro ⟨i,hi⟩
    change f i = some a at hi
    unfold f at hi
    split at hi
    · have h := Option.some.inj hi
      exact h ▸ (iso _).property
    · contradiction
  · intro ha
    let i := iso.symm ⟨a,ha⟩
    refine ⟨⟨i.val,i.isLt.trans_le hA⟩,?_⟩
    simp only [f,dite_eq_left i.isLt,Fin.eta,i,OrderIso.apply_symm_apply]

end WeightedECSS
