module

public import Model
import Mathlib.FieldTheory.Finite.GaloisField
import Solution.Paths.LayerStates
import Solution.Paths.Ports
import Solution.Paths.QuadraticStates

/-! Choose the power-of-two field and project onto the layer and orientation states. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

/-- The field construction produces the required list length and marginals. -/
theorem exists_three_wise_state_list (G : Graph) (K : ℚ) (hK : 1 ≤ K) :
    let l := layers K
    let q := nextPower (max G.k (2*l))
    ∃ S : List (G.levelState l), S.length = q^3 ∧ G.admissible (S.map fun s => (s,1/(S.length : ℝ))) := by
  classical
  let l := layers K
  let m := Nat.clog 2 ⌈100*K⌉₊
  let n := Nat.clog 2 (max G.k (2*l))
  have hthree : 3 ≤ l := layers_at_least_three hK
  have hnp : 0 < n := Nat.clog_pos (by decide : 1 < 2) (by
    have h := le_max_right G.k (2*l)
    omega)
  have hq : max G.k (2*l) ≤ 2^n := Nat.le_pow_clog (by decide : 1 < 2) _
  have hl : l = 2^m := rfl
  have hpow : 2*l = 2^(m+1) := by rw [hl,pow_succ,mul_comm]
  have hmn : m+1 ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hpow ▸ (le_max_right G.k (2*l)).trans hq)
  let d := 2^(n-(m+1))
  have hd : 0 < d := pow_pos (by decide : 0 < (2:ℕ)) _
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let F := GaloisField 2 n
  let : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = 2^n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 n hnp.ne'
  obtain ⟨sites⟩ : Nonempty (FreeComponent G ↪ F) := Function.Embedding.nonempty_of_card_le (by
    rw [hF]
    simp only [FreeComponent,Fintype.card_coe]
    exact (le_max_left G.k (2*l)).trans hq)
  let B := Fin l × Bool
  have hB : Fintype.card B = 2*l := by simp [B,Fintype.card_prod,mul_comm]
  have hshape : Fintype.card F = Fintype.card (Fin d × B) := by
    rw [hF,Fintype.card_prod,Fintype.card_fin,hB,hpow,mul_comm]
    change 2^n = 2^(m+1)*2^(n-(m+1))
    rw [← pow_add,Nat.add_sub_cancel' hmn]
  let E : F ≃ Fin d × B := Fintype.equivOfCardEq hshape
  let project (x : F) : B := (E x).2
  have hproject (b : B) : ((univ : Finset F).filter (fun a => project a = b)).card = d := by
    let e : {a : F // project a = b} ≃ Fin d :=
      { toFun := fun a => (E a.val).1
        invFun := fun i => ⟨E.symm (i,b),by simp [project]⟩
        left_inv := by
          intro a
          apply Subtype.ext
          apply E.injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext rfl a.property.symm
        right_inv := by intro i; simp }
    simpa only [Fintype.card_subtype,Fintype.card_fin] using Fintype.card_congr e
  obtain ⟨S,hS,ha⟩ := exists_quadratic_state_list G l sites sites.injective project d hd
    (fun b => by
      refine (congrArg Finset.card ?_).trans (hproject b)
      exact @filter_congr_decidable _ _ _ _ _)
  refine ⟨S,?_,ha⟩
  rw [hS,hF]
  rfl

end BoundedWeights
