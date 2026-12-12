module

public import Solution.Graph.ComponentRanks
public import Solution.Paths.CapEvaluations
import Solution.Paths.StateLaw

/-! Encode the sites and coefficients as digits in the fixed field alphabet. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

def momentIndexCode (d : ℕ) : MomentIndex (Fin d) ≃ Fin (1+d*2) :=
  (Equiv.sumCongr finOneEquiv.symm ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans
    finProdFinEquiv)).trans finSumFinEquiv

@[simp] lemma momentIndexCode_constant (d : ℕ) : (momentIndexCode d (.inl ())).val = 0 := by
  rfl

@[simp] lemma momentIndexCode_coordinate (d : ℕ) (j : Fin d) (s : Bool) :
    (momentIndexCode d (.inr (j,s))).val = 1+2*j.val+s.toNat := by
  cases s
  · simp [momentIndexCode,finSumFinEquiv_apply_right,finTwoEquiv]
  · simp [momentIndexCode,finSumFinEquiv_apply_right,finTwoEquiv,Nat.add_comm]

@[expose] def fieldDigit {F : Type} {B : ℕ} (code : F ≃ Fin B) (hb : 0 < B) (n j : ℕ) : F :=
  code.symm ⟨n / B^j % B,Nat.mod_lt _ hb⟩

private lemma fieldDigit_congr {F : Type} {B : ℕ} (code : F ≃ Fin B) (hb : 0 < B)
    (n d : ℕ) (j : Fin d) :
    fieldDigit code hb (n % B^d) j.val = fieldDigit code hb n j.val := by
  unfold fieldDigit
  congr 1
  apply Fin.ext
  have h : B^d = B^j.val * B * B^(d-j.val-1) := by
    rw [← pow_succ,← pow_add]
    congr 1
    omega
  change n % B^d / B^j.val % B = n / B^j.val % B
  rw [h,mul_assoc,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]

@[expose] def momentSites (G : Graph) {F : Type} {B : ℕ} (code : F ≃ Fin B) (hb : 0 < B) (d : ℕ)
    (C : FreeComponent G) (j : Fin d) : F :=
  fieldDigit code hb (G.componentRanks C).val j.val

@[expose] def momentCoefficients {F : Type} {B : ℕ} (code : F ≃ Fin B) (hb : 0 < B) (d : ℕ)
    (seed : ℕ) (j : MomentIndex (Fin d)) : F :=
  fieldDigit code hb seed (momentIndexCode d j).val

private lemma momentSites_injective (G : Graph) {F : Type} {B : ℕ}
    (code : F ≃ Fin B) (hb : 0 < B) (d : ℕ) (hk : G.k ≤ B^d) :
    Function.Injective (momentSites G code hb d) := by
  intro C D h
  apply G.componentRanks.injective
  apply Fin.ext
  let i : Fin (B^d) := ⟨(G.componentRanks C).val,(G.componentRanks C).isLt.trans_le hk⟩
  let j : Fin (B^d) := ⟨(G.componentRanks D).val,(G.componentRanks D).isLt.trans_le hk⟩
  have hDigit : finFunctionFinEquiv.symm i = finFunctionFinEquiv.symm j := by
    funext k
    exact code.symm.injective (congrFun h k)
  exact congrArg (fun z : Fin (B^d) => z.val) (finFunctionFinEquiv.symm.injective hDigit)

/-- Enumerate the moment coefficients in base order. Higher digits repeat each
coefficient vector equally often. -/
theorem admissible_moment_seeds (G : Graph) {F : Type} [Field F] [Fintype F]
    {B l n d pad : ℕ} (code : F ≃ Fin B) (project : F ≃ Fin l × Bool)
    (hb : 0 < B) (hp : 0 < pad) (hN : n = pad*B^(1+d*2)) (hk : G.k ≤ B^d) :
    let S := List.ofFn fun i : Fin n => fun C =>
      project (momentEvaluation (momentSites G code hb d) (momentCoefficients code hb d i.val) C)
    G.admissible (S.map fun s => (s,1/(S.length : ℝ))) := by
  classical
  let : NeZero pad := ⟨hp.ne'⟩
  let A := MomentIndex (Fin d) → F
  let toCoeffs : Fin (B^(1+d*2)) ≃ A :=
    finFunctionFinEquiv.symm.trans ((momentIndexCode d).symm.arrowCongr code.symm)
  let E : Fin n ≃ ZMod pad × A :=
    ((Fin.castOrderIso hN).toEquiv.trans finProdFinEquiv.symm).trans
      ((Fintype.equivOfCardEq (by simp : Fintype.card (Fin pad) = Fintype.card (ZMod pad))).prodCongr toCoeffs)
  let eval : (ZMod pad × A) →+ (FreeComponent G → F) :=
    (momentEvaluation (momentSites G code hb d)).toAddMonoidHom.comp (AddMonoidHom.snd _ _)
  have hSurj (S : Finset (FreeComponent G)) (hS : S.card ≤ 3) :
      Function.Surjective (fun a : ZMod pad × A => fun i : S => eval a i.val) := by
    intro y
    have hinj : Function.Injective (fun i : S => momentSites G code hb d i.val) :=
      (momentSites_injective G code hb d hk).comp Subtype.val_injective
    obtain ⟨b,hb'⟩ := momentEvaluation_surjective _ hinj (by simpa only [Fintype.card_coe] using hS) y
    exact ⟨(0,b),hb'⟩
  have hCoeff (i : Fin n) : (E i).2 = momentCoefficients code hb d i.val := by
    funext j
    change fieldDigit code hb (i.val % B^(1+d*2)) (momentIndexCode d j).val =
      fieldDigit code hb i.val (momentIndexCode d j).val
    exact fieldDigit_congr code hb i.val _ (momentIndexCode d j)
  have hState (i : Fin n) : (fun C => project (eval (E i) C)) = fun C =>
        project (momentEvaluation (momentSites G code hb d) (momentCoefficients code hb d i.val) C) := by
    funext C
    change project (momentEvaluation (momentSites G code hb d) (E i).2 C) = _
    rw [hCoeff]
  have h := admissible_of_uniform_seeds G E eval project hSurj
  rw [congrArg List.ofFn (funext hState)] at h
  exact h

end BoundedWeights
