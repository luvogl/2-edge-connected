module

public import Model
public import Solution.Paths.Ports
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Lagrange
import Solution.Probability.UniformFibers

/-! Quadratic polynomial evaluations give three-wise independent states. -/

public section
noncomputable section
open Finset
open Classical
attribute [local instance] propDecidable
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

private def quadratic {F : Type} [Field F] (a : Fin 3 → F) (z : F) : F :=
  ∑ j : Fin 3, a j * z^j.val

private def evalOn {F I : Type} [Field F] (sites : I → F) (A : Finset I) : (Fin 3 → F) →+ (A → F) where
  toFun a i := quadratic a (sites i.val)
  map_zero' := by ext i; simp [quadratic]
  map_add' a b := by ext i; simp [quadratic,add_mul,sum_add_distrib]

private lemma evalOn_surjective {F I : Type} [Field F] (sites : I → F) (A : Finset I)
    (hs : Set.InjOn sites A) (hA : A.card ≤ 3) : Function.Surjective (evalOn sites A) := by
  classical
  intro z
  let data (i : I) := if hi : i ∈ A then z ⟨i,hi⟩ else 0
  let p := Lagrange.interpolate A sites data
  have hdeg : p.natDegree < 3 := by
    by_cases hp : p = 0
    · rw [hp,Polynomial.natDegree_zero]
      decide
    have h := Lagrange.degree_interpolate_lt data hs
    exact (Polynomial.natDegree_lt_iff_degree_lt hp).mpr
      (h.trans_le (by exact_mod_cast hA))
  refine ⟨fun j => p.coeff j.val,?_⟩
  funext i
  change quadratic (fun j => p.coeff j.val) (sites i.val) = z i
  rw [quadratic, Fin.sum_univ_eq_sum_range (fun j : ℕ => p.coeff j * (sites i.val)^j),
    ← Polynomial.eval_eq_sum_range' hdeg]
  simpa only [p,data,dite_eq_left i.property] using (Lagrange.eval_interpolate_at_node data hs i.property)

private lemma card_assignment_event {I F B : Type} [Fintype I] [DecidableEq I] [Fintype F] [Fintype B]
    (project : F → B) (target : I → B) (d : ℕ)
    (hd : ∀ b, ((univ : Finset F).filter (fun x => project x = b)).card = d) :
    ((univ : Finset (I → F)).filter (fun s => ∀ i, project (s i) = target i)).card = d ^ Fintype.card I := by
  classical
  let e : {s : I → F // ∀ i, project (s i) = target i} ≃ ((i : I) → {a : F // project a = target i}) :=
    { toFun := fun a i => ⟨a.val i,a.property i⟩
      invFun := fun a => ⟨fun i => (a i).val,fun i => (a i).property⟩
      left_inv := fun _ => rfl
      right_inv := by intro a; funext i; rfl }
  have h := Fintype.card_congr e
  simpa only [Fintype.card_pi,Fintype.card_subtype,hd,prod_const,card_univ] using h

private lemma count_quadratic_event {F I B : Type} [Fintype F] [Fintype B] [Field F]
    (sites : I → F) (project : F → B) (A : Finset I) (z : I → B)
    (hs : Set.InjOn sites A) (hA : A.card ≤ 3) (d : ℕ) (hd₀ : 0 < d)
    (hd : ∀ b, ((univ : Finset F).filter (fun x => project x = b)).card = d) :
    ((univ : Finset (Fin 3 → F)).filter (fun a =>
      ∀ i ∈ A, project (quadratic a (sites i)) = z i)).card * (Fintype.card B)^A.card =
      (Fintype.card F)^3 := by
  classical
  have h := card_uniform_fiber_preimage (evalOn sites A) (evalOn_surjective sites A hs hA)
    (fun s => ∀ i : A, project (s i) = z i.val)
  have hform : (fun a : Fin 3 → F => ∀ i : A, project (evalOn sites A a i) = z i.val) =
      (fun a => ∀ i ∈ A, project (quadratic a (sites i)) = z i) := by
    funext a
    apply propext
    exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.val i.property⟩
  simp only [hform,card_assignment_event project (fun i : A => z i.val) d hd] at h
  simp only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at h
  have hF : Fintype.card F = Fintype.card B*d := by
    have hh := card_eq_sum_card_fiberwise (s := (univ : Finset F)) (t := (univ : Finset B))
      (f := project) (fun _ _ => mem_univ _)
    simpa [hd] using hh
  nth_rw 1 [hF] at h
  rw [mul_pow] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hd₀ _) (by simpa only [mul_assoc,mul_left_comm,mul_comm] using h)

/-- An injective assignment of sites and an equal-fiber projection give an admissible list. -/
theorem exists_quadratic_state_list (G : Graph) (l : ℕ) {F : Type} [Fintype F] [Field F]
    (sites : FreeComponent G → F) (hs : Function.Injective sites) (project : F → Fin l × Bool)
    (d : ℕ) (hd₀ : 0 < d) (hd : ∀ b, ((univ : Finset F).filter (fun x => project x = b)).card = d) :
    ∃ S : List (G.levelState l), S.length = (Fintype.card F)^3 ∧
      G.admissible (S.map fun s => (s,1/(S.length : ℝ))) := by
  classical
  let all := (univ : Finset (Fin 3 → F)).toList
  let state (a : Fin 3 → F) : G.levelState l := fun i => project (quadratic a (sites i))
  let S := all.map state
  let k := Fintype.card F
  have hlen : S.length = k^3 := by simp [S,all,k]
  have hpos : (0 : ℝ) < (S.length : ℝ) := by
    rw [hlen,Nat.cast_pow]
    exact pow_pos (by exact_mod_cast Fintype.card_pos (α := F)) _
  refine ⟨S,hlen,?_,?_,?_⟩
  · intro a ha
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    exact one_div_nonneg.mpr hpos.le
  · simp [List.map_map,Function.comp_def,List.sum_replicate,hpos.ne']
  · intro A hA z
    let p (s : G.levelState l) := ∀ i ∈ A, s i = z i
    let good := all.filter (fun a => decide (p (state a)))
    have hgood : good.length = ((univ : Finset (Fin 3 → F)).filter (fun a => p (state a))).card := by
      have hn : good.Nodup := (nodup_toList _).filter _
      rw [← List.toFinset_card_of_nodup hn]
      simp [good,all,List.toFinset_filter]
    have he := count_quadratic_event sites project A z hs.injOn hA d hd₀
      (fun b => by
        refine (congrArg Finset.card ?_).trans (hd b)
        exact @filter_congr_decidable _ _ _ _ _)
    have hmass : (((S.map fun s => (s,1/(S.length : ℝ))).filter fun a => p a.1).map Prod.snd).sum =
        (good.length : ℝ) / (S.length : ℝ) := by
      simp only [S,List.filter_map,List.map_map,Function.comp_def,List.map_const',List.sum_replicate,nsmul_eq_mul]
      change (good.length : ℝ) * (1 / (S.length : ℝ)) = _
      ring
    change (((S.map fun s => (s,1/(S.length : ℝ))).filter fun a => p a.1).map Prod.snd).sum = _
    rw [hmass]
    have hEq : (good.length : ℝ)*(2*(l : ℝ))^A.card = (S.length : ℝ) := by
      rw [hgood,hlen]
      have hForm : Fintype.card (Fin l × Bool) = 2*l := by simp [Fintype.card_prod,mul_comm]
      rw [hForm] at he
      have hnat : ((univ : Finset (Fin 3 → F)).filter (fun a => p (state a))).card*(2*l)^A.card = k^3 := by
        refine (congrArg (fun L : Finset (Fin 3 → F) => L.card*(2*l)^A.card) ?_).trans he
        ext a
        simp only [mem_filter, p, state]
      exact_mod_cast hnat
    have hden : (2 * (l : ℝ)) ^ A.card ≠ 0 := fun h => hpos.ne' (by simpa only [h,mul_zero] using hEq.symm)
    apply (div_eq_div_iff hpos.ne' hden).mpr
    simpa only [one_mul] using hEq

end BoundedWeights
