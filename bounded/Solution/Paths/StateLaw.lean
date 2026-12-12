module

public import Solution.Paths.Ports
import Solution.Probability.UniformFibers

/-! Uniform seed enumeration and the law of each set of at most three coordinates. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

/-- A bijective enumeration of an additive seed space induces the desired law
when evaluation on at most three components is an onto additive map. -/
theorem admissible_of_uniform_seeds (G : Graph) {l n : ℕ} {Seed Label : Type}
    [Fintype Seed] [AddCommGroup Seed] [Fintype Label] [AddCommGroup Label]
    (enum : Fin n ≃ Seed) (eval : Seed →+ (FreeComponent G → Label))
    (project : Label ≃ Fin l × Bool)
    (hs : ∀ A : Finset (FreeComponent G), A.card ≤ 3 →
      Function.Surjective (fun a : Seed => fun i : A => eval a i.val)) :
    let S := List.ofFn fun i => fun C => project (eval (enum i) C)
    G.admissible (S.map fun s => (s,1/(S.length : ℝ))) := by
  classical
  let state (a : Seed) : G.levelState l := fun C => project (eval a C)
  let S := List.ofFn (state ∘ enum)
  have hn : S.length = n := List.length_ofFn
  have hCard : n = Fintype.card Seed := by simpa using Fintype.card_congr enum
  have hpos : (0:ℝ) < S.length := by
    rw [hn,hCard]
    exact_mod_cast Fintype.card_pos (α := Seed)
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    exact one_div_nonneg.mpr hpos.le
  · change ((S.map fun s => (s,1/(S.length : ℝ))).map Prod.snd).sum = 1
    simp only [List.map_map,Function.comp_def,List.map_const',List.sum_replicate,nsmul_eq_mul]
    change (S.length : ℝ) * (1/(S.length : ℝ)) = 1
    exact mul_one_div_cancel hpos.ne'
  · intro A hA z
    let f : Seed →+ (A → Label) :=
      { toFun := fun a i => eval a i.val
        map_zero' := by funext i; simp
        map_add' := by intro a b; funext i; simp }
    let p (s : G.levelState l) := ∀ i ∈ A, s i = z i
    let target : A → Label := fun i => project.symm (z i.val)
    have hTarget (a : Seed) : p (state a) ↔ f a = target := by
      constructor
      · intro h
        funext i
        apply project.injective
        change project (eval a i.val) = project (project.symm (z i.val))
        rw [project.apply_symm_apply]
        exact h i.val i.property
      · intro h i hi
        exact (congrArg project (congrFun h ⟨i,hi⟩)).trans (project.apply_symm_apply _)
    let T := (List.ofFn enum).filter fun a => decide (f a = target)
    have hToFinset : (List.ofFn enum).toFinset = univ := by
      ext a
      simp only [List.mem_toFinset,List.mem_ofFn,mem_univ,iff_true]
      exact enum.surjective a
    have hNodup : (List.ofFn enum).Nodup := List.nodup_ofFn.mpr enum.injective
    have hT : T.length = ((univ : Finset Seed).filter fun a => f a = target).card := by
      rw [← List.toFinset_card_of_nodup (hNodup.filter _)]
      simp only [List.toFinset_filter,hToFinset,decide_eq_true_eq]
    have hLength : (S.filter fun s => decide (p s)).length = T.length := by
      have hMap : S = (List.ofFn enum).map state := by simp only [S,List.map_ofFn]
      rw [hMap,List.filter_map,List.length_map]
      congr 2
      funext a
      exact decide_eq_decide.mpr (hTarget a)
    have hMass : (((S.map fun s => (s,1/(S.length : ℝ))).filter fun a => p a.1).map Prod.snd).sum =
        (T.length : ℝ) / (S.length : ℝ) := by
      simp only [List.filter_map,List.map_map,Function.comp_def,List.map_const',List.sum_replicate,nsmul_eq_mul]
      change ((S.filter fun s => decide (p s)).length : ℝ) * (1 / (S.length : ℝ)) = _
      rw [hLength,mul_one_div]
    have hCount := card_uniform_fiber_preimage f (hs A hA) (· = target)
    have hSingleton : ((univ : Finset (A → Label)).filter (· = target)) = {target} := by ext i; simp
    have hLabels : Fintype.card Label = 2*l := by
      simpa [Fintype.card_prod,mul_comm] using Fintype.card_congr project
    simp only [hSingleton,card_singleton,one_mul,Fintype.card_fun,Fintype.card_coe,hLabels,← hT,← hCard,← hn] at hCount
    change (((S.map fun s => (s,1/(S.length : ℝ))).filter fun a => p a.1).map Prod.snd).sum = _
    rw [hMass]
    have hEq : (T.length : ℝ)*(2*(l : ℝ))^A.card = (S.length : ℝ) := by exact_mod_cast hCount
    have hden : (2 * (l : ℝ)) ^ A.card ≠ 0 := fun h =>
      hpos.ne' (by simpa only [h,mul_zero] using hEq.symm)
    exact (div_eq_div_iff hpos.ne' hden).mpr (by simpa only [one_mul] using hEq)

end BoundedWeights
