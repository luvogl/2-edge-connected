module

public import Solution.Matching.MatchRoom
public import Solution.Optimization.ExactLP.Model
import all Solution.Optimization.ExactLP.TerminalCover.MatchingCutQueries
import all Solution.Optimization.ExactLP.TerminalCover.PerfectMatching
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Add a root and a unit-capacity mate to encode the error of an odd shore. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (Q : Graph)

@[expose] def errorRoot : Fin (Q.n+2) := (0 : Fin 2).natAdd Q.n
@[expose] def errorRootMate : Fin (Q.n+2) := (1 : Fin 2).natAdd Q.n
@[expose] def errorVertex : V Q ↪ Fin (Q.n+2) := ⟨Fin.castAdd 2,Fin.castAdd_injective _ _⟩

@[expose] def rootGadgetEnds : Fin (Q.m+Q.n+1) → Fin (Q.n+2) × Fin (Q.n+2) :=
  Fin.append (Fin.append (fun e => (Q.errorVertex (Q.ends e).1,Q.errorVertex (Q.ends e).2))
    (fun v => (Q.errorRoot,Q.errorVertex v))) (fun _ => (Q.errorRoot,Q.errorRootMate))

@[expose] def rootGadgetWeight (w : Guide Q) (err : V Q → ℚ) : Fin (Q.m+Q.n+1) → ℚ :=
  Fin.append (Fin.append w err) (fun _ => 1)

theorem root_gadget_loopless (hEnds : ∀ e, (Q.ends e).1 ≠ (Q.ends e).2) (e : Fin (Q.m+Q.n+1)) :
    (Q.rootGadgetEnds e).1 ≠ (Q.rootGadgetEnds e).2 := by
  refine Fin.addCases ?_ ?_ e
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro k he
      simp only [rootGadgetEnds,Fin.append_left] at he
      exact hEnds k (Q.errorVertex.injective he)
    · intro v he
      have hh := congrArg Fin.val he
      simp only [rootGadgetEnds,Fin.append_left,Fin.append_right,errorRoot,errorVertex,
        Function.Embedding.coeFn_mk,Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero,add_zero] at hh
      omega
  · intro v he
    have hh := congrArg Fin.val he
    simp only [rootGadgetEnds,Fin.append_right,errorRoot,errorRootMate,Fin.val_natAdd,Fin.val_zero,Fin.val_one,add_zero] at hh
    omega

theorem root_gadget_nonneg (w : Guide Q) (err : V Q → ℚ) (hw : ∀ i, 0 ≤ w i) (hErr : ∀ v, 0 ≤ err v) :
    ∀ e, 0 ≤ Q.rootGadgetWeight w err e := by
  intro e
  refine Fin.addCases ?_ ?_ e
  · intro i
    refine Fin.addCases (fun j => ?_) (fun v => ?_) i
    · simpa only [rootGadgetWeight,Fin.append_left] using hw j
    · simpa only [rootGadgetWeight,Fin.append_left,Fin.append_right] using hErr v
  · intro v
    simp only [rootGadgetWeight,Fin.append_right,zero_le_one]

@[expose] def rootGadgetInstance (hEnds : ∀ e, (Q.ends e).1 ≠ (Q.ends e).2) : ExactLP.Instance :=
  ⟨Q.n+2,0,Q.m+Q.n+1,by omega,Fin.elim0,Q.rootGadgetEnds,Q.root_gadget_loopless hEnds,fun i => i.elim0⟩

theorem root_vertices_even (hQ : Even Q.n) : Even (Q.n+2) := hQ.add (by decide)

private theorem root_complement_cut (U : Finset (Fin (Q.n+2))) :
    ExactLP.matchingCut Q.rootGadgetEnds Uᶜ = ExactLP.matchingCut Q.rootGadgetEnds U := by
  ext e
  unfold ExactLP.matchingCut
  rw [mem_filter,mem_filter]
  simp only [ExactLP.separatesEndpoints,mem_univ,true_and,mem_compl]
  tauto

private theorem root_mate_inside_iff (w : Guide Q) (err : V Q → ℚ) (hw : ∀ e, 0 ≤ w e) (hErr : ∀ v, 0 ≤ err v)
    (U : Finset (Fin (Q.n+2))) (hCut : ExactLP.matchingCutMass Q.rootGadgetEnds (Q.rootGadgetWeight w err) U < 1) :
    Q.errorRoot ∈ U ↔ Q.errorRootMate ∈ U := by
  by_contra hb
  let j : Fin (Q.m+Q.n+1) := (0 : Fin 1).natAdd (Q.m+Q.n)
  have he : j ∈ ExactLP.matchingCut Q.rootGadgetEnds U := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [ExactLP.separatesEndpoints,rootGadgetEnds,j,Fin.append_right]
    tauto
  have h := single_le_sum (fun e _ => Q.root_gadget_nonneg w err hw hErr e) he
  have hj : Q.rootGadgetWeight w err j = 1 := by simp only [rootGadgetWeight,j,Fin.append_right]
  rw [hj] at h
  exact hCut.not_ge h

@[expose] def rootShoreProject (U : Finset (Fin (Q.n+2))) : Shore Q :=
  U.preimage Q.errorVertex Q.errorVertex.injective.injOn

@[simp] theorem rootShoreProject_mem (U : Finset (Fin (Q.n+2))) (v : V Q) :
    v ∈ Q.rootShoreProject U ↔ Q.errorVertex v ∈ U := mem_preimage

theorem root_shore_eq (U : Finset (Fin (Q.n+2))) (hR : Q.errorRoot ∉ U) (hM : Q.errorRootMate ∉ U) :
    U = (Q.rootShoreProject U).map Q.errorVertex := by
  ext v
  refine Fin.addCases ?_ ?_ v
  · intro u
    refine ⟨fun h => mem_map.mpr ⟨u,mem_preimage.mpr h,rfl⟩,?_⟩
    rintro hh
    obtain ⟨j,hj,h⟩ := mem_map.mp hh
    have he : j = u := Q.errorVertex.injective h
    exact mem_preimage.mp (he ▸ hj)
  · intro j
    fin_cases j <;> simp only [errorRoot,errorRootMate] at hR hM
    · exact ⟨fun h => (hR h).elim,fun h => by
        obtain ⟨i,_,he⟩ := mem_map.mp h
        have hh := congrArg Fin.val he
        simp only [errorVertex,Function.Embedding.coeFn_mk,Fin.val_castAdd,Fin.val_natAdd] at hh
        have hi := i.isLt
        omega⟩
    · exact ⟨fun h => (hM h).elim,fun h => by
        obtain ⟨i,_,he⟩ := mem_map.mp h
        have hh := congrArg Fin.val he
        simp only [errorVertex,Function.Embedding.coeFn_mk,Fin.val_castAdd,Fin.val_natAdd] at hh
        have hi := i.isLt
        omega⟩

private theorem root_cut_value (w : Guide Q) (err : V Q → ℚ) (U : Finset (Fin (Q.n+2)))
    (hR : Q.errorRoot ∉ U) (hM : Q.errorRootMate ∉ U) :
    ExactLP.matchingCutMass Q.rootGadgetEnds (Q.rootGadgetWeight w err) U =
      Q.matchMass w (Q.cut univ (Q.rootShoreProject U)) + ∑ v ∈ Q.rootShoreProject U, err v := by
  unfold ExactLP.matchingCutMass ExactLP.matchingCut matchMass cut
  simp only [sum_filter]
  rw [Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [rootGadgetEnds,rootGadgetWeight,Fin.append_left,Fin.append_right,ExactLP.separatesEndpoints,rootShoreProject_mem,hR,hM,
    not_false_eq_true,false_and,and_true,false_or,or_false,ite_false,sum_const_zero,add_zero]
  have hSum : (∑ v ∈ Q.rootShoreProject U, err v) = ∑ v, if Q.errorVertex v ∈ U then err v else 0 := by
    rw [← sum_filter]
    congr 1
    ext v
    simp only [mem_filter,mem_univ,true_and,rootShoreProject_mem]
  rw [hSum]
  congr 1
  apply sum_congr rfl
  intro e _
  by_cases h₁ : Q.errorVertex (Q.ends e).1 ∈ U <;> by_cases h₂ : Q.errorVertex (Q.ends e).2 ∈ U <;> simp [h₁,h₂]

end WeightedECSS.Graph
