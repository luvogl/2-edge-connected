module

public import Model
import Solution.Graph.Connectivity
import Solution.Normalization.Optimum
import Solution.Normalization.Projection
import Solution.Relaxation.ClosedFeasibleSets
import Solution.Relaxation.IntegralPoints
import Solution.ThinSets.Validity

/-! LP attainment, benchmark comparisons, and the integral extension in original coordinates. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

private lemma compact_cut_objectives (p : Point G → Prop) (hclosed : IsClosed {x | p x})
    (hcut : ∀ x, p x → G.cutFeasible x)
    (hzero : ∀ x, p x → p (G.zeroFreeCoordinates x)) :
    IsCompact {z : ℝ | ∃ x, p x ∧ z = G.z x} := by
  let box : Set (Point G) := Set.Icc 0 1
  have hc : IsCompact (box ∩ {x | p x}) := isCompact_Icc.inter_right hclosed
  have he : G.z '' (box ∩ {x | p x}) = {z | ∃ x, p x ∧ z = G.z x} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx.2,rfl⟩
    · rintro ⟨x,hx,hz⟩
      refine ⟨G.zeroFreeCoordinates x,⟨zeroFreeCoordinates_box G (hcut x hx),hzero x hx⟩,?_⟩
      exact (spend_zeroFreeCoordinates G x Subset.rfl).trans hz.symm
  rw [← he]
  exact hc.image (continuous_spend G G.links)

private lemma half_optimum (K : ℚ) (hK : 1 ≤ K) (hf : G.feasible univ) :
    IsLeast {z : ℝ | ∃ x, G.half x ∧ G.thinFeasible K x ∧ z = G.z x} (G.lp K) := by
  obtain ⟨A,hA,_⟩ := opt_purchase_attained G hf
  have hcompact := compact_cut_objectives G (fun x => G.half x ∧ G.thinFeasible K x)
    ((isClosed_half G).inter (isClosed_thinFeasible G K)) (fun _ h => h.1.1)
    (fun _ h => ⟨zeroFreeCoordinates_half G h.1,zeroFreeCoordinates_thinFeasible G h.2⟩)
  simp only [and_assoc] at hcompact
  have hhalf := half_of_cutFeasible_incidence G (cutFeasible_incidence_of_free_union G hA.2)
  obtain ⟨z,hz⟩ := hcompact.exists_isLeast
    ⟨G.z (G.incidence A),G.incidence A,hhalf,thin_price_valid G K hK A hA,rfl⟩
  have he : G.lp K = z := hz.csInf_eq
  exact he.symm ▸ hz

private lemma weak_optimum (K : ℚ) (hK : 1 ≤ K) (hf : G.feasible univ) :
    IsLeast {z : ℝ | ∃ x, G.cutFeasible x ∧ G.thinFeasible K x ∧ z = G.z x} (G.weakLp K) := by
  obtain ⟨x,hx,ht,hz⟩ := (half_optimum G K hK hf).1
  have hcompact := compact_cut_objectives G (fun x => G.cutFeasible x ∧ G.thinFeasible K x)
    ((isClosed_cutFeasible G).inter (isClosed_thinFeasible G K)) (fun _ h => h.1)
    (fun _ h => ⟨zeroFreeCoordinates_cutFeasible G h.1,zeroFreeCoordinates_thinFeasible G h.2⟩)
  simp only [and_assoc] at hcompact
  obtain ⟨z,hz⟩ := hcompact.exists_isLeast ⟨G.lp K,x,hx.1,ht,hz⟩
  have he : G.weakLp K = z := hz.csInf_eq
  exact he.symm ▸ hz

lemma exists_weak_lp_point (K : ℚ) (hK : 1 ≤ K) (hf : G.feasible univ) :
    ∃ x, G.cutFeasible x ∧ G.thinFeasible K x ∧ G.weakLp K = G.z x :=
  (weak_optimum G K hK hf).1

lemma weak_lp_le_point (K : ℚ) (hK : 1 ≤ K) (hf : G.feasible univ)
    (x : Point G) (hx : G.cutFeasible x) (ht : G.thinFeasible K x) : G.weakLp K ≤ G.z x :=
  (weak_optimum G K hK hf).2 ⟨x,hx,ht,rfl⟩

lemma weak_lp_le_lp (K : ℚ) (hK : 1 ≤ K) (hf : G.feasible univ) :
    G.weakLp K ≤ G.lp K := by
  obtain ⟨x,hx,ht,hz⟩ := (half_optimum G K hK hf).1
  exact (weak_optimum G K hK hf).2 ⟨x,hx.1,ht,hz⟩

lemma lp_le_opt (K : ℚ) (hK : 1 ≤ K) (hf : G.feasible univ) : G.lp K ≤ G.opt := by
  obtain ⟨A,hA,hopt⟩ := opt_purchase_attained G hf
  have hhalf := half_of_cutFeasible_incidence G (cutFeasible_incidence_of_free_union G hA.2)
  exact (half_optimum G K hK hf).2
    ⟨G.incidence A,hhalf,thin_price_valid G K hK A hA,(z_incidence G A).trans hopt |>.symm⟩

lemma original_incidence_extension {N : Graph} (K : ℚ) (hK : 1 ≤ K) (R : Reduction G N)
    (hr : R.valid G) {A : Edges G} (hA : G.feasible A) :
    ∃ y, G.allVariableGraph.half (G.incidence A) ∧ N.cutFeasible y ∧ N.thinFeasible K y ∧
      N.z y ≤ R.scale * G.spend (G.incidence A) univ := by
  obtain ⟨D,hD,hprice⟩ := Reduction.feasible_project R hr hA
  refine ⟨N.incidence D, ?_,cutFeasible_incidence_of_free_union N hD.2,thin_price_valid N K hK D hD,?_⟩
  · exact half_incidence G.allVariableGraph hA
  · rw [z_incidence N D, spend_incidence G, univ_inter]
    exact_mod_cast hprice

end BoundedWeights
