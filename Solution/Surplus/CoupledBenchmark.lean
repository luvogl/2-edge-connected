module

public import Model
import Solution.Normalization.Optimum
import Solution.Normalization.Projection
import Solution.Relaxation.ClosedFeasibleSets
import Solution.Relaxation.IntegralPoints
import Solution.ThinSets.Validity

/-! Attainment and the integral upper bound for the surplus benchmark. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

private lemma surplus_spend_zeroFreeCoordinates (G : Graph) (x : Point G) :
    G.surplus.spend (G.zeroFreeCoordinates x) univ = G.surplus.spend x univ := by
  classical
  unfold spend
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ G.links
  · rw [zeroFreeCoordinates_of_link G x he]
  have hf : e ∈ G.free := by
    by_contra hn
    exact he (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
  let e' : E G := e
  have hc : G.c e' = 0 := by
    change e' ∈ (univ : Edges G).filter (fun a => G.c a = 0) at hf
    exact (mem_filter.mp hf).2
  have hmin : 0 ≤ G.minCost := by
    have hn : (univ : Edges G).Nonempty := ⟨e',mem_univ _⟩
    rw [minCost,dite_eq_left hn]
    obtain ⟨f,_,hf⟩ := mem_image.mp (min'_mem (univ.image G.c) (hn.image G.c))
    exact hf ▸ G.nonneg f
  have hz : G.surplus.c e = 0 := by
    exact (show max (0:ℚ) (G.c e' - G.minCost) = 0 by rw [hc]; exact max_eq_left (sub_nonpos.mpr hmin))
  simp [hz]

private lemma surplusPair_zeroFreeCoordinates {G N : Graph} (R : Reduction G.surplus N) (K : ℚ)
    {x : Point G} {y : Point N} (h : G.surplusPair R K x y) :
    G.surplusPair R K (G.zeroFreeCoordinates x) (N.zeroFreeCoordinates y) := by
  refine ⟨zeroFreeCoordinates_half G h.1,zeroFreeCoordinates_cutFeasible N h.2.1,
    zeroFreeCoordinates_thinFeasible N h.2.2.1,?_⟩
  simpa only [z,spend_zeroFreeCoordinates N y Subset.rfl,surplus_spend_zeroFreeCoordinates] using h.2.2.2

private lemma surplus_costs_compact {G N : Graph} (R : Reduction G.surplus N) (K : ℚ) :
    IsCompact {z : ℝ | ∃ x y, G.surplusPair R K x y ∧ G.z x = z} := by
  let pairs : Set (Point G × Point N) := {p | G.surplusPair R K p.1 p.2}
  let box : Set (Point G × Point N) := Set.Icc (0,0) (1,1)
  have hclosed : IsClosed pairs := by
    change IsClosed ((Prod.fst ⁻¹' {x : Point G | G.half x}) ∩
      ((Prod.snd ⁻¹' {y : Point N | N.cutFeasible y}) ∩
      ((Prod.snd ⁻¹' {y : Point N | N.thinFeasible K y}) ∩
        {p : Point G × Point N | N.z p.2 ≤ (R.scale : ℝ)*G.surplus.spend p.1 univ})))
    exact ((isClosed_half G).preimage continuous_fst).inter
      (((isClosed_cutFeasible N).preimage continuous_snd).inter
        (((isClosed_thinFeasible N K).preimage continuous_snd).inter
          (isClosed_le ((continuous_spend N N.links).comp continuous_snd)
            (continuous_const.mul ((continuous_spend G.surplus univ).comp continuous_fst)))))
  have hc : IsCompact (box ∩ pairs) := isCompact_Icc.inter_right hclosed
  have hZ : Continuous (fun p : Point G × Point N => G.z p.1) :=
    (continuous_spend G G.links).comp continuous_fst
  have himage : (fun p : Point G × Point N => G.z p.1) '' (box ∩ pairs) =
      {z : ℝ | ∃ x y, G.surplusPair R K x y ∧ G.z x = z} := by
    ext z₀
    constructor
    · rintro ⟨p,hp,he⟩
      exact ⟨p.1,p.2,hp.2,he⟩
    · rintro ⟨x,y,h,he⟩
      refine ⟨(G.zeroFreeCoordinates x,N.zeroFreeCoordinates y),⟨?_,surplusPair_zeroFreeCoordinates R K h⟩,?_⟩
      · have hx := zeroFreeCoordinates_box G h.1.1
        have hy := zeroFreeCoordinates_box N h.2.1
        exact ⟨⟨hx.1,hy.1⟩,⟨hx.2,hy.2⟩⟩
      · exact (spend_zeroFreeCoordinates G x Subset.rfl).trans he
  rw [← himage]
  exact hc.image hZ

/-- lem:surplus-lp -/
theorem surplus_lp_bound (G N : Graph) (K : ℚ) (hK : 1 ≤ K) (_hn : 2 ≤ G.n)
    (hf : G.feasible univ) (_hm : G.minCost = 1) (R : Reduction G.surplus N)
    (hr : R.valid G.surplus) (_hN : N.normal K) :
    let costs : Set ℝ := {z | ∃ x y, G.surplusPair R K x y ∧ G.z x = z}
    ∃ z, IsLeast costs z ∧ z ≤ G.opt := by
  classical
  obtain ⟨A,hA,hopt⟩ := opt_attained G hf
  obtain ⟨D,hD,hprice⟩ := Reduction.feasible_project R hr (show G.surplus.feasible A from hA)
  let A' : Edges G.surplus := A
  let x : Point G := G.surplus.incidence A'
  let y := N.incidence D
  have hx : G.half x := half_incidence G hA
  have hy : N.cutFeasible y := cutFeasible_incidence_of_free_union N hD.2
  have hspend : G.surplus.spend x univ = (G.surplus.price A : ℝ) := by
    calc
      _ = (G.surplus.price ((univ : Edges G.surplus) ∩ A') : ℝ) := spend_incidence G.surplus A' univ
      _ = _ := by rw [univ_inter]
  have hyprice : N.z y = (N.price D : ℝ) := z_incidence N D
  have hcoupled : G.surplusPair R K x y := by
    refine ⟨hx,hy,thin_price_valid N K hK D hD,?_⟩
    rw [hspend,hyprice]
    exact_mod_cast hprice
  have hmem : G.z x ∈ {z | ∃ x y, G.surplusPair R K x y ∧ G.z x = z} := ⟨x,y,hcoupled,rfl⟩
  obtain ⟨z,hz⟩ := (surplus_costs_compact R K).exists_isLeast ⟨G.z x,hmem⟩
  exact ⟨z,hz,(hz.2 hmem).trans_eq ((z_incidence G A).trans hopt)⟩

end BoundedWeights
