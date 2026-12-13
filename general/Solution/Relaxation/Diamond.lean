module

public import Solution.Relaxation.ClosedSets
import Solution.Relaxation.IntegralPoints
import Solution.ThinSets.Validity
import Solution.Optimization.SpanningTree
import Solution.Terminal.Histories
import Solution.Machines.Determinism
import Solution.Ascending.GridPrices
import Solution.Parameters
import Mathlib.Tactic

/-! Every feasible incidence vector satisfies the strengthened relaxation.
The ordinary and strengthened minima are attained. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS
open Graph

private theorem incidence_diamond (assembly : Machine) (ha : assembles assembly qGrid largeL)
    (G : Graph) (hG : G.normal) (hf : G.feasible univ) (H : Edges G) (hH : G.integral H) :
    G.diamond assembly (G.incidence H) := by
  refine ⟨G.ordinary_incidence hH,?_,?_⟩
  · intro T hT r U hU
    exact thin_price_valid kappa kappa_pos kappa_le G T r U H hT hU hH
  · intro d hd p hp
    constructor
    · intro T ht U J hj
      obtain ⟨htOK,htd⟩ := hist_terminalOK_and_demands ht
      exact terminal_rows G T htOK htd U J hj H hH
    · intro hk A hA
      obtain ⟨B,hB,_,hprice⟩ := ha G (G.upper d p) hG hf hk (G.upper_spaced hd hp.1)
      have hEq : A = B := setWord_injective (assembly.runs_unique hA hB)
      exact hEq.symm ▸ hprice H hH

private theorem price_install_free (G : Graph) (H : Edges G) :
    G.price (G.free ∪ H) = G.price H := by
  classical
  have hz (A : Edges G) (hA : A ⊆ G.free) : G.price A = 0 := by
    apply sum_eq_zero
    intro e he
    exact (G.mem_free_iff e).mp (hA he)
  have he := sum_union_inter (s₁ := G.free) (s₂ := H) (f := G.c)
  change G.price (G.free ∪ H) + G.price (G.free ∩ H) = G.price G.free + G.price H at he
  rwa [hz _ inter_subset_left,hz _ Subset.rfl,add_zero,zero_add] at he

/-- All integral purchases with their free labels installed satisfy the
diamond relaxation, whose optimum lies between the ordinary value and OPT. -/
theorem relaxation_valid (assembly : Machine) (ha : assembles assembly qGrid largeL)
    (G : Graph) (_hn : 1 ≤ G.n) (hG : G.normal) (hf : G.feasible univ) :
    (∀ H, G.integral H → G.diamond assembly (G.incidence H)) ∧
    (∃ x, G.ordinary x ∧ G.z x = G.z₀) ∧
    (∃ x, G.diamond assembly x ∧ G.z x = G.zDiamond assembly) ∧
    G.mst G.c ≤ G.z₀ ∧ G.z₀ ≤ G.zDiamond assembly ∧ G.zDiamond assembly ≤ G.opt := by
  have hInc := incidence_diamond assembly ha G hG hf
  have huniv : G.integral univ := ⟨hf,subset_univ _⟩
  have hDiamond := G.objective_minimum (G.diamond assembly) (G.isClosed_diamond assembly)
    (fun _ hx => hx.1.1) ⟨G.incidence univ,hInc univ huniv⟩
  have hOrdinary := G.objective_minimum G.ordinary G.isClosed_ordinary
    (fun _ hx => hx.1) ⟨G.incidence univ,G.ordinary_incidence huniv⟩
  obtain ⟨x,hx,hxz⟩ := hOrdinary.1
  obtain ⟨y,hy,hyz⟩ := hDiamond.1
  change G.z₀ = G.z x at hxz
  change G.zDiamond assembly = G.z y at hyz
  refine ⟨hInc,⟨x,hx,hxz.symm⟩,⟨y,hy,hyz.symm⟩,?_,?_,?_⟩
  · let d : Point G := fun e => (G.c e : ℝ)
    obtain ⟨T,hT,_,hprice⟩ := spanning_tree_bound G x hx d
      (fun e => by change 0 ≤ (G.c e : ℝ); exact_mod_cast G.nonneg e)
    have hb : BddBelow {v | ∃ S, G.tree S ∧ v = (G.cost G.c S : ℝ)} := by
      refine ⟨0,?_⟩
      rintro _ ⟨S,_,rfl⟩
      exact_mod_cast (sum_nonneg fun e _ => G.nonneg e : 0 ≤ G.cost G.c S)
    have hm : G.mst G.c ≤ (G.cost G.c T : ℝ) :=
      csInf_le hb ⟨T,hT,rfl⟩
    rw [hxz]
    exact hm.trans (by simpa only [cost,Rat.cast_sum,d,mass,z,spend] using hprice)
  · exact hOrdinary.2 ⟨y,hy.1,hyz⟩
  · unfold opt
    have hn : {v : ℝ | ∃ H, G.feasible H ∧ v = (G.price H : ℝ)}.Nonempty :=
      ⟨(G.price univ : ℝ),univ,hf,rfl⟩
    apply le_csInf hn
    rintro _ ⟨A,hA,rfl⟩
    have hF : G.integral (G.free ∪ A) := by
      refine ⟨?_,subset_union_left⟩
      intro S hS
      exact (hA S hS).trans (card_le_card (cut_mono G subset_union_right S))
    have hz : G.z (G.incidence (G.free ∪ A)) = (G.price A : ℝ) := by
      rw [G.z_incidence,price_install_free]
    exact hDiamond.2 ⟨G.incidence (G.free ∪ A), hInc _ hF, hz.symm⟩

end WeightedECSS
