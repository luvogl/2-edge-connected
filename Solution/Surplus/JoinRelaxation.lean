module

public import Solution.Surplus.JoinDominant
import Solution.Graph.Connectivity
import Solution.Graph.ParityPaths
import Solution.Surplus.TreeJoin
import Mathlib.Algebra.BigOperators.ModEq

/-! The odd-cut system certifies a join and upper-bounds its price. -/

public section
noncomputable section
open Finset
open scoped BigOperators symmDiff
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

private lemma same_component_of_mem {A : Edges G} {u v : V G} (h : v ∈ G.component A u) :
    G.component A u = G.component A v := by
  have hv := (mem_component_iff G A u v).mp h
  ext w
  rw [mem_component_iff,mem_component_iff]
  exact ⟨fun h => joined_trans G (joined_symm G hv) h,joined_trans G hv⟩

private lemma join_of_component_parities (A : Edges G) (T : Shore G)
    (hEven : ∀ v, Even (T ∩ G.component A v).card) : ∃ J ⊆ A, G.odd J = T := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
    · exact ⟨∅,empty_subset _,odd_empty G⟩
    let C := G.component A u
    have huC : u ∈ C := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
    have huTC : u ∈ T ∩ C := mem_inter.mpr ⟨hu,huC⟩
    have hCard : 2 ≤ (T ∩ C).card := by
      have hp := card_pos.mpr ⟨u,huTC⟩
      have he := Nat.even_iff.mp (hEven u)
      change (T ∩ C).card % 2 = 0 at he
      omega
    obtain ⟨v,hv,huv⟩ : ∃ v ∈ T ∩ C, u ≠ v := by
      have hN : ((T ∩ C).erase u).Nonempty := card_pos.mp (by rw [card_erase_of_mem huTC]; omega)
      obtain ⟨v,hv⟩ := hN
      exact ⟨v,mem_of_mem_erase hv,(ne_of_mem_erase hv).symm⟩
    let P := ({u,v} : Shore G)
    let R := T \ P
    have hPT : P ⊆ T := insert_subset hu (singleton_subset_iff.mpr (mem_inter.mp hv).1)
    have hPC : P ⊆ C := insert_subset huC (singleton_subset_iff.mpr (mem_inter.mp hv).2)
    have hEven' (w : V G) : Even (R ∩ G.component A w).card := by
      let D := G.component A w
      by_cases hInt : (P ∩ D).Nonempty
      · obtain ⟨p,hp⟩ := hInt
        have hc := same_component_of_mem G (hPC (mem_inter.mp hp).1)
        have hd := same_component_of_mem G (mem_inter.mp hp).2
        have he : D = C := hd.trans hc.symm
        change Even (R ∩ D).card
        rw [he]
        have hR : R ∩ C = (T ∩ C) \ P := by
          ext z
          simp only [R,mem_inter,mem_sdiff]
          tauto
        rw [hR,card_sdiff_of_subset (subset_inter hPT hPC),card_pair huv]
        exact Even.tsub (hEven u) (by decide)
      · have hDisj := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hInt)
        have he : R ∩ D = T ∩ D := by
          ext z
          simp only [R,mem_inter,mem_sdiff]
          exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hp => disjoint_left.mp hDisj hp h.2⟩,h.2⟩⟩
        exact he.symm ▸ hEven w
    have hR : R ⊂ T := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨u,hu,fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)⟩
    obtain ⟨J,hJA,hJ⟩ := ih R hR hEven'
    obtain ⟨L,hLA,_,hL,_⟩ := exists_parity_path G ((mem_component_iff G A u v).mp (mem_inter.mp hv).2)
    have hL' : G.odd L = P := hL.trans (by
      rw [Finset.symmDiff_eq_union (by simpa only [disjoint_singleton_left,mem_singleton] using huv),singleton_union])
    have hD : Disjoint R P := sdiff_disjoint
    refine ⟨J ∆ L,symmDiff_subset_union.trans (union_subset hJA hLA),?_⟩
    rw [odd_symmDiff,hJ,hL',Finset.symmDiff_eq_union hD]
    exact sdiff_union_of_subset hPT

@[expose] def joinRelaxation (A : Edges G) (T : Shore G) (x : Point G) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ S : Shore G, Odd (T ∩ S).card → 1 ≤ ∑ e ∈ G.cut A S, x e

theorem join_of_relaxation {A : Edges G} {T : Shore G} {x : Point G} (hx : G.joinRelaxation A T x) :
    ∃ J ⊆ A, G.odd J = T := by
  apply join_of_component_parities
  intro v
  apply Nat.not_odd_iff_even.mp
  intro h
  have hcap := hx.2 (G.component A v) h
  rw [cut_component,sum_empty] at hcap
  norm_num at hcap

theorem integral_join_le_relaxation {A : Edges G} {T : Shore G} (c : E G → ℕ)
    {x : Point G} (hx : G.joinRelaxation A T x) :
    ∃ J, G.minJoin A T c J ∧ (G.joinWeight c J : ℝ) ≤ ∑ e ∈ A, (c e : ℝ)*x e := by
  obtain ⟨L,hLA,hLT⟩ := join_of_relaxation G hx
  obtain ⟨J,hJ⟩ := exists_minJoin G c hLA hLT
  let d (e : E G) := 2*c e
  have hd (U : Edges G) : G.joinWeight d U = 2*G.joinWeight c U := by
    simp only [joinWeight,d,mul_sum]
  have hJ' : G.minJoin A (G.odd J) d J := by
    refine ⟨hJ.1,rfl,fun U hUA hU => ?_⟩
    rw [hd,hd]
    exact Nat.mul_le_mul_left _ (hJ.2.2 U hUA (hU.trans hJ.2.1))
  have hEven (U : Edges G) : Even (G.joinWeight d U) := by rw [hd]; exact even_two_mul _
  have hCap (S : Shore G) (hS : Odd (G.cut J S).card) : 1 ≤ ∑ e ∈ G.cut A S, x e :=
    hx.2 S (by simpa only [hJ.2.1,inter_comm] using (cut_odd_iff G J S).mp hS)
  have h := minJoin_cost_le_fractional G d x hJ' (fun U _ _ => hEven U) hCap (fun e _ => hx.1 e)
  rw [hd] at h
  simp only [d,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,← mul_sum] at h
  exact ⟨J,hJ,by linarith only [h]⟩

end BoundedWeights.Graph
