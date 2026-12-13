module

public import Solution.Ascending.NearMSTBounds
import Solution.Optimization.SpanningTree
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Establish positive guide cost on a normalized nontrivial graph
and handle the case where the free forest is already spanning. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem admissible_nonneg {d : Guide G} (hd : G.admissible d) (e : E G) : 0 ≤ d e := by
  by_cases h : e ∈ G.free
  · rw [hd.1 e h]
  · exact (G.nonneg e).trans (hd.2 e (mem_sdiff.mpr ⟨mem_univ _,h⟩)).1

theorem dot_nonneg {d : Guide G} {x : Point G} (hd : ∀ e, 0 ≤ d e) (hx : ∀ e, 0 ≤ x e) : 0 ≤ G.dot d x :=
  sum_nonneg fun e _ => mul_nonneg (Rat.cast_nonneg.mpr (hd e)) (hx e)

theorem positive_cost_of_normal {x : Point G} (hn : 2 ≤ G.n) (hG : G.normal) (hx : G.boxed x) :
    0 < G.z x := by
  have he (e : E G) : 0 ≤ (G.c e : ℝ) * x e := mul_nonneg (Rat.cast_nonneg.mpr (G.nonneg e)) (hx.1 e).1
  by_contra! h
  have hz : G.z x = 0 := le_antisymm h (sum_nonneg (s := univ) fun e _ => he e)
  have hZero {e : E G} (hNot : e ∉ G.free) : x e = 0 := by
    have hPos : (0 : ℝ) < G.c e := Rat.cast_pos.mpr
      (lt_of_le_of_ne (G.nonneg e) (fun h => hNot (mem_filter.mpr ⟨mem_univ _,h.symm⟩)))
    have hle : (G.c e : ℝ)*x e ≤ G.z x := single_le_sum (fun e _ => he e) (mem_univ e)
    rw [hz] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_right hle hPos) (hx.1 e).1
  have hFeasible : G.feasible G.free := by
    intro S hS
    have hMass := hx.2 S hS
    have hSub : G.cut G.free S ⊆ G.cut univ S := G.cut_mono (subset_univ _) _
    have hEq : G.mass x (G.cut univ S) = G.mass x (G.cut G.free S) := by
      symm
      apply sum_subset hSub
      intro e he hf
      exact hZero (fun hFree => hf ((G.mem_cut_iff _ _ _).mpr ⟨hFree,((G.mem_cut_iff _ _ _).mp he).2⟩))
    have hCard : G.mass x (G.cut G.free S) ≤ ((G.cut G.free S).card : ℝ) := by
      calc
        _ ≤ ∑ e ∈ G.cut G.free S, (1 : ℝ) := sum_le_sum fun e _ => (hx.1 e).2
        _ = _ := by simp
    rw [hEq] at hMass
    exact_mod_cast hMass.trans hCard
  by_cases hFree : G.free.Nonempty
  · obtain ⟨f,hf⟩ := hFree
    have hNot := (hG.1 f hf).2
    obtain ⟨S,hS⟩ := not_forall.mp hNot
    obtain ⟨hSep,hNone⟩ := not_imp.mp hS
    have hProper : G.proper S := ⟨⟨_,hSep.1⟩,fun h => hSep.2 (h.symm ▸ mem_univ _)⟩
    have hEmpty : G.cut (G.free.erase f) S = ∅ := not_nonempty_iff_eq_empty.mp hNone
    have hSub : G.cut G.free S ⊆ {f} := by
      intro e he
      by_contra hn
      have hE := (G.mem_cut_iff _ _ _).mp he
      exact notMem_empty e (hEmpty ▸ (G.mem_cut_iff _ _ _).mpr ⟨mem_erase.mpr ⟨fun h => hn (mem_singleton.mpr h),hE.1⟩,hE.2⟩)
    have hc := (hFeasible S hProper).trans (card_le_card hSub)
    rw [card_singleton] at hc
    omega
  · have hEmpty := not_nonempty_iff_eq_empty.mp hFree
    let u : V G := ⟨0,by omega⟩
    let v : V G := ⟨1,by omega⟩
    have hProper : G.proper {u} := ⟨singleton_nonempty _,fun h => by
      have hv : v ∈ ({u} : Shore G) := h.symm ▸ mem_univ v
      have he := congrArg Fin.val (mem_singleton.mp hv)
      simp [v,u] at he⟩
    have hh := hFeasible {u} hProper
    simp [hEmpty,cut] at hh

theorem mst_eq_of_minimum {d : Guide G} {T : Edges G} (hT : G.tree T)
    (hMin : ∀ S, G.tree S → G.mass (fun e => (d e : ℝ)) T ≤ G.mass (fun e => (d e : ℝ)) S) :
    G.mst d = G.mass (fun e => (d e : ℝ)) T := by
  apply IsLeast.csInf_eq
  refine ⟨⟨T,hT,?_⟩,?_⟩
  · simp [cost,mass,Rat.cast_sum]
  · rintro _ ⟨S,hS,rfl⟩
    simpa only [cost,Rat.cast_sum,mass] using hMin S hS

theorem dot_ge_mst {d : Guide G} {x : Point G} (hd : G.admissible d) (hx : G.ordinary x) :
    G.mst d ≤ G.dot d x := by
  obtain ⟨T,hT,hMin,hCost⟩ := WeightedECSS.spanning_tree_bound G x hx (fun e => (d e : ℝ))
    (fun e => Rat.cast_nonneg.mpr (G.admissible_nonneg hd e))
  rw [G.mst_eq_of_minimum hT hMin]
  exact hCost

theorem free_joined_of_k_le_one (hk : G.k ≤ 1) (u v : V G) : G.joined G.free u v := by
  have hu := (G.mem_components_iff G.free (G.component G.free u)).mpr ⟨u,rfl⟩
  have hv := (G.mem_components_iff G.free (G.component G.free v)).mpr ⟨v,rfl⟩
  have he : G.component G.free u = G.component G.free v := by
    apply Finset.card_le_one.mp hk _ hu _ hv
  exact (G.component_eq_iff _ _ _).mp he

theorem mst_eq_zero_of_free_spanning {d : Guide G} (hd : G.admissible d) (hG : G.normal) (hk : G.k ≤ 1) :
    G.mst d = 0 := by
  have hT : G.tree G.free := ⟨hG.1,G.free_joined_of_k_le_one hk⟩
  have hFree : G.mass (fun e => (d e : ℝ)) G.free = 0 := sum_eq_zero fun e he => Rat.cast_eq_zero.mpr (hd.1 e he)
  rw [G.mst_eq_of_minimum hT (fun S _ => by
    rw [hFree]
    exact sum_nonneg fun e _ => Rat.cast_nonneg.mpr (G.admissible_nonneg hd e)),hFree]

end WeightedECSS.Graph
