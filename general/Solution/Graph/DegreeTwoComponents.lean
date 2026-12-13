module

public import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Solution.Graph.CutSums
import Solution.Graph.ForestPaths
import Solution.Graph.SpanningForest
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! A connected component of degree at most two is a path or a robust cycle,
with parallel labels allowed for two-cycles. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem internal_component_eq {A : Edges G} {C : Shore G} (hC : C ∈ G.components A) :
    G.internal A C = G.componentEdges A C := by
  ext e
  refine ⟨fun h => G.mem_componentEdges.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩,?_⟩
  intro h
  obtain ⟨hA,h₁⟩ := G.mem_componentEdges.mp h
  exact mem_filter.mpr ⟨hA,h₁,(G.componentEnds hC hA).mp h₁⟩

theorem degree_sum_mod_two (A : Edges G) (S : Shore G) :
    (∑ v ∈ S, G.degree A v) ≡ (G.cut A S).card [MOD 2] := by
  unfold degree cut
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply Nat.ModEq.sum
  intro e _
  let a := (G.ends e).1
  let b := (G.ends e).2
  by_cases hab : a = b
  · simp [a,b] at hab
    simp only [hab,iff_self,not_true_eq_false,ite_false,sum_const_zero]
    rfl
  · have hOne (v : V G) : (if ¬ (a ∈ ({v} : Shore G) ↔ b ∈ ({v} : Shore G)) then 1 else 0) =
        (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
      simp only [mem_singleton]
      by_cases ha : a = v <;> by_cases hb : b = v <;> simp_all
    change (∑ v ∈ S, if ¬ (a ∈ ({v} : Shore G) ↔ b ∈ ({v} : Shore G)) then _ else _) ≡
      (if ¬ (a ∈ S ↔ b ∈ S) then _ else _) [MOD 2]
    simp only [hOne,sum_add_distrib,Nat.ModEq]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha,hb]

theorem degree_sum_supported {A : Edges G} {C : Shore G} (hA : A ⊆ G.internal univ C)
    (hloop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) : ∑ v ∈ C, G.degree A v = 2*A.card := by
  unfold degree cut
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  have he (f : E G) (hf : f ∈ A) :
      (∑ v ∈ C, if ¬ ((G.ends f).1 ∈ ({v} : Shore G) ↔ (G.ends f).2 ∈ ({v} : Shore G)) then (1:ℕ) else 0) = 2 := by
    obtain ⟨ha,hb⟩ := (mem_filter.mp (hA hf)).2
    have hOne (v : V G) :
        (if ¬ ((G.ends f).1 ∈ ({v} : Shore G) ↔ (G.ends f).2 ∈ ({v} : Shore G)) then (1:ℕ) else 0) =
        (if (G.ends f).1 = v then 1 else 0) + (if (G.ends f).2 = v then 1 else 0) := by
      have h := hloop f hf
      simp only [mem_singleton]
      by_cases h₁ : (G.ends f).1 = v <;> by_cases h₂ : (G.ends f).2 = v <;> simp_all
    simp only [hOne,sum_add_distrib]
    simp [ha,hb]
  rw [sum_congr rfl he]
  simp [mul_comm]

theorem degreeTwo_component {A : Edges G} {C : Shore G} (hC : C ∈ G.components A) (hD : ∀ v, G.degree A v ≤ 2)
    (hloop : ∀ e ∈ A, (G.ends e).1 ≠ (G.ends e).2) :
    let W := G.internal A C
    G.paths W ∨ (W.card = C.card ∧ ∀ u ∈ C, ∀ v ∈ C, G.robust W u v) := by
  let W := G.internal A C
  have hWC := G.internal_component_eq hC
  have hWA : W ⊆ A := filter_subset _ _
  have hW : W ⊆ G.internal univ C := filter_subset_filter _ (subset_univ _)
  have hdeg v : G.degree W v ≤ 2 := (G.degree_mono hWA v).trans (hD v)
  by_cases hF : G.forest W
  · exact Or.inl ⟨hF,hdeg⟩
  · right
    obtain ⟨T,_,hT,hTF,hspan⟩ := G.exists_spanning_forest_extension (S := W)
      (show G.forest ∅ by simp [forest]) (empty_subset _)
    obtain ⟨r,hr⟩ := G.mem_components_iff _ _ |>.mp hC
    have hrC : r ∈ C := hr ▸ (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
    have hjoin (u v : V G) (hu : u ∈ C) (hv : v ∈ C) : G.joined W u v := by
      change G.joined (G.internal A C) u v
      rw [hWC]
      exact G.joined_componentEdges_of_mem hC hu hv
    have hTC : C ∈ G.components T := (G.mem_components_iff _ _).mpr ⟨r,by
      ext v
      rw [G.mem_component_iff]
      constructor
      · intro hv
        rw [← hr]
        exact (G.mem_component_iff _ _ _).mpr (G.joined_mono (hT.trans hWA) hv)
      · intro hv
        exact hspan r v (hjoin r v hrC hv)⟩
    have hTcomp : G.componentEdges T C = T := by
      ext f
      exact G.mem_componentEdges.trans ⟨And.left,fun hf => ⟨hf,(mem_filter.mp (hT hf)).2.1⟩⟩
    have hTsize := G.card_componentEdges_add_one hTF hTC
    rw [hTcomp] at hTsize
    have hnon : T ≠ W := fun heq => hF (heq ▸ hTF)
    have hlt := card_lt_card (ssubset_of_subset_of_ne hT hnon)
    have hsum : (∑ v ∈ C, G.degree W v) = 2*W.card := G.degree_sum_supported hW (fun e he => hloop e (hWA he))
    have hle : (∑ v ∈ C, G.degree W v) ≤ 2*C.card := calc
      _ ≤ ∑ _v ∈ C, 2 := sum_le_sum fun v _ => hdeg v
      _ = _ := by simp [Nat.mul_comm]
    have hcard : W.card = C.card := by omega
    have hdegrees (v : V G) (hv : v ∈ C) : G.degree W v = 2 := by
      have h := sum_erase_add C (fun w => G.degree W w) hv
      have hrest : (∑ w ∈ C.erase v, G.degree W w) ≤ 2*(C.card-1) := calc
        _ ≤ ∑ _w ∈ C.erase v, 2 := sum_le_sum fun w _ => hdeg w
        _ = _ := by rw [sum_const_nat (fun _ _ => rfl),card_erase_of_mem hv,Nat.mul_comm]
      have hn : 1 ≤ C.card := card_pos.mpr ⟨v,hv⟩
      have hvdeg := hdeg v
      omega
    refine ⟨hcard,?_⟩
    intro u hu v hv S hsep
    have hpos := card_pos.mpr (hjoin u v hu hv S hsep)
    have hpar := G.degree_sum_mod_two W S
    have heq : (∑ v ∈ S, G.degree W v) ≡ 0 [MOD 2] := by
      rw [← sum_const_zero (s := S)]
      apply Nat.ModEq.sum
      intro w _
      by_cases hw : w ∈ C
      · rw [hdegrees w hw]
        decide
      · have hz := G.degree_componentEdges hC w
        rw [← hWC,ite_eq_right hw] at hz
        rw [hz]
    have hmod := hpar.symm.trans heq
    change (G.cut W S).card % 2 = 0 at hmod
    change 2 ≤ (G.cut W S).card
    omega

end WeightedECSS.Graph
