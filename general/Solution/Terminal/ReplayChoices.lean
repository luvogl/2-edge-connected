module

public import Solution.Terminal.Indices
import Solution.Ascending.AwayCrossings
import Solution.Graph.Connectivity
import Solution.Graph.CutSums
import Mathlib.Tactic

/-! On a sole purchased crossing, the band recipe fixes the parent, split child, and consecutive bank. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem part_eq_of_common_vertex {i : ℕ} {C D : Shore G} (hC : C ∈ a.parts i) (hD : D ∈ a.parts i)
    {u : V G} (hu : u ∈ C) (hv : u ∈ D) : C = D := by
  by_contra hn
  exact disjoint_left.mp (G.components_disjoint _ C hC D hD hn) hu hv

theorem sole_crossing_in_part {A : Edges G} {S C : Shore G} {f : E G} (hf : G.cut A S = {f})
    (hC : (G.cut (G.internal A C) S).Nonempty) : f ∈ G.internal A C := by
  obtain ⟨e,he⟩ := hC
  have h := mem_singleton.mp (hf ▸ G.cut_mono (filter_subset _ _) S he)
  exact h ▸ ((G.mem_cut_iff _ _ _).mp he).1

theorem part_of_sole_crossing_unique {i : ℕ} {A : Edges G} {S C D : Shore G} {f : E G}
    (hC : C ∈ a.parts i) (hD : D ∈ a.parts i) (hf : G.cut A S = {f})
    (hCC : (G.cut (G.internal A C) S).Nonempty) (hDC : (G.cut (G.internal A D) S).Nonempty) : C = D :=
  a.part_eq_of_common_vertex hC hD (mem_filter.mp (sole_crossing_in_part hf hCC)).2.1
    (mem_filter.mp (sole_crossing_in_part hf hDC)).2.1

theorem prior_sole_crossing {A B : Edges G} {S : Shore G} {f : E G}
    (hAB : A ⊆ B) (hf : G.cut B S = {f}) (hA : G.cut A S ≠ ∅) : G.cut A S = {f} := by
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hA
  have hSub : G.cut A S ⊆ {f} := (G.cut_mono hAB S).trans_eq hf
  exact Subset.antisymm hSub (singleton_subset_iff.mpr (mem_singleton.mp (hSub he) ▸ he))

theorem bank_shores_unique {i : ℕ} {S v w v' w' : Shore G} {f : E G}
    (hv : v ∈ a.parts i) (hw : w ∈ a.parts i) (hv' : v' ∈ a.parts i) (hw' : w' ∈ a.parts i)
    (hs : f ∈ G.cut univ S) (hvs : v ⊆ S) (hws : Disjoint w S) (hv's : v' ⊆ S) (hw's : Disjoint w' S)
    (hf : f ∈ G.betweenParts v w) (hf' : f ∈ G.betweenParts v' w') : v = v' ∧ w = w' := by
  have hC := ((G.mem_cut_iff _ _ _).mp hs).2
  have oriented {v w : Shore G} (hv : v ⊆ S) (hw : Disjoint w S) (hf : f ∈ G.betweenParts v w) :
      (if (G.ends f).1 ∈ S then (G.ends f).1 else (G.ends f).2) ∈ v ∧
      (if (G.ends f).1 ∈ S then (G.ends f).2 else (G.ends f).1) ∈ w := by
    have hV := ((G.mem_cut_iff _ _ _).mp (mem_inter.mp hf).1).2
    have hW := ((G.mem_cut_iff _ _ _).mp (mem_inter.mp hf).2).2
    split_ifs with hL
    · have hR : (G.ends f).2 ∉ S := fun h => hC (iff_of_true hL h)
      have hR' : (G.ends f).2 ∉ v := fun h => hR (hv h)
      have hL' : (G.ends f).1 ∉ w := fun h => disjoint_left.mp hw h hL
      constructor <;> by_contra hn
      · exact hV (iff_of_false hn hR')
      · exact hW (iff_of_false hL' hn)
    · have hR : (G.ends f).2 ∈ S := by by_contra h; exact hC (iff_of_false hL h)
      have hL' : (G.ends f).1 ∉ v := fun h => hL (hv h)
      have hR' : (G.ends f).2 ∉ w := fun h => disjoint_left.mp hw h hR
      constructor <;> by_contra hn
      · exact hV (iff_of_false hL' hn)
      · exact hW (iff_of_false hn hR')
  obtain ⟨h₁,h₂⟩ := oriented hvs hws hf
  obtain ⟨h₃,h₄⟩ := oriented hv's hw's hf'
  exact ⟨a.part_eq_of_common_vertex hv hv' h₁ h₃,a.part_eq_of_common_vertex hw hw' h₂ h₄⟩

theorem freshPenalty_unique {t : Trace G} {i : ℕ} {C S : Shore G} {f : E G}
    (hAB : t.entry i ⊆ t.bought (i+1)) (hcut : G.cut (t.bought (i+1)) S = {f})
    {P Q : Penalty G} (hP : a.freshPenalty t i C S P) (hQ : a.freshPenalty t i C S Q) : P = Q := by
  unfold freshPenalty at hP hQ
  dsimp only at hP hQ
  by_cases hA : G.cut (t.entry i) S = ∅
  · rw [ite_eq_left hA] at hP hQ
    split at hP
    · rename_i hD
      rw [ite_eq_left hD] at hQ
      exact hP.trans hQ.symm
    · rename_i hD
      rw [ite_eq_right hD] at hQ
      obtain ⟨v,hv,w,hw,hvS,hwS,_,_,_,hBetween,rfl⟩ := hP
      obtain ⟨v',hv',w',hw',hv'S,hw'S,_,_,_,hBetween',rfl⟩ := hQ
      have hf : f ∈ G.cut (t.bought (i+1)) S := hcut ▸ mem_singleton_self f
      obtain ⟨rfl,rfl⟩ := a.bank_shores_unique (mem_filter.mp hv).1 (mem_filter.mp hw).1 (mem_filter.mp hv').1
        (mem_filter.mp hw').1 (G.cut_mono (subset_univ _) _ hf) hvS hwS hv'S hw'S
        (hBetween (mem_union_left _ hf)) (hBetween' (mem_union_left _ hf))
      rfl
  · rw [ite_eq_right hA] at hP hQ
    obtain ⟨v,hv,_,hVC,_,_,_,_,rfl⟩ := hP
    obtain ⟨w,hw,_,hWC,_,_,_,_,rfl⟩ := hQ
    have hOld := prior_sole_crossing hAB hcut hA
    obtain rfl := a.part_of_sole_crossing_unique (mem_filter.mp hv).1 (mem_filter.mp hw).1 hOld hVC hWC
    rfl

theorem stepPenalty_unique {t : Trace G} {i : ℕ} {S : Shore G} {f : E G} {previous : Penalty G → Prop}
    (hAB : t.entry i ⊆ t.bought (i+1)) (hcut : G.cut (t.bought (i+1)) S = {f})
    (hPrev : G.cut (t.entry i) S = {f} → ∀ P Q, previous P → previous Q → P = Q)
    {P Q : Penalty G} (hP : a.stepPenalty t i S previous P) (hQ : a.stepPenalty t i S previous Q) : P = Q := by
  obtain ⟨C,hC,hCC,hP⟩ := hP
  obtain ⟨D,hD,hDC,hQ⟩ := hQ
  obtain rfl := a.part_of_sole_crossing_unique hC hD hcut hCC hDC
  dsimp only at hP hQ
  by_cases hL : a.large i C ∧ (a.fresh t i C S).Nonempty
  · rw [ite_eq_left hL] at hP hQ
    exact a.freshPenalty_unique hAB hcut hP hQ
  · rw [ite_eq_right hL] at hP hQ
    by_cases hA : G.cut (t.entry i) S = ∅
    · rw [ite_eq_left hA] at hP hQ
      exact hP.2.trans hQ.2.symm
    · rw [ite_eq_right hA] at hP hQ
      obtain ⟨v,hv,hvC,hP⟩ := hP
      obtain ⟨w,hw,hwC,hQ⟩ := hQ
      have hOld := prior_sole_crossing hAB hcut hA
      obtain rfl := a.part_of_sole_crossing_unique (mem_filter.mp hv).1 (mem_filter.mp hw).1 hOld hvC hwC
      by_cases hE : a.large i C ∧ a.eligibleChild i v
      · rw [ite_eq_left hE] at hP hQ
        exact hP.2.2.2.trans hQ.2.2.2.symm
      · rw [ite_eq_right hE] at hP hQ
        obtain ⟨T,hT,rfl⟩ := hP
        obtain ⟨U,hU,rfl⟩ := hQ
        cases hPrev hOld T U hT hU
        rfl

end WeightedECSS.Graph.Climb
