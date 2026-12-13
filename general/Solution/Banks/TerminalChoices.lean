module

public import Solution.Banks.DoubledBank
public import Solution.Banks.QuotientConnectivity
import all Solution.Graph.ComponentEdges
import Solution.Graph.PathComponents
import Mathlib.Tactic

/-! A complementary pair uses the two opposite terminal positions of each nontrivial old path. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def insideBankEnd (D : Shore G) (e : E G) : V G :=
  if (G.ends e).1 ∈ D then (G.ends e).1 else (G.ends e).2

theorem insideBankEnd_mem {D : Shore G} {e : E G} (he : e ∈ G.cut univ D) :
    G.insideBankEnd D e ∈ D := by
  have hh := ((G.mem_cut_iff _ _ _).mp he).2
  unfold insideBankEnd
  split
  · assumption
  · by_contra hn
    exact hh (iff_of_false (by assumption) hn)

private theorem bank_end_cut {D : Shore G} {e : E G} (he : e ∈ G.cut univ D) :
    e ∈ G.cut univ {G.insideBankEnd D e} := by
  have hh := ((G.mem_cut_iff _ _ _).mp he).2
  have hne : (G.ends e).1 ≠ (G.ends e).2 := fun h => hh (h ▸ Iff.rfl)
  apply (G.mem_cut_iff _ _ _).mpr
  refine ⟨mem_univ _,?_⟩
  unfold insideBankEnd
  split <;> simp [hne,hne.symm]

private theorem bank_outside_forest {F : Edges G} {D : Shore G} {e : E G} (hD : D ∈ G.components F)
    (he : e ∈ G.cut univ D) : e ∉ F := by
  intro h
  exact ((G.mem_cut_iff _ _ _).mp he).2 (G.componentEnds hD h)

private theorem degree_union_disjoint {A B : Edges G} (h : Disjoint A B) (v : V G) :
    G.degree (A ∪ B) v = G.degree A v + G.degree B v := by
  unfold degree
  rw [G.cut_union,card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

private theorem nontrivial_component_degree_pos {F : Edges G} {D : Shore G} (hD : D ∈ G.components F)
    (hCard : 1 < D.card) {v : V G} (hv : v ∈ D) : 0 < G.degree F v := by
  obtain ⟨w,hw,hne⟩ := exists_mem_ne hCard v
  have h := G.joined_componentEdges_of_mem hD hv hw
  have hj := G.joined_mono (fun _ he => (G.mem_componentEdges.mp he).1) h
  exact card_pos.mpr (hj {v} ⟨mem_singleton_self _,fun h => hne (mem_singleton.mp h)⟩)

theorem opposite_choice_positions {F : Edges G} {D : Shore G} {e f : E G} (hD : D ∈ G.components F)
    (he : e ∈ G.cut univ D) (hef : G.oppositeChoices F e f) :
    G.degree F (G.insideBankEnd D e) ≤ 1 ∧ G.degree F (G.insideBankEnd D f) ≤ 1 ∧
      (1 < D.card → G.insideBankEnd D e ≠ G.insideBankEnd D f) := by
  have hf := (hef.2.1 D hD).mp he
  let u := G.insideBankEnd D e
  let v := G.insideBankEnd D f
  have hDis : Disjoint F ({e,f} : Edges G) := by
    apply disjoint_left.mpr
    intro g hg hg'
    rcases mem_insert.mp hg' with rfl | hg'
    · exact G.bank_outside_forest hD he hg
    · obtain rfl := mem_singleton.mp hg'
      exact G.bank_outside_forest hD hf hg
  have hE : e ∈ G.cut {e,f} {u} :=
    (G.mem_cut_iff _ _ _).mpr ⟨mem_insert_self _ _,((G.mem_cut_iff _ _ _).mp (G.bank_end_cut he)).2⟩
  have hF : f ∈ G.cut {e,f} {v} :=
    (G.mem_cut_iff _ _ _).mpr ⟨mem_insert_of_mem (mem_singleton_self _),((G.mem_cut_iff _ _ _).mp (G.bank_end_cut hf)).2⟩
  have hU := hef.2.2 u (card_pos.mpr ⟨e,hE⟩)
  have hV := hef.2.2 v (card_pos.mpr ⟨f,hF⟩)
  rw [G.degree_union_disjoint hDis] at hU hV
  have hu : 0 < G.degree {e,f} u := card_pos.mpr ⟨e,hE⟩
  have hv : 0 < G.degree {e,f} v := card_pos.mpr ⟨f,hF⟩
  change G.degree F u ≤ 1 ∧ G.degree F v ≤ 1 ∧ (1 < D.card → u ≠ v)
  refine ⟨by omega,by omega,fun hCard hEq => ?_⟩
  have hhk : ({e,f} : Edges G) ⊆ G.cut {e,f} {u} :=
    insert_subset hE (singleton_subset_iff.mpr (hEq.symm ▸ hF))
  have hDeg : 2 ≤ G.degree {e,f} u := by
    have hh := card_le_card hhk
    change 2 ≤ (G.cut {e,f} {u}).card
    simpa only [card_pair hef.1] using hh
  have hOld := G.nontrivial_component_degree_pos hD hCard (G.insideBankEnd_mem he)
  change 0 < G.degree F u at hOld
  omega

@[expose] def bankTerminalMask (F : Edges G) (D : Shore G) : Shore G :=
  D.filter fun v => G.degree F v ≤ 1

theorem bankTerminalMask_count {F : Edges G} {D : Shore G} (hD : D ∈ G.components F)
    (hDPath : G.paths (G.internal F D)) (hCard : 1 < D.card) :
    (G.bankTerminalMask F D).card = 2 := by
  let P := G.internal F D
  obtain ⟨r,hr⟩ := G.components_nonempty F hD
  have hP : D ∈ G.components P := by
    apply (G.mem_components_iff _ _).mpr
    refine ⟨r,?_⟩
    change G.component (G.internal F D) r = D
    rw [internal_component_eq G hD,component_componentEdges G hD,ite_eq_left hr]
  have hA : (G.componentEdges P D).Nonempty := by
    obtain ⟨v,hv,hn⟩ := exists_mem_ne hCard r
    have hJ := G.joined_componentEdges_of_mem hP hr hv
    have hh := hJ {r} ⟨mem_singleton_self _,fun h => hn (mem_singleton.mp h)⟩
    exact hh.mono (filter_subset _ _)
  have hTwo := G.component_degree_one_count hDPath hP hA
  have hSet : G.bankTerminalMask F D = D.filter (fun v => G.degree P v = 1) := by
    ext v
    simp only [bankTerminalMask,mem_filter]
    refine and_congr_right (fun hv => ?_)
    have hd := G.degree_componentEdges hD v
    rw [ite_eq_left hv,← internal_component_eq G hD] at hd
    have hPos := G.nontrivial_component_degree_pos hD hCard hv
    change G.degree P v = G.degree F v at hd
    omega
  rw [hSet,hTwo]

theorem opposite_terminal_pair {F : Edges G} {D : Shore G} {e f : E G}
    (hD : D ∈ G.components F) (hDPath : G.paths (G.internal F D)) (hCard : 1 < D.card)
    (he : e ∈ G.cut univ D) (hef : G.oppositeChoices F e f) :
    G.bankTerminalMask F D = {G.insideBankEnd D e,G.insideBankEnd D f} := by
  have hf := (hef.2.1 D hD).mp he
  obtain ⟨hU,hV,hNe⟩ := G.opposite_choice_positions hD he hef
  exact (eq_of_subset_of_card_le
    (insert_subset (mem_filter.mpr ⟨G.insideBankEnd_mem he,hU⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨G.insideBankEnd_mem hf,hV⟩)))
    (by
      change (G.bankTerminalMask F D).card ≤ ({G.insideBankEnd D e,G.insideBankEnd D f} : Shore G).card
      rw [G.bankTerminalMask_count hD hDPath hCard,card_pair (hNe hCard)])).symm

end WeightedECSS.Graph
