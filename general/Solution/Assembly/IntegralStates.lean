module

public import Solution.Assembly.Hierarchy
public import Solution.Frontier.VirtualCuts
import Solution.Graph.CutSums
import Mathlib.Tactic

/-! A good cluster of an integral comparison determines a valid state.
Its internal comparison labels alone form a purchase for its two exits. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph Frontier

variable {G : Graph} {O : Edges G} {C S : Shore G}

lemma cut_split (hS : S ⊆ C) :
    G.cut O S = G.cut (G.internal O C) S ∪ G.cut (G.cut O C) S := by
  ext e
  simp only [Graph.mem_cut_iff,internal,mem_filter,mem_union]
  have h₁ (h : (G.ends e).1 ∈ S) := hS h
  have h₂ (h : (G.ends e).2 ∈ S) := hS h
  tauto

lemma cut_split_disjoint (C S : Shore G) :
    Disjoint (G.cut (G.internal O C) S) (G.cut (G.cut O C) S) := by
  apply disjoint_left.mpr
  intro e h h'
  have he := (mem_filter.mp ((G.mem_cut_iff _ _ _).mp h).1).2
  exact ((G.mem_cut_iff _ _ _).mp ((G.mem_cut_iff _ _ _).mp h').1).2 (iff_of_true he.1 he.2)

lemma cut_split_card (hS : S ⊆ C) :
    (G.cut O S).card = (G.cut (G.internal O C) S).card + (G.cut (G.cut O C) S).card := by
  rw [cut_split hS,card_union_of_disjoint (cut_split_disjoint C S)]

lemma internal_cut_complement (C S : Shore G) :
    G.cut (G.internal O C) (C \ S) = G.cut (G.internal O C) S := by
  ext e
  simp only [Graph.mem_cut_iff,Graph.internal,mem_filter,mem_sdiff]
  tauto

lemma complementary_exits (hS : S ⊆ C) :
    (G.cut (G.cut O C) (C \ S)).card + (G.cut (G.cut O C) S).card = (G.cut O C).card := by
  let X := G.cut O C
  have hX : X ⊆ G.cut univ C := G.cut_mono (subset_univ O) C
  rw [exit_cut_filter hX (sdiff_subset.trans Subset.rfl),exit_cut_filter hX hS]
  have he : X.filter (fun e => insideEnd G C e ∈ C \ S) = X.filter (fun e => insideEnd G C e ∉ S) := by
    ext e
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(exit_ends (hX h.1)).1,h.2⟩⟩
  rw [he,add_comm]
  exact card_filter_add_card_filter_not _

lemma inside_state (hO : G.feasible O) (hX : C = univ ∨ (G.cut O C).card = 2) :
    G.statePurchase C (G.cut O C) (G.internal O C) := by
  refine ⟨cut_internal_mono (subset_univ O) Subset.rfl,fun S hS hN => ?_⟩
  have hP : G.proper S := ⟨hN,fun he => hS.not_ge (he.symm ▸ subset_univ _)⟩
  have hT : (C \ S).Nonempty := sdiff_nonempty.mpr hS.not_ge
  have hT' : G.proper (C \ S) := ⟨hT,fun he => by
    obtain ⟨v,hv⟩ := hN
    exact (mem_sdiff.mp (he.symm ▸ mem_univ v)).2 hv⟩
  have h₁ := hO S hP
  have h₂ := hO (C \ S) hT'
  rw [cut_split_card hS.le] at h₁
  rw [cut_split_card (sdiff_subset : C \ S ⊆ C),internal_cut_complement] at h₂
  have hc := complementary_exits (O := O) hS.le
  have hh : (G.cut O C).card ≤ 2 := hX.elim (fun h => by simp [h,cut]) (fun h => h.le)
  unfold virtualCross
  split <;> omega

lemma interior_exits_at_most_one (hO : G.feasible O) (hX : C = univ ∨ (G.cut O C).card = 2)
    (hS : S ⊂ C) (hN : S.Nonempty) (hGood : (G.cut O S).card = 2) :
    (G.cut (G.cut O C) S).card ≤ 1 := by
  have h := (inside_state hO hX).2 S hS hN
  have he := cut_split_card (O := O) hS.le
  omega

@[expose] def goodCluster (G : Graph) (u : Point G) (O : Edges G) (C : Shore G) : Prop :=
  C = univ ∨ ((G.cut O C).card = 2 ∧ G.mass u (G.cut univ C) ≤ 201/100)

lemma comparison_index {d : Guide G} {u : Point G} (hC : C ∈ G.clusters d) (hN : 2 ≤ C.card)
    (hGood : goodCluster G u O C) : G.stateIndex d u C (G.cut O C) := by
  refine ⟨hC,hN,?_⟩
  by_cases hr : C = univ
  · simp [hr,Graph.cut]
  · have h := hGood.resolve_left hr
    simp only [ite_eq_right hr]
    exact ⟨h.2,G.cut_mono (subset_univ O) C,h.1⟩

lemma comparison_can_stop {d : Guide G} {u : Point G} {t : State G}
    (hO : G.feasible O) (hC : goodCluster G u O C) (hS : S ⊂ C) (hSC : S ∈ G.clusters d)
    (hG : goodCluster G u O S) (hCl : t.cluster = S) (hE : t.exits = G.cut O S) :
    G.canStop C (G.cut O C) S t := by
  have hGood := (hG.resolve_left (fun h => hS.not_ge (h ▸ subset_univ C))).1
  refine ⟨hCl,?_,interior_exits_at_most_one hO (hC.imp id And.left) hS (G.cluster_nonempty hSC) hGood⟩
  rw [hE,cut_split hS.le]
  exact union_subset ((filter_subset _ _).trans ((cut_internal_mono (subset_univ O) Subset.rfl).trans subset_union_left))
    ((filter_subset _ _).trans subset_union_right)

end WeightedECSS.Assembly
