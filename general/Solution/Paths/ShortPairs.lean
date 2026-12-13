module

public import Solution.Paths.LongCoverage
public import Solution.Paths.ConsecutivePairs
import Mathlib.Tactic

/-! Identify length-three intervals, disjoint neighboring pairs, and their shared connectors. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def shortLabels (F J Y : Edges G) (r : V G) : Edges G :=
  Y.filter fun e => G.longRight F J r true e - G.longLeft F J r true e = 3

@[expose] def shortStart (F J : Edges G) (r : V G) (e : E G) : ℕ := G.longLeft F J r true e / 2

@[expose] def shortStarts (F J Y : Edges G) (r : V G) : Finset ℕ :=
  (G.shortLabels F J Y r).image (G.shortStart F J r)

@[expose] def pairedStarts (F J Y : Edges G) (r : V G) : Finset ℕ :=
  pairStarts (G.shortStarts F J Y r) 0 (J.card-1)

@[expose] def removedConnectors (F J Y : Edges G) (r : V G) : Edges G :=
  J.filter fun f => ∃ k ∈ G.pairedStarts F J Y r, G.connectorIndex (F ∪ J) r J f = k+2

theorem shortStart_bounds {F J Y : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    (hy : ∀ e ∈ Y, 2 ≤ (G.route (F ∪ J) e ∩ J).card) {e : E G} (he : e ∈ G.shortLabels F J Y r) :
    let k := G.shortStart F J r e
    k+2 ≤ J.card ∧ G.longLeft F J r true e = 2*k+1 ∧ G.longRight F J r true e = 2*k+4 := by
  obtain ⟨heY,hlen⟩ := mem_filter.mp he
  have h := G.expanded_short_bounds hT hO (hy e heY) hlen
  let k := min (G.chainChildRank (F ∪ J) r J (G.ends e).1) (G.chainChildRank (F ∪ J) r J (G.ends e).2)
  change k+2 ≤ J.card ∧ G.longLeft F J r true e = 2*k+1 ∧ G.longRight F J r true e = 2*k+4 at h
  have heq : G.shortStart F J r e = k := by unfold shortStart; rw [h.2.1]; omega
  simpa only [heq] using h

theorem shortStarts_subset_range {F J Y : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    (hy : ∀ e ∈ Y, 2 ≤ (G.route (F ∪ J) e ∩ J).card) : G.shortStarts F J Y r ⊆ range (J.card-1) := by
  intro k hk
  obtain ⟨e,he,rfl⟩ := mem_image.mp hk
  have h := (G.shortStart_bounds hT hO hy he).1
  exact mem_range.mpr (by omega)

theorem shortStarts_card {F J Y : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    (hy : ∀ e ∈ Y, 2 ≤ (G.route (F ∪ J) e ∩ J).card)
    (hmin : minimalIntervals (G.longLeft F J r true) (G.longRight F J r true) Y) :
    (G.shortStarts F J Y r).card = (G.shortLabels F J Y r).card := by
  apply card_image_of_injOn
  intro a ha b hb heq
  apply hmin.lo_injective (mem_filter.mp ha).1 (mem_filter.mp hb).1
  rw [(G.shortStart_bounds hT hO hy ha).2.1,(G.shortStart_bounds hT hO hy hb).2.1,heq]

theorem pairedStarts_valid {F J Y : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    (hy : ∀ e ∈ Y, 2 ≤ (G.route (F ∪ J) e ∩ J).card) :
    let Q := G.pairedStarts F J Y r
    let S := G.shortStarts F J Y r
    Q ⊆ S ∧ Q.image Nat.succ ⊆ S ∧ Disjoint Q (Q.image Nat.succ) := by
  let S := G.shortStarts F J Y r
  let Q := G.pairedStarts F J Y r
  have hS := G.shortStarts_subset_range hT hO hy
  have heq : S ∩ Ico 0 (0+(J.card-1)) = S := by
    simpa only [Nat.zero_add,Nat.Ico_zero_eq_range] using inter_eq_left.mpr hS
  have h := pairStarts_spec S 0 (J.card-1)
  change Q ⊆ S ∩ Ico 0 (0+(J.card-1)) ∧ Q.image Nat.succ ⊆ S ∩ Ico 0 (0+(J.card-1)) ∧ _ at h
  rw [heq] at h
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem pairedStarts_unique {F J Y : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    (hy : ∀ e ∈ Y, 2 ≤ (G.route (F ∪ J) e ∩ J).card) {a b k : ℕ}
    (ha : a ∈ G.pairedStarts F J Y r) (hb : b ∈ G.pairedStarts F J Y r)
    (h₁ : k = a ∨ k = a+1) (h₂ : k = b ∨ k = b+1) : a = b := by
  let Q := G.pairedStarts F J Y r
  have hd := (G.pairedStarts_valid hT hO hy).2.2
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · omega
  · have hc : k ∈ Q.image Nat.succ := mem_image.mpr ⟨b,hb,h₂.symm⟩
    exact (disjoint_left.mp hd (h₁.symm ▸ ha) hc).elim
  · have hc : k ∈ Q.image Nat.succ := mem_image.mpr ⟨a,ha,h₁.symm⟩
    exact (disjoint_left.mp hd (h₂.symm ▸ hb) hc).elim
  · omega

theorem removedConnectors_card {F J Y : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    (hy : ∀ e ∈ Y, 2 ≤ (G.route (F ∪ J) e ∩ J).card) :
    (G.removedConnectors F J Y r).card = (G.pairedStarts F J Y r).card := by
  let Q := G.pairedStarts F J Y r
  let R := G.removedConnectors F J Y r
  let idx := G.connectorIndex (F ∪ J) r J
  have hidx : R.image idx = Q.image (·+2) := by
    ext k
    constructor
    · intro hk
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hk
      obtain ⟨a,ha,h⟩ := (mem_filter.mp hf).2
      exact mem_image.mpr ⟨a,ha,h.symm⟩
    · intro hk
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
      have hA := G.shortStarts_subset_range hT hO hy ((G.pairedStarts_valid hT hO hy).1 ha)
      have hrange : a+2 ∈ Icc 1 J.card := mem_Icc.mpr ⟨by omega,by have := mem_range.mp hA; omega⟩
      have h : a+2 ∈ J.image idx := (G.connectorIndex_range hT.1 hO subset_union_right).symm ▸ hrange
      obtain ⟨f,hf,heq⟩ := mem_image.mp h
      exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,a,ha,heq⟩,heq⟩
  have hinj := (G.connectorIndex_injective hO hT.1 subset_union_right).mono
    (show (↑R : Set (E G)) ⊆ ↑J from filter_subset _ _)
  have hadd : Function.Injective (fun a : ℕ => a+2) := by intro a b h; change a+2=b+2 at h; omega
  have hcard := congrArg Finset.card hidx
  change (R.image (G.connectorIndex (F ∪ J) r J)).card = (Q.image (·+2)).card at hcard
  rw [card_image_of_injOn hinj,card_image_of_injective _ hadd] at hcard
  exact hcard

theorem short_pair_routes {F J Y : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    (hd : Disjoint F J) (hy : ∀ e ∈ Y, 2 ≤ (G.route (F ∪ J) e ∩ J).card)
    (ht : ∀ e ∈ Y, G.localTerminals F e)
    {f : E G} (hf : f ∈ J) {k : ℕ} (hk : k ∈ G.pairedStarts F J Y r)
    (hidx : G.connectorIndex (F ∪ J) r J f = k+2) :
    ∃ a ∈ G.shortLabels F J Y r, ∃ b ∈ G.shortLabels F J Y r,
      G.shortStart F J r a = k ∧ G.shortStart F J r b = k+1 ∧ a ≠ b ∧
      G.route (F ∪ J) a ∩ G.route (F ∪ J) b = {f} := by
  have hQ := G.pairedStarts_valid hT hO hy
  obtain ⟨a,ha,ha'⟩ := mem_image.mp (hQ.1 hk)
  obtain ⟨b,hb,hb'⟩ := mem_image.mp (hQ.2.1 (mem_image_of_mem Nat.succ hk))
  have hAb := (G.shortStart_bounds hT hO hy ha).2
  have hBb := (G.shortStart_bounds hT hO hy hb).2
  rw [ha'] at hAb
  rw [hb'] at hBb
  have hab : a ≠ b := by intro h; subst b; omega
  refine ⟨a,ha,b,hb,ha',hb',hab,?_⟩
  have hpositions {g : E G} (hg : g ∈ F ∪ J) :
      g ∈ G.route (F ∪ J) a ∩ G.route (F ∪ J) b ↔ G.expandedPosition F J r g = 2*k+4 := by
    rw [mem_inter,G.expandedPosition_path_iff hT hO hd (ht a (mem_filter.mp ha).1) hg,
      G.expandedPosition_path_iff hT hO hd (ht b (mem_filter.mp hb).1) hg]
    change (G.expandedPosition F J r g ∈ Ioc (G.longLeft F J r true a) (G.longRight F J r true a) ∧
      G.expandedPosition F J r g ∈ Ioc (G.longLeft F J r true b) (G.longRight F J r true b)) ↔ _
    rw [hAb.1,hAb.2,hBb.1,hBb.2,mem_Ioc,mem_Ioc]
    omega
  ext g
  constructor
  · intro hg
    have hgT := G.path_subset _ _ _ (mem_inter.mp hg).1
    have hp := (hpositions hgT).mp hg
    have hgJ : g ∈ J := by
      by_contra hn
      rw [expandedPosition,ite_eq_right hn] at hp
      omega
    have heq : G.connectorIndex (F ∪ J) r J g = G.connectorIndex (F ∪ J) r J f := by
      rw [expandedPosition,ite_eq_left hgJ] at hp
      omega
    exact mem_singleton.mpr (G.connectorIndex_injective hO hT.1 subset_union_right hgJ hf heq)
  · intro hg
    obtain rfl := mem_singleton.mp hg
    apply (hpositions (mem_union_right F hf)).mpr
    rw [expandedPosition,ite_eq_left hf,hidx]
    omega

end WeightedECSS.Graph
