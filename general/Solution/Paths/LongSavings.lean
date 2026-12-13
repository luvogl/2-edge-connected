module

public import Solution.Paths.ShortPairs
import Solution.Graph.Connectivity
import Solution.Graph.RouteCycles
import Solution.Graph.RobustConnectivity
import Solution.Paths.ConsecutivePairs
import Solution.Paths.PruneConditions
import Mathlib.Tactic

/-! Simultaneously delete the connectors shared by the chosen interval pairs. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def savingLongPurchase (F J X : Edges G) (r : V G) : Edges G :=
  let Y := G.retainedLongLabels F J X r true
  (J \ G.removedConnectors F J Y r) ∪ Y

private theorem shared_connector_depth {F J Y : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    (hd : Disjoint F J) (ht : ∀ e ∈ Y, G.localTerminals F e)
    (hmin : minimalIntervals (G.longLeft F J r true) (G.longRight F J r true) Y)
    {f a b e : E G} (hf : f ∈ J) (ha : a ∈ Y) (hb : b ∈ Y) (he : e ∈ Y) (hab : a ≠ b)
    (hfa : f ∈ G.route (F ∪ J) a) (hfb : f ∈ G.route (F ∪ J) b) (hfe : f ∈ G.route (F ∪ J) e) : e = a ∨ e = b := by
  let p := G.longPosition F J r true f
  let L := G.longLeft F J r true
  let U := G.longRight F J r true
  let Z := Y.filter fun e => p ∈ interval L U e
  have hz x (hx : x ∈ Y) (hx' : f ∈ G.route (F ∪ J) x) : x ∈ Z :=
    mem_filter.mpr ⟨hx,(G.route_iff_longPosition hT hO hd true (fun _ => ht x hx) (mem_union_right F hf)).mp hx'⟩
  have heq : ({a,b} : Edges G) = Z := eq_of_subset_of_card_le
    (insert_subset (hz a ha hfa) (singleton_subset_iff.mpr (hz b hb hfb))) (by
      rw [card_pair hab]
      exact hmin.depth p)
  exact (mem_insert.mp (heq.symm ▸ hz e he hfe)).imp_right mem_singleton.mp

private theorem saving_routes_protected {F J Y : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    (hd : Disjoint F J) (hy : ∀ e ∈ Y, 2 ≤ (G.route (F ∪ J) e ∩ J).card)
    (ht : ∀ e ∈ Y, G.localTerminals F e)
    (hmin : minimalIntervals (G.longLeft F J r true) (G.longRight F J r true) Y) :
    let R := G.removedConnectors F J Y r
    let H := F ∪ ((J \ R) ∪ Y)
    (∀ e ∈ Y, ∀ f ∈ G.routeCycle (F ∪ J) e, G.protectedLabel H f) ∧
      ∀ f ∈ R, G.protectedLabel H f := by
  let T := F ∪ J
  let R := G.removedConnectors F J Y r
  let H := F ∪ ((J \ R) ∪ Y)
  let Q := G.pairedStarts F J Y r
  let idx := G.connectorIndex T r J
  have hcycle {e g : E G} (he : e ∈ Y) (hg : g ∈ G.routeCycle T e) (hnot : g ∉ R) : g ∈ H := by
    rcases mem_insert.mp hg with rfl | hg
    · exact mem_union_right F (mem_union_right _ he)
    rcases mem_union.mp (G.path_subset _ _ _ hg) with hgF | hgJ
    · exact mem_union_left _ hgF
    · exact mem_union_right F (mem_union_left Y (mem_sdiff.mpr ⟨hgJ,hnot⟩))
  have hpaired {f : E G} (hf : f ∈ R) : ∃ a ∈ Y, ∃ b ∈ Y,
      a ≠ b ∧ G.route T a ∩ G.route T b = {f} ∧
      (∀ g ∈ G.routeCycle T a ∪ G.routeCycle T b, G.protectedLabel H g) := by
    obtain ⟨hfJ,k,hk,hfidx⟩ := mem_filter.mp hf
    obtain ⟨a,ha,b,hb,ha',hb',hab,hpair⟩ := G.short_pair_routes hT hO hd hy ht hfJ hk hfidx
    have haY := (mem_filter.mp ha).1
    have hbY := (mem_filter.mp hb).1
    have hno {e g : E G} (he : e ∈ Y) (hg : g ∈ G.routeCycle T e) (hE : e = a ∨ e = b) (hne : g ≠ f) : g ∉ R := by
      intro hgR
      obtain ⟨hgJ,j,hj,hgidx⟩ := mem_filter.mp hgR
      have hgP := (mem_insert.mp hg).resolve_left (fun h => G.long_not_tree hT (hy e he) (h ▸ mem_union_right F hgJ))
      obtain ⟨c,hc,d,hd',hc',hd'',hcd,hpair'⟩ := G.short_pair_routes hT hO hd hy ht hgJ hj hgidx
      have hgd : g ∈ G.route T c ∩ G.route T d := hpair'.symm ▸ mem_singleton_self g
      have heq := G.shared_connector_depth hT hO hd ht hmin hgJ (mem_filter.mp hc).1 (mem_filter.mp hd').1 he hcd
        (mem_inter.mp hgd).1 (mem_inter.mp hgd).2 hgP
      have he₁ : G.shortStart F J r e = k ∨ G.shortStart F J r e = k+1 := by
        rcases hE with rfl | rfl
        · exact Or.inl ha'
        · exact Or.inr hb'
      have he₂ : G.shortStart F J r e = j ∨ G.shortStart F J r e = j+1 := by
        rcases heq with rfl | rfl
        · exact Or.inl hc'
        · exact Or.inr hd''
      have hjk := G.pairedStarts_unique hT hO hy hk hj he₁ he₂
      have hid : idx g = idx f := by change idx f = k+2 at hfidx; change idx g = j+2 at hgidx; omega
      exact hne (G.connectorIndex_injective hO hT.1 subset_union_right hgJ hfJ hid)
    have hsub : (G.routeCycle T a ∪ G.routeCycle T b).erase f ⊆ H := by
      intro g hg
      obtain ⟨hgno,hg⟩ := mem_erase.mp hg
      rcases mem_union.mp hg with hg | hg
      · exact hcycle haY hg (hno haY hg (Or.inl rfl) hgno)
      · exact hcycle hbY hg (hno hbY hg (Or.inr rfl) hgno)
    exact ⟨a,haY,b,hbY,hab,hpair,fun g hg => G.robust_mono hsub
      (G.routeCycles_joined_protected hT (G.long_not_tree hT (hy a haY)) (G.long_not_tree hT (hy b hbY)) hab hpair g hg)⟩
  constructor
  · intro e he g hg
    by_cases h : ∃ f ∈ R, f ∈ G.route T e
    · obtain ⟨f,hf,hfe⟩ := h
      obtain ⟨a,ha,b,hb,hab,heq,h⟩ := hpaired hf
      have hf' : f ∈ G.route T a ∩ G.route T b := heq.symm ▸ mem_singleton_self f
      have hfJ := (mem_filter.mp hf).1
      rcases G.shared_connector_depth hT hO hd ht hmin hfJ ha hb he hab (mem_inter.mp hf').1 (mem_inter.mp hf').2 hfe with rfl | rfl
      · exact h g (mem_union_left _ hg)
      · exact h g (mem_union_right _ hg)
    · have hsub : G.routeCycle T e ⊆ H := by
        intro f hf
        apply hcycle he hf
        intro hfR
        rcases mem_insert.mp hf with rfl | hf
        · exact G.long_not_tree hT (hy f he) (mem_union_right F (mem_filter.mp hfR).1)
        · exact h ⟨f,hfR,hf⟩
      exact G.robust_mono hsub (G.routeCycle_protected hT (G.long_not_tree hT (hy e he)) hg)
  · intro f hf
    obtain ⟨a,_,b,_,_,heq,h⟩ := hpaired hf
    have hf' : f ∈ G.route T a ∩ G.route T b := heq.symm ▸ mem_singleton_self f
    exact h f (mem_union_left _ (mem_insert_of_mem (mem_inter.mp hf').1))

private theorem saving_card {F J Y : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    (hd : Disjoint F J) (hy : ∀ e ∈ Y, 2 ≤ (G.route (F ∪ J) e ∩ J).card)
    (hmin : minimalIntervals (G.longLeft F J r true) (G.longRight F J r true) Y) (hcard : Y.card ≤ J.card) :
    let n := (G.components F).card
    let H := (J \ G.removedConnectors F J Y r) ∪ Y
    (H.card : ℝ) ≤ (n : ℝ) - 1 + 9*n/10 + 8 := by
  let n := (G.components F).card
  let R := G.removedConnectors F J Y r
  let g := (G.shortLabels F J Y r).card
  let h := Y.card
  let q := R.card
  let lo := G.longLeft F J r true
  let hi := G.longRight F J r true
  have hJ : J.card = n-1 := G.connectorCount hT hd r.pos
  have hn : 1 ≤ n := card_pos.mpr ⟨G.component F r,(G.mem_components_iff _ _).mpr ⟨r,rfl⟩⟩
  have hSmall := pairStarts_card (G.shortStarts F J Y r) (J.card-1) (G.shortStarts_subset_range hT hO hy)
  have hq : q = (G.pairedStarts F J Y r).card := G.removedConnectors_card hT hO hy
  have hshort := G.shortStarts_card hT hO hy hmin
  change (G.shortStarts F J Y r).card = g at hshort
  change 2*(G.shortStarts F J Y r).card ≤ 2*(G.pairedStarts F J Y r).card+(J.card-1)+1 at hSmall
  rw [hshort,← hq] at hSmall
  have hg (e : E G) (he : e ∈ Y) : 3 ≤ hi e-lo e := G.expanded_length_ge_three hT hO (hy e he)
  have hend (e : E G) (_he : e ∈ Y) : hi e ≤ 2*n-1 := by
    have h₁ := G.expandedEndpoint_le F J r (G.ends e).1 (G.ends e).2
    have h₂ := G.expandedEndpoint_le F J r (G.ends e).2 (G.ends e).1
    change max _ _ ≤ _
    omega
  have hLong := hmin.long_count n (by omega) hg hend
  have hsplit : (Y.filter fun e => 3 < hi e-lo e).card + g = h := by
    have heq : G.shortLabels F J Y r = Y.filter (fun e => ¬ 3 < hi e-lo e) := by
      ext e
      simp only [shortLabels,mem_filter]
      change (e ∈ Y ∧ hi e-lo e = 3) ↔ e ∈ Y ∧ ¬ 3 < hi e-lo e
      exact ⟨fun h => ⟨h.1,by omega⟩,fun h => ⟨h.1,by have := hg e h.1; omega⟩⟩
    simp only [g,h,heq,Finset.card_filter_add_card_filter_not]
  have hnet : h - g ≤ 4*(n-h)+8 := by
    change (Y.filter fun e => 3 < hi e-lo e).card ≤ 4*(n-h)+8 at hLong
    omega
  have hR : R ⊆ J := filter_subset _ _
  have hCost : ((J \ R) ∪ Y).card ≤ J.card - q + h := by
    have hc := card_union_le (J \ R) Y
    rwa [card_sdiff_of_subset hR] at hc
  have hqJ : q ≤ J.card := card_le_card hR
  have hh : h ≤ n := by omega
  have hnet' : (h : ℝ) ≤ g + 4*((n : ℝ)-h)+8 := by
    have haz : h ≤ g + 4*(n-h)+8 := by omega
    exact_mod_cast haz
  have hq' : 2*(g : ℝ) ≤ 2*q+n := by
    have haz : 2*g ≤ 2*q+n := by omega
    exact_mod_cast haz
  change (((J \ R) ∪ Y).card : ℝ) ≤ (n : ℝ) - 1 + 9*n/10 + 8
  have hcost' : (((J \ R) ∪ Y).card : ℝ) ≤ (n : ℝ)-1-(q : ℝ)+(h : ℝ) := by
    have hk : J.card+1 = n := by omega
    calc
      _ ≤ ((J.card-q+h : ℕ) : ℝ) := by exact_mod_cast hCost
      _ = _ := by
        have hk' : (J.card : ℝ)+1 = n := by exact_mod_cast hk
        push_cast [Nat.cast_sub hqJ]
        linarith
  by_cases hsmall : (h : ℝ) ≤ 9*n/10
  · linarith [show (0:ℝ) ≤ q by positivity]
  · linarith

theorem saving_long_bound {F J X : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    (hd : Disjoint F J) (hx : ∀ e ∈ X, 2 ≤ (G.route (F ∪ J) e ∩ J).card)
    (ht : ∀ e ∈ X, G.localTerminals F e) :
    let n := (G.components F).card
    let H := G.savingLongPurchase F J X r
    H ⊆ J ∪ X ∧ (∀ v w, G.joined (F ∪ H) v w) ∧
      (H.card : ℝ) ≤ (n : ℝ) - 1 + 9*n/10 + 8 ∧
      ∀ e ∈ X ∪ (J \ H), G.protectedLabel (F ∪ H) e := by
  let Y := G.retainedLongLabels F J X r true
  let R := G.removedConnectors F J Y r
  let H := G.savingLongPurchase F J X r
  have hs := G.retainedLongLabels_spec F J X r true
  have hy : ∀ e ∈ Y, 2 ≤ (G.route (F ∪ J) e ∩ J).card := fun e he => hx e (hs.1 he)
  have hp := G.saving_routes_protected hT hO hd hy (fun e he => ht e (hs.1 he)) hs.2.2
  have hsub : (J \ R) ⊆ H := subset_union_left
  have hcost := G.saving_card hT hO hd hy hs.2.2 (G.retainedLongLabels_card hT hO hd true hx (fun _ => ht))
  refine ⟨union_subset_union sdiff_subset hs.1,?_,hcost,?_⟩
  · intro v w S hsep
    obtain ⟨f,hf⟩ := hT.2 v w S hsep
    obtain ⟨hf,hcross⟩ := (G.mem_cut_iff _ _ _).mp hf
    by_cases h : f ∈ R
    · have hcut : f ∈ G.cut univ S := (G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,hcross⟩
      have h₂ : 2 ≤ (G.cut (F ∪ H) S).card := G.cut_card_of_protected (hp.2 f h) hcut
      change (G.cut (F ∪ H) S).Nonempty
      exact card_pos.mp (by omega)
    · have hf' : f ∈ F ∪ H := (mem_union.mp hf).elim (fun h => mem_union_left H h)
        (fun h' => mem_union_right F (hsub (mem_sdiff.mpr ⟨h',h⟩)))
      exact ⟨f,(G.mem_cut_iff _ _ _).mpr ⟨hf',hcross⟩⟩
  · intro e he
    rcases mem_union.mp he with he | he
    · apply G.protected_of_route_covered hT
      intro f hf
      obtain ⟨a,ha,hf'⟩ := G.retainedLongLabels_cover hT hO hd true (fun _ => ht) he hf
      exact hp.1 a ha f (mem_insert_of_mem hf')
    · have heR : e ∈ R := by
        by_contra hn
        exact (mem_sdiff.mp he).2 (hsub (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,hn⟩))
      exact hp.2 e heR

end WeightedECSS.Graph
