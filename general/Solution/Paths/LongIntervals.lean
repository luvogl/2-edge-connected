module

public import Solution.Paths.ExpandedChain
public import Solution.Paths.IntervalSavings
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
public import Solution.Machines.MaskCover
import Mathlib.Tactic

/-! Read ordinary and expanded intervals from the two endpoints of a long label. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def intervalMask (w : ℕ) {m : ℕ} (lo hi : Fin m → ℕ) (e : Fin m) : Finset (Fin w) :=
  univ.filter fun p => p.val ∈ interval lo hi e

theorem minimalMaskCover_interval {m w : ℕ} (lo hi : Fin m → ℕ)
    (hwidth : ∀ e, hi e < w) (X : Finset (Fin m)) :
    minimalMaskCover (intervalMask w lo hi) X = (List.finRange m).foldl (intervalPrune lo hi) X := by
  have step (Y : Finset (Fin m)) (e : Fin m) :
      pruneMask (intervalMask w lo hi) Y e = intervalPrune lo hi Y e := by
    have heq : intervalMask w lo hi e ⊆ (Y.erase e).biUnion (intervalMask w lo hi) ↔
        interval lo hi e ⊆ intervalUnion lo hi (Y.erase e) := by
      constructor
      · intro h p hp
        let q : Fin w := ⟨p,((mem_Ioc.mp hp).2).trans_lt (hwidth e)⟩
        have hq : q ∈ intervalMask w lo hi e := mem_filter.mpr ⟨mem_univ _,hp⟩
        obtain ⟨f,hf,hq'⟩ := mem_biUnion.mp (h hq)
        exact mem_biUnion.mpr ⟨f,hf,(mem_filter.mp hq').2⟩
      · intro h p hp
        obtain ⟨f,hf,hp'⟩ := mem_biUnion.mp (h (mem_filter.mp hp).2)
        exact mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨mem_univ _,hp'⟩⟩
    simp only [pruneMask,intervalPrune,heq]
  rw [minimalMaskCover,show pruneMask (intervalMask w lo hi) = intervalPrune lo hi from funext fun Y => funext (step Y)]

namespace Graph

variable (G : Graph)

@[expose] def longLeft (F J : Edges G) (r : V G) (expanded : Bool) (e : E G) : ℕ :=
  let u := (G.ends e).1
  let v := (G.ends e).2
  if expanded then min (G.expandedEndpoint F J r u v) (G.expandedEndpoint F J r v u)
  else min (G.chainRank (F ∪ J) r u) (G.chainRank (F ∪ J) r v)

@[expose] def longRight (F J : Edges G) (r : V G) (expanded : Bool) (e : E G) : ℕ :=
  let u := (G.ends e).1
  let v := (G.ends e).2
  if expanded then max (G.expandedEndpoint F J r u v) (G.expandedEndpoint F J r v u)
  else max (G.chainRank (F ∪ J) r u) (G.chainRank (F ∪ J) r v)

@[expose] def longPosition (F J : Edges G) (r : V G) (expanded : Bool) (f : E G) : ℕ :=
  if expanded then G.expandedPosition F J r f else G.chainPosition (F ∪ J) r f

@[expose] def longWidth (G : Graph) : ℕ := 2*G.m+2

theorem chainRank_le_edgeCount (T : Edges G) (r v : V G) : G.chainRank T r v ≤ G.m := by
  exact (card_le_card (G.path_subset _ _ _)).trans (by simpa using card_le_univ T)

theorem chainChildRank_le_connectorCount (T J : Edges G) (r v : V G) : G.chainChildRank T r J v ≤ J.card :=
  card_le_card inter_subset_right

theorem expandedEndpoint_bounds (F J : Edges G) (r u v : V G) :
    2 * G.chainChildRank (F ∪ J) r J u ≤ G.expandedEndpoint F J r u v ∧
    G.expandedEndpoint F J r u v ≤ 2 * G.chainChildRank (F ∪ J) r J u + 1 := by
  let a := G.chainChildRank (F ∪ J) r J u
  let b := G.chainChildRank (F ∪ J) r J v
  let bit := if (if G.degree F u = 0 then a < b else G.terminalRight F J r u) then (1:ℕ) else 0
  have aux (P : Prop) [Decidable P] : (if P then (1:ℕ) else 0) ≤ 1 := by by_cases h : P <;> simp [h]
  have h : bit ≤ 1 := aux _
  change 2*a ≤ 2*a+bit ∧ 2*a+bit ≤ 2*a+1
  omega

theorem expandedEndpoint_le (F J : Edges G) (r u v : V G) : G.expandedEndpoint F J r u v ≤ 2*J.card+1 := by
  have h := G.chainChildRank_le_connectorCount (F ∪ J) J r u
  have hb := (G.expandedEndpoint_bounds F J r u v).2
  omega

theorem longRight_lt_width (F J : Edges G) (r : V G) (expanded : Bool) (e : E G) :
    G.longRight F J r expanded e < G.longWidth := by
  cases expanded
  · have h₁ := G.chainRank_le_edgeCount (F ∪ J) r (G.ends e).1
    have h₂ := G.chainRank_le_edgeCount (F ∪ J) r (G.ends e).2
    simp only [longRight,Bool.false_eq_true,ite_false,longWidth,max_lt_iff]
    omega
  · have h₁ := G.expandedEndpoint_le F J r (G.ends e).1 (G.ends e).2
    have h₂ := G.expandedEndpoint_le F J r (G.ends e).2 (G.ends e).1
    have hJ : J.card ≤ G.m := by simpa using card_le_univ J
    simp only [longRight,ite_true,longWidth,max_lt_iff]
    omega

theorem route_iff_longPosition {F J : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    (hd : Disjoint F J) (expanded : Bool) {e f : E G} (he : expanded = true → G.localTerminals F e)
    (hf : f ∈ F ∪ J) : f ∈ G.route (F ∪ J) e ↔
      G.longPosition F J r expanded f ∈ interval (G.longLeft F J r expanded) (G.longRight F J r expanded) e := by
  cases expanded
  · simp only [route,interval,longLeft,longRight,longPosition,Bool.false_eq_true,ite_false,hO.path_iff,hf,true_and,mem_Ioc]
  · exact G.expandedPosition_path_iff hT hO hd (he rfl) hf

theorem longPosition_injOn_connectors {F J : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    (expanded : Bool) : Set.InjOn (G.longPosition F J r expanded) (↑J : Set (E G)) := by
  intro a ha b hb heq
  cases expanded
  · exact hO.position_injective G hT.1 (mem_union_right F ha) (mem_union_right F hb) heq
  · have h : 2 * G.connectorIndex (F ∪ J) r J a = 2 * G.connectorIndex (F ∪ J) r J b := by
      simpa only [longPosition,ite_true,expandedPosition,ite_eq_left (show a ∈ J from ha),
        ite_eq_left (show b ∈ J from hb)] using heq
    exact G.connectorIndex_injective hO hT.1 subset_union_right ha hb (by omega)

theorem connectorCount {F J : Edges G} (hT : G.tree (F ∪ J)) (hd : Disjoint F J) (hn : 0 < G.n) :
    J.card = (G.components F).card - 1 := by
  have hF := G.forest_card F (G.forest_mono hT.1 subset_union_left)
  have hcard := G.tree_card hT hn
  rw [card_union_of_disjoint hd] at hcard
  omega

theorem graph_size_of_components {F : Edges G} (h : 1 ≤ (G.components F).card) : 0 < G.n := by
  obtain ⟨C,hC⟩ := card_pos.mp h
  obtain ⟨v,_⟩ := (G.mem_components_iff _ _).mp hC
  exact v.pos

theorem long_child_span {F J : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    {e : E G} (he : 2 ≤ (G.route (F ∪ J) e ∩ J).card) :
    let a := G.chainChildRank (F ∪ J) r J (G.ends e).1
    let b := G.chainChildRank (F ∪ J) r J (G.ends e).2
    min a b + 2 ≤ max a b := by
  let T := F ∪ J
  let u := (G.ends e).1
  let v := (G.ends e).2
  let a := G.chainChildRank T r J u
  let b := G.chainChildRank T r J v
  have hmaps : (↑(G.route T e ∩ J) : Set (E G)).MapsTo (G.connectorIndex T r J) (↑(Ioc (min a b) (max a b)) : Set ℕ) := by
    intro f hf
    obtain ⟨hf',hfJ⟩ := mem_inter.mp hf
    exact (G.connectorIndex_path_iff hO subset_union_right hfJ u v).mp hf'
  have h := card_le_card_of_injOn (G.connectorIndex T r J) hmaps
    ((G.connectorIndex_injective hO hT.1 subset_union_right).mono (by intro f hf; exact (mem_inter.mp hf).2))
  rw [Nat.card_Ioc] at h
  change 2 ≤ (G.route T e ∩ J).card at he
  change min a b + 2 ≤ max a b
  omega

theorem expanded_length_ge_three {F J : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    {e : E G} (he : 2 ≤ (G.route (F ∪ J) e ∩ J).card) :
    3 ≤ G.longRight F J r true e - G.longLeft F J r true e := by
  let T := F ∪ J
  let u := (G.ends e).1
  let v := (G.ends e).2
  let a := G.chainChildRank T r J u
  let b := G.chainChildRank T r J v
  let U := G.expandedEndpoint F J r u v
  let W := G.expandedEndpoint F J r v u
  have h := G.long_child_span hT hO he
  change min a b + 2 ≤ max a b at h
  have hl : 2*a ≤ U ∧ U ≤ 2*a+1 := G.expandedEndpoint_bounds F J r u v
  have hr : 2*b ≤ W ∧ W ≤ 2*b+1 := G.expandedEndpoint_bounds F J r v u
  change 3 ≤ max U W - min U W
  omega

theorem expanded_short_bounds {F J : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    {e : E G} (he : 2 ≤ (G.route (F ∪ J) e ∩ J).card)
    (hs : G.longRight F J r true e - G.longLeft F J r true e = 3) :
    let k := min (G.chainChildRank (F ∪ J) r J (G.ends e).1) (G.chainChildRank (F ∪ J) r J (G.ends e).2)
    k+2 ≤ J.card ∧ G.longLeft F J r true e = 2*k+1 ∧ G.longRight F J r true e = 2*k+4 := by
  let T := F ∪ J
  let u := (G.ends e).1
  let v := (G.ends e).2
  let a := G.chainChildRank T r J u
  let b := G.chainChildRank T r J v
  let U := G.expandedEndpoint F J r u v
  let W := G.expandedEndpoint F J r v u
  have h := G.long_child_span hT hO he
  change min a b + 2 ≤ max a b at h
  have hl : 2*a ≤ U ∧ U ≤ 2*a+1 := G.expandedEndpoint_bounds F J r u v
  have hr : 2*b ≤ W ∧ W ≤ 2*b+1 := G.expandedEndpoint_bounds F J r v u
  have ha := G.chainChildRank_le_connectorCount T J r u
  have hb := G.chainChildRank_le_connectorCount T J r v
  change a ≤ J.card at ha
  change b ≤ J.card at hb
  change max U W - min U W = 3 at hs
  change min a b+2 ≤ J.card ∧ min U W = 2*min a b+1 ∧ max U W = 2*min a b+4
  omega

end Graph
end WeightedECSS
