module

public import Solution.Graph.PathOrder
import Solution.Graph.Connectivity
import Solution.Graph.CutSums
import Solution.Graph.ForestPaths
import Solution.Graph.PathComponents
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! Order a spanning path from either endpoint and count its selected connectors. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def chainRank (T : Edges G) (r u : V G) : ℕ := (G.path T r u).card

@[expose] def chainPosition (T : Edges G) (r : V G) (f : E G) : ℕ :=
  max (G.chainRank T r (G.ends f).1) (G.chainRank T r (G.ends f).2)

structure ChainOrder (T : Edges G) (r : V G) : Prop where
  injective : Function.Injective (G.chainRank T r)
  step : ∀ f ∈ T, min (G.chainRank T r (G.ends f).1) (G.chainRank T r (G.ends f).2) + 1 = G.chainPosition T r f
  path_iff : ∀ u v f, f ∈ G.path T u v ↔ f ∈ T ∧
    min (G.chainRank T r u) (G.chainRank T r v) < G.chainPosition T r f ∧
    G.chainPosition T r f ≤ max (G.chainRank T r u) (G.chainRank T r v)

theorem ChainOrder.position_injective {T : Edges G} {r : V G} (h : G.ChainOrder T r)
    (hT : G.forest T) : Set.InjOn (G.chainPosition T r) (↑T : Set (E G)) := by
  intro a ha b hb heq
  have ha' := h.step a ha
  have hb' := h.step b hb
  have hmin : min (G.chainRank T r (G.ends a).1) (G.chainRank T r (G.ends a).2) =
      min (G.chainRank T r (G.ends b).1) (G.chainRank T r (G.ends b).2) := by omega
  have hr : b ∈ G.path T (G.ends a).1 (G.ends a).2 := (h.path_iff _ _ _).mpr ⟨hb,by omega,heq.symm.le⟩
  rw [G.path_of_edge hT ha] at hr
  exact (mem_singleton.mp hr).symm

theorem chain_has_endpoint {T : Edges G} (hT : G.tree T) (hp : G.paths T) (hn : 0 < G.n) :
    ∃ r : V G, G.degree T r ≤ 1 := by
  rcases T.eq_empty_or_nonempty with h | h
  · exact ⟨⟨0,hn⟩,by simp [h,degree,cut]⟩
  have heq (r : V G) : G.component T r = univ := eq_univ_of_forall (fun u => (G.mem_component_iff _ _ _).mpr (hT.2 r u))
  have hC : univ ∈ G.components T := (G.mem_components_iff _ _).mpr ⟨⟨0,hn⟩,heq _⟩
  have hCeq : G.componentEdges T univ = T := by ext f; simp [G.mem_componentEdges]
  obtain ⟨r,_,_,_,_,hr,_,_⟩ := G.component_is_path hp hC (hCeq.symm ▸ h)
  exact ⟨r,hr.le⟩

theorem chain_order {T : Edges G} (hT : G.tree T) (hp : G.paths T) (r : V G) (hr : G.degree T r ≤ 1) :
    G.ChainOrder T r := by
  rcases T.eq_empty_or_nonempty with h | h
  · refine ⟨?_,?_,?_⟩
    · intro u v _
      exact (mem_singleton.mp (((G.joined_iff _ _ _).mp (hT.2 u v) {u} (by simp [h,cut])).mp (mem_singleton_self u))).symm
    · simp [h]
    · simp [h,Graph.path]
  have heq : G.component T r = univ := eq_univ_of_forall (fun u => (G.mem_component_iff _ _ _).mpr (hT.2 r u))
  have hC : univ ∈ G.components T := (G.mem_components_iff _ _).mpr ⟨r,heq⟩
  have hCeq : G.componentEdges T univ = T := by ext f; simp [G.mem_componentEdges]
  have hrpos : 0 < G.degree T r := by
    obtain ⟨e,he⟩ := h
    have hne := G.forest_ends_ne hT.1 he
    have hex : ∃ v : V G, v ≠ r := by
      by_cases h : (G.ends e).1 = r
      · exact ⟨(G.ends e).2,fun hh => hne (h.trans hh.symm)⟩
      · exact ⟨(G.ends e).1,h⟩
    obtain ⟨v,hv⟩ := hex
    exact card_pos.mpr (hT.2 r v {r} ⟨mem_singleton_self _,fun h => hv (mem_singleton.mp h)⟩)
  obtain ⟨o,_,ho⟩ := G.component_order_at_endpoint hp hC (hCeq.symm ▸ h) (mem_univ r)
    (by omega : G.degree T r = 1)
  have hrank : o.rank = G.chainRank T r := ho
  refine ⟨fun u v he => o.rank_injective (mem_univ u) (mem_univ v) (hrank.symm ▸ he),?_,?_⟩
  · intro f hf
    simpa only [hrank,chainPosition] using o.edge_step f (hCeq.symm ▸ hf)
  · intro u v f
    simpa only [hrank,chainPosition,hCeq] using o.mem_path_unordered G (mem_univ u) (mem_univ v) f

@[expose] def chainPrefix (T : Edges G) (r : V G) (J : Edges G) (k : ℕ) : Edges G :=
  J.filter fun f => G.chainPosition T r f ≤ k

@[expose] def chainChildRank (T : Edges G) (r : V G) (J : Edges G) (v : V G) : ℕ :=
  (G.path T r v ∩ J).card

@[expose] def connectorIndex (T : Edges G) (r : V G) (J : Edges G) (f : E G) : ℕ :=
  (G.chainPrefix T r J (G.chainPosition T r f)).card

theorem chainChildRank_eq_prefix {T J : Edges G} {r : V G} (hO : G.ChainOrder T r) (hJ : J ⊆ T)
    (v : V G) : G.chainChildRank T r J v = (G.chainPrefix T r J (G.chainRank T r v)).card := by
  have hr : G.chainRank T r r = 0 := by simp [chainRank, G.path_self]
  have heq : G.path T r v ∩ J = G.chainPrefix T r J (G.chainRank T r v) := by
    ext f
    rw [mem_inter,chainPrefix,mem_filter,hO.path_iff,hr,Nat.zero_min,Nat.zero_max]
    refine ⟨fun h => ⟨h.2,h.1.2.2⟩,fun h => ⟨⟨hJ h.1,?_,h.2⟩,h.1⟩⟩
    have hp := hO.step f (hJ h.1)
    omega
  rw [chainChildRank,heq]

private theorem chainPrefix_subset (T : Edges G) (r : V G) (J : Edges G) {l k : ℕ} (h : l ≤ k) :
    G.chainPrefix T r J l ⊆ G.chainPrefix T r J k :=
  fun _ hf => mem_filter.mpr ⟨(mem_filter.mp hf).1,((mem_filter.mp hf).2).trans h⟩

theorem chainChildRank_mono {T J : Edges G} {r : V G} (hO : G.ChainOrder T r) (hJ : J ⊆ T)
    {u v : V G} (h : G.chainRank T r u ≤ G.chainRank T r v) :
    G.chainChildRank T r J u ≤ G.chainChildRank T r J v := by
  rw [G.chainChildRank_eq_prefix hO hJ,G.chainChildRank_eq_prefix hO hJ]
  exact card_le_card (G.chainPrefix_subset T r J h)

theorem connectorIndex_le_iff {T J : Edges G} {r : V G} (hO : G.ChainOrder T r) (hJ : J ⊆ T)
    {f : E G} (hf : f ∈ J) (v : V G) :
    G.connectorIndex T r J f ≤ G.chainChildRank T r J v ↔ G.chainPosition T r f ≤ G.chainRank T r v := by
  rw [G.chainChildRank_eq_prefix hO hJ]
  constructor
  · intro h
    by_contra! hgt
    have hsub := G.chainPrefix_subset T r J hgt.le
    have hn : f ∉ G.chainPrefix T r J (G.chainRank T r v) := fun h => hgt.not_ge (mem_filter.mp h).2
    have hf' : f ∈ G.chainPrefix T r J (G.chainPosition T r f) := mem_filter.mpr ⟨hf,le_rfl⟩
    have hs := card_lt_card ((ssubset_iff_of_subset hsub).mpr ⟨f,hf',hn⟩)
    exact hs.not_ge h
  · intro h
    exact card_le_card (G.chainPrefix_subset T r J h)

theorem connectorIndex_eq_max {T J : Edges G} {r : V G} (hO : G.ChainOrder T r) (hJ : J ⊆ T) (f : E G) :
    G.connectorIndex T r J f = max (G.chainChildRank T r J (G.ends f).1) (G.chainChildRank T r J (G.ends f).2) := by
  let u := (G.ends f).1
  let v := (G.ends f).2
  rcases le_total (G.chainRank T r u) (G.chainRank T r v) with h | h
  · rw [max_eq_right (G.chainChildRank_mono hO hJ h),G.chainChildRank_eq_prefix hO hJ,connectorIndex,chainPosition,
      max_eq_right h]
  · rw [max_eq_left (G.chainChildRank_mono hO hJ h),G.chainChildRank_eq_prefix hO hJ,connectorIndex,chainPosition,
      max_eq_left h]

theorem connectorIndex_injective {T J : Edges G} {r : V G} (hO : G.ChainOrder T r) (hT : G.forest T)
    (hJ : J ⊆ T) : Set.InjOn (G.connectorIndex T r J) (↑J : Set (E G)) := by
  intro a ha b hb heq
  have hle (x y : E G) (hx : x ∈ J) (hy : y ∈ J) (h : G.connectorIndex T r J x ≤ G.connectorIndex T r J y) :
      G.chainPosition T r x ≤ G.chainPosition T r y := by
    by_contra! hlt
    have hsub := G.chainPrefix_subset T r J hlt.le
    have hlt' := card_lt_card ((ssubset_iff_of_subset hsub).mpr
      ⟨x,mem_filter.mpr ⟨hx,le_rfl⟩,fun h => hlt.not_ge (mem_filter.mp h).2⟩)
    exact hlt'.not_ge h
  exact hO.position_injective G hT (hJ ha) (hJ hb) (le_antisymm (hle a b ha hb heq.le) (hle b a hb ha heq.ge))

theorem connectorIndex_path_iff {T J : Edges G} {r : V G} (hO : G.ChainOrder T r) (hJ : J ⊆ T)
    {f : E G} (hf : f ∈ J) (u v : V G) :
    f ∈ G.path T u v ↔ G.connectorIndex T r J f ∈ Ioc
      (min (G.chainChildRank T r J u) (G.chainChildRank T r J v))
      (max (G.chainChildRank T r J u) (G.chainChildRank T r J v)) := by
  rw [hO.path_iff,mem_Ioc]
  have hU := G.connectorIndex_le_iff hO hJ hf u
  have hV := G.connectorIndex_le_iff hO hJ hf v
  have h₁ : ∀ k a b : ℕ, min a b < k ↔ a < k ∨ b < k := fun k a b => min_lt_iff
  have h₂ : ∀ k a b : ℕ, k ≤ max a b ↔ k ≤ a ∨ k ≤ b := fun k a b => le_max_iff
  simp only [h₁,h₂,← not_le,hU,hV,hJ hf,true_and]

end WeightedECSS.Graph
