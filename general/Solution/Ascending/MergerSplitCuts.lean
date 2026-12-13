module

public import Solution.Ascending.MergerBanks
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.ForestPaths
import Solution.Graph.PathEnds
import Mathlib.Tactic

/-! A split interior child has an outside endpoint on each side of the exposed shore. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

variable (c : Merger)

theorem working_cut_old {S : Shore c.G} (hFlat : c.G.cut c.inside S = ∅) :
    c.Q.cut c.old (c.shore S) = c.G.cut c.A S := by
  rw [c.a.workingGraph_cut c.n_pos _ hFlat]
  have h : c.inside ∪ c.old = c.A := c.a.workingInterior_union c.i c.A
  rw [← h,c.G.cut_union,hFlat,empty_union]

theorem split_bridge_in_child {S v : Shore c.G} {f : E c.G} (hv : v ∈ c.kids)
    (hf : c.G.cut c.A S = {f}) (hSplit : (c.G.cut (c.G.internal c.A v) S).Nonempty)
    (hFlat : c.G.cut c.inside S = ∅) : f ∈ c.Q.componentEdges c.old (c.shore v) := by
  obtain ⟨e,he⟩ := hSplit
  have hEf := mem_singleton.mp (hf ▸ c.G.cut_mono (filter_subset _ _) S he)
  subst e
  have hI := ((c.G.mem_cut_iff _ _ _).mp he).1
  have h₀ := (mem_filter.mp hI).2.1
  have hF := ((c.Q.mem_cut_iff _ _ _).mp ((c.working_cut_old hFlat).symm ▸ hf ▸ mem_singleton_self f)).1
  exact c.Q.mem_componentEdges.mpr ⟨hF,(c.mem_childQ hv _).mpr h₀⟩

theorem split_child_unique {S v w : Shore c.G} (hv : v ∈ c.kids) (hw : w ∈ c.kids)
    {f : E c.G} (hf : c.G.cut c.A S = {f})
    (hV : (c.G.cut (c.G.internal c.A v) S).Nonempty) (hW : (c.G.cut (c.G.internal c.A w) S).Nonempty) : v = w := by
  by_contra hn
  have h (D : Shore c.G) (hD : (c.G.cut (c.G.internal c.A D) S).Nonempty) : (c.G.ends f).1 ∈ D := by
    obtain ⟨e,he⟩ := hD
    have heq := mem_singleton.mp (hf ▸ c.G.cut_mono (filter_subset _ _) S he)
    exact heq ▸ (mem_filter.mp ((c.G.mem_cut_iff _ _ _).mp he).1).2.1
  exact disjoint_left.mp (c.G.components_disjoint c.A v (c.child_component hv) w (c.child_component hw) hn) (h v hV) (h w hW)

theorem connector_at_child {K : Edges c.G} {S v : Shore c.G} (hv : v ∈ c.kids)
    (hK : c.G.cut K S = ∅) {e : E c.G} (he : e ∈ c.G.cut K v) :
    ∃ u ∈ v, ∃ w ∉ v, (u ∈ S ↔ w ∈ S) ∧ e ∈ c.Q.cut K {c.vertex u} := by
  obtain ⟨heK,hside⟩ := (c.G.mem_cut_iff _ _ _).mp he
  have hCut := (c.G.cut_eq_empty_iff _ _).mp hK e heK
  have hpos (u w : V c.G) (hu : u ∈ v) (hw : w ∉ v) : c.vertex u ≠ c.vertex w := fun h =>
    hw ((c.mem_childQ hv w).mp (h ▸ (c.mem_childQ hv u).mpr hu))
  by_cases hL : (c.G.ends e).1 ∈ v
  · have hR : (c.G.ends e).2 ∉ v := fun h => hside (iff_of_true hL h)
    refine ⟨_,hL,_,hR,hCut,(c.Q.mem_cut_iff _ _ _).mpr ⟨heK,?_⟩⟩
    change ¬ (c.vertex (c.G.ends e).1 ∈ {_} ↔ c.vertex (c.G.ends e).2 ∈ {_})
    simpa only [mem_singleton,true_iff,eq_self] using Ne.symm (hpos _ _ hL hR)
  · have hR : (c.G.ends e).2 ∈ v := by by_contra hn; exact hside (iff_of_false hL hn)
    refine ⟨_,hR,_,hL,hCut.symm,(c.Q.mem_cut_iff _ _ _).mpr ⟨heK,?_⟩⟩
    change ¬ (c.vertex (c.G.ends e).1 ∈ {_} ↔ c.vertex (c.G.ends e).2 ∈ {_})
    simpa only [mem_singleton,iff_true,eq_self] using Ne.symm (hpos _ _ hR hL)

theorem proper_shifts_from_connectors {K : Edges c.G} {S v : Shore c.G} {f : E c.G}
    (hv : v ∈ c.kids) (he : c.a.eligibleChild c.i v)
    (hFlat : c.G.cut c.inside S = ∅) (hCut : c.G.cut c.A S = {f})
    (hV : (c.G.cut (c.G.internal c.A v) S).Nonempty) (hK : c.G.cut K S = ∅)
    (hX : K ⊆ c.X) (hdeg : ∀ q ∈ c.shore v, c.Q.degree (c.old ∪ K) q ≤ 2)
    (hCount : 2 ≤ (c.G.cut K v).card) : c.G.proper (S \ v) ∧ c.G.proper (S ∪ v) := by
  let D := c.shore v
  have hD := c.childQ_component hv
  have hF := c.split_bridge_in_child hv hCut hV hFlat
  have hfOld := (c.Q.mem_componentEdges.mp hF).1
  have hfL := (c.Q.mem_componentEdges.mp hF).2
  have hfR := (c.Q.componentEnds hD hfOld).mp hfL
  have hfNe := c.Q.forest_ends_ne c.forest hfOld
  have hpos (z : V c.Q) (hz : z ∈ D) : 0 < c.Q.degree c.old z := by
    by_cases h : z = (c.Q.ends f).1
    · have hJ := c.Q.joined_in_component hD hz hfR
      exact card_pos.mpr (hJ {z} ⟨mem_singleton_self _,fun hn => hfNe (h.symm ▸ (mem_singleton.mp hn).symm)⟩)
    · have hJ := c.Q.joined_in_component hD hz hfL
      exact card_pos.mpr (hJ {z} ⟨mem_singleton_self _,fun hn => h (mem_singleton.mp hn).symm⟩)
  obtain ⟨e₁,he₁,e₂,he₂,hne⟩ := one_lt_card.mp hCount
  obtain ⟨u₁,hu₁,w₁,hw₁,hs₁,ha₁⟩ := c.connector_at_child hv hK he₁
  obtain ⟨u₂,hu₂,w₂,hw₂,hs₂,ha₂⟩ := c.connector_at_child hv hK he₂
  have hDis : Disjoint c.old K := disjoint_left.mpr fun e he hk => c.external_between e (hX hk) (c.Q.joined_of_mem he)
  have hdc (z : V c.Q) (hz : z ∈ D) : c.Q.degree c.old z + c.Q.degree K z ≤ 2 := by
    have h := hdeg z hz
    have hDis' : Disjoint (c.Q.cut c.old {z}) (c.Q.cut K {z}) := hDis.mono (filter_subset _ _) (filter_subset _ _)
    simpa only [degree,c.Q.cut_union,card_union_of_disjoint hDis'] using h
  have hq₁ := (c.mem_childQ hv u₁).mpr hu₁
  have hq₂ := (c.mem_childQ hv u₂).mpr hu₂
  have hqne : c.vertex u₁ ≠ c.vertex u₂ := by
    intro h
    have hh : 2 ≤ c.Q.degree K (c.vertex u₁) := one_lt_card.mpr ⟨e₁,ha₁,e₂,h.symm ▸ ha₂,hne⟩
    have hh' := hdc _ hq₁
    have ht := hpos _ hq₁
    omega
  have hDu (u : V c.G) (hu : c.vertex u ∈ D) (he : (c.Q.cut K {c.vertex u}).Nonempty) : c.Q.degree c.old (c.vertex u) ≤ 1 := by
    have hh := hdc _ hu
    have hs : 0 < c.Q.degree K (c.vertex u) := card_pos.mpr he
    omega
  have hQcut := (c.working_cut_old hFlat).trans hCut
  have hdu₁ := hDu u₁ hq₁ ⟨e₁,ha₁⟩
  have hdu₂ := hDu u₂ hq₂ ⟨e₂,ha₂⟩
  have hOpp := c.Q.path_terminals_cross_singleton c.forest hD (c.eligible_paths hv he) hq₁ hq₂ hqne hdu₁ hdu₂ hQcut hF
  have h₁ := c.a.mem_workingShore_iff c.n_pos hFlat u₁
  have h₂ := c.a.mem_workingShore_iff c.n_pos hFlat u₂
  have hSides : ¬ (w₁ ∈ S ↔ w₂ ∈ S) := fun h => hOpp (h₁.trans (hs₁.trans (h.trans (hs₂.symm.trans h₂.symm))))
  have ofOutside (a b : V c.G) (ha : a ∈ S) (hb : b ∉ S) (haV : a ∉ v) (hbV : b ∉ v) :
      c.G.proper (S \ v) ∧ c.G.proper (S ∪ v) :=
    ⟨⟨⟨a,mem_sdiff.mpr ⟨ha,haV⟩⟩,fun h => hb (mem_sdiff.mp (h.symm ▸ mem_univ b)).1⟩,
      ⟨⟨a,mem_union_left _ ha⟩,fun h => (mem_union.mp (h.symm ▸ mem_univ b)).elim hb hbV⟩⟩
  by_cases hh : w₁ ∈ S
  · exact ofOutside w₁ w₂ hh (fun h => hSides (iff_of_true hh h)) hw₁ hw₂
  · have hh₂ : w₂ ∈ S := by by_contra hn; exact hSides (iff_of_false hh hn)
    exact ofOutside w₂ w₁ hh₂ hh hw₂ hw₁

end WeightedECSS.Graph.Climb.Merger
