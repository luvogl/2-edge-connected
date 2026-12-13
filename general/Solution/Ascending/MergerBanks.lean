module

public import Solution.Ascending.MergerSlots
public import Solution.Banks.BankEndpoints
import Solution.Ascending.LocalCrossings
import Solution.Graph.Connectivity
import Solution.Graph.PathEnds
import Solution.Paths.PieceStructure
import Mathlib.Tactic

/-! Translate between quotient banks and pairs of the physical child components. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

variable (c : Merger)

theorem physical_children {e : E c.G} (he : e ∈ c.X) :
    ∃ v ∈ c.kids, ∃ w ∈ c.kids, v ≠ w ∧ (c.G.ends e).1 ∈ v ∧ (c.G.ends e).2 ∈ w := by
  obtain ⟨_,hL,hR⟩ := mem_filter.mp (mem_filter.mp he).1
  rw [← c.a.kids_biUnion c.ready.1 c.i c.C c.large.1] at hL hR
  obtain ⟨v,hv,hu⟩ := mem_biUnion.mp hL
  obtain ⟨w,hw,ht⟩ := mem_biUnion.mp hR
  exact ⟨v,hv,w,hw,fun h => c.a.external_crosses_old c.pre he (c.G.joined_in_component (c.child_component hv) hu (h.symm ▸ ht)),hu,ht⟩

theorem between_of_ends {e : E c.G} {v w : Shore c.G} (hv : v ∈ c.kids) (hw : w ∈ c.kids) (hne : v ≠ w)
    (hL : (c.G.ends e).1 ∈ v) (hR : (c.G.ends e).2 ∈ w) : e ∈ c.G.betweenParts v w := by
  have hd := c.G.components_disjoint c.A v (c.child_component hv) w (c.child_component hw) hne
  exact mem_inter.mpr ⟨(c.G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,fun h => disjoint_left.mp hd (h.mp hL) hR⟩,
    (c.G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,fun h => disjoint_left.mp hd hL (h.mpr hR)⟩⟩

theorem ends_of_between {e : E c.G} {v w : Shore c.G} (hv : v ∈ c.kids) (hw : w ∈ c.kids) (hne : v ≠ w)
    (he : e ∈ c.G.betweenParts v w) :
    ((c.G.ends e).1 ∈ v ∧ (c.G.ends e).2 ∈ w) ∨ ((c.G.ends e).1 ∈ w ∧ (c.G.ends e).2 ∈ v) := by
  have hd := c.G.components_disjoint c.A v (c.child_component hv) w (c.child_component hw) hne
  obtain ⟨hV,hW⟩ := mem_inter.mp he
  have hcutV := ((c.G.mem_cut_iff _ _ _).mp hV).2
  have hcutW := ((c.G.mem_cut_iff _ _ _).mp hW).2
  by_cases hL : (c.G.ends e).1 ∈ v
  · have hnot : (c.G.ends e).1 ∉ w := disjoint_left.mp hd hL
    exact Or.inl ⟨hL,by by_contra hn; exact hcutW (iff_of_false hnot hn)⟩
  · have hR : (c.G.ends e).2 ∈ v := by by_contra hn; exact hcutV (iff_of_false hL hn)
    have hnot : (c.G.ends e).2 ∉ w := disjoint_left.mp hd hR
    exact Or.inr ⟨by by_contra hn; exact hcutW (iff_of_false hn hnot),hR⟩

theorem bank_crossing_iff {e j : E c.G} (h : c.Q.sameLocalBank c.old e j) {v : Shore c.G} (hv : v ∈ c.kids) :
    e ∈ c.G.cut univ v ↔ j ∈ c.G.cut univ v := by
  have hq := h (c.shore v) (c.childQ_component hv)
  rwa [c.a.workingGraph_cut c.n_pos _ (c.child_flat hv)] at hq

theorem same_bank_between {e j : E c.G} (h : c.Q.sameLocalBank c.old e j)
    {v w : Shore c.G} (hv : v ∈ c.kids) (hw : w ∈ c.kids) (he : e ∈ c.G.betweenParts v w) :
    j ∈ c.G.betweenParts v w :=
  mem_inter.mpr ⟨(c.bank_crossing_iff h hv).mp (mem_inter.mp he).1,(c.bank_crossing_iff h hw).mp (mem_inter.mp he).2⟩

theorem same_bank_of_between {e j : E c.G} {v w : Shore c.G} (hv : v ∈ c.kids) (hw : w ∈ c.kids) (hne : v ≠ w)
    (he : e ∈ c.G.betweenParts v w) (hj : j ∈ c.G.betweenParts v w) : c.Q.sameLocalBank c.old e j := by
  have h (u z : V c.G) (D : Shore c.G) (hD : D ∈ c.kids) (hu : u ∈ D) (hz : z ∈ D) :
      c.Q.joined c.old (c.vertex u) (c.vertex z) := c.Q.joined_in_component (c.childQ_component hD)
    ((c.mem_childQ hD u).mpr hu) ((c.mem_childQ hD z).mpr hz)
  rcases c.ends_of_between hv hw hne he with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;>
    rcases c.ends_of_between hv hw hne hj with ⟨h₂,h₃⟩ | ⟨h₂,h₃⟩
  · exact c.Q.sameLocalBank_of_end_connections (Or.inl ⟨h _ _ v hv h₀ h₂,h _ _ w hw h₁ h₃⟩)
  · exact c.Q.sameLocalBank_of_end_connections (Or.inr ⟨h _ _ v hv h₀ h₃,h _ _ w hw h₁ h₂⟩)
  · exact c.Q.sameLocalBank_of_end_connections (Or.inr ⟨h _ _ w hw h₀ h₃,h _ _ v hv h₁ h₂⟩)
  · exact c.Q.sameLocalBank_of_end_connections (Or.inl ⟨h _ _ w hw h₀ h₂,h _ _ v hv h₁ h₃⟩)

theorem bank_long_iff {K D : Edges c.G} {e : E c.G} (hD : D ⊆ c.X) (he : e ∈ D) :
    e ∈ c.a.longLabels c.i c.C K D ↔ ¬ c.Q.consecutive c.old K e := by
  have hEq : c.Q.consecutive c.old K e ↔ ∃ v ∈ c.kids, ∃ w ∈ c.kids, v ≠ w ∧
      e ∈ c.G.betweenParts v w ∧ (K ∩ c.G.betweenParts v w).Nonempty := by
    constructor
    · rintro ⟨j,hj,h⟩
      obtain ⟨v,hv,w,hw,hne,hL,hR⟩ := c.physical_children (hD he)
      have heB := c.between_of_ends hv hw hne hL hR
      exact ⟨v,hv,w,hw,hne,heB,j,mem_inter.mpr ⟨hj,c.same_bank_between h hv hw heB⟩⟩
    · rintro ⟨v,hv,w,hw,hne,heB,j,hj⟩
      exact ⟨j,(mem_inter.mp hj).1,c.same_bank_of_between hv hw hne heB (mem_inter.mp hj).2⟩
  simp only [longLabels,mem_filter,he,true_and,hEq]

theorem joined_bank {K : Edges c.G} {e j : E c.G} (he : e ∈ c.X) (hj : j ∈ K) (h : c.Q.sameLocalBank c.old e j) :
    c.G.joined (c.A ∪ K) (c.G.ends e).1 (c.G.ends e).2 := by
  obtain ⟨v,hv,w,hw,hne,hL,hR⟩ := c.physical_children he
  have hpart := c.between_of_ends hv hw hne hL hR
  have hjB := c.same_bank_between h hv hw hpart
  have lift {u z : V c.G} {D : Shore c.G} (hD : D ∈ c.kids) (hu : u ∈ D) (hz : z ∈ D) :=
    c.G.joined_mono (subset_union_left : c.A ⊆ c.A ∪ K) (c.G.joined_in_component (c.child_component hD) hu hz)
  have hK := c.G.joined_of_mem (mem_union_right c.A hj)
  rcases c.ends_of_between hv hw hne hjB with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact c.G.joined_trans (lift hv hL ha) (c.G.joined_trans hK (lift hw hb hR))
  · exact c.G.joined_trans (lift hv hL hb) (c.G.joined_trans (c.G.joined_symm hK) (lift hw ha hR))

end WeightedECSS.Graph.Climb.Merger
