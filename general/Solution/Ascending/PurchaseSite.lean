module

public import Solution.Ascending.WorkingScope
import Solution.Ascending.SmallFresh
import Solution.Banks.PairTriple
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.ComponentRefinement
import Solution.Parameters
import Mathlib.Tactic

/-! The working quotient and the temporary path splits of a purchase site. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

structure PurchaseSite where
  G : Graph
  a : Climb G
  t : Trace G
  i : ℕ
  C : Shore G
  ready : a.ready t i
  parent : C ∈ a.parts (i+1)

namespace PurchaseSite

variable (c : PurchaseSite)

abbrev A := c.t.entry c.i
abbrev X := c.a.external c.i c.C
abbrev kids := c.a.kids c.i c.C
abbrev pre := c.ready.2.2.2.2.2.1

theorem n_pos : 0 < c.G.n := by have := c.ready.1.1.1; omega

theorem age_le : age c.t c.i ≤ periodB := age_le_period c.ready.2.2.2.1.1 c.i

theorem invariant : c.a.invariant c.i c.A (age c.t c.i) (c.t.flags c.i) := by
  intro D hD S hS hc
  obtain ⟨P,_,hP⟩ := c.ready.2.2.2.2.2.2.1 D hD S hS hc
  exact ⟨P,trivial,hP⟩

abbrev old := c.a.workingForest c.i c.A
abbrev inside := c.a.workingInterior c.i c.A
@[reducible, expose] def Q := c.a.workingGraph c.i c.A c.n_pos
abbrev vertex := c.a.workingVertex c.i c.A c.n_pos
abbrev shore := c.a.workingShore c.i c.A c.n_pos
abbrev scope := c.shore c.C
theorem forest : c.Q.forest c.old := c.a.workingGraph_forest c.i c.A c.n_pos

theorem external_between : c.Q.betweenChildren c.old c.X := c.a.workingGraph_external c.n_pos c.pre

theorem boxed : c.Q.boxed c.a.x := c.G.denseComponents_boxed c.inside c.n_pos c.a.x c.ready.1.1.2.2.2.1.1

theorem parent_flat : c.G.cut c.inside c.C = ∅ :=
  subset_empty.mp ((c.G.cut_mono sdiff_subset c.C).trans_eq (c.a.working_parent_flat c.ready.1 c.pre c.parent))

theorem in_scope (v : V c.G) : c.vertex v ∈ c.scope ↔ v ∈ c.C := c.a.mem_workingShore_iff c.n_pos c.parent_flat v

theorem children_count : (c.Q.bankChildren c.old c.scope).card = c.kids.card :=
  c.a.working_bankChildren_card c.n_pos c.ready.1 c.pre c.parent

theorem external_connected : ∀ u ∈ c.scope, ∀ v ∈ c.scope, c.Q.joined (c.old ∪ c.X) u v := by
  intro u hu v hv
  obtain ⟨u₀,hu₀,heu⟩ := (mem_image (f := c.vertex) (s := c.C)).mp hu
  obtain ⟨v₀,hv₀,hev⟩ := (mem_image (f := c.vertex) (s := c.C)).mp hv
  rw [← heu,← hev]
  exact (c.a.workingGraph_joined c.i c.A c.n_pos c.X u₀ v₀).mpr
    (c.a.external_connects_parent c.ready.1 c.pre c.parent u₀ hu₀ v₀ hv₀)

theorem external_supported : c.X ⊆ c.Q.internal univ c.scope := c.a.working_external_supported c.n_pos

structure Splits (R : Edges c.G) : Prop where
  internal : R ⊆ c.G.internal c.old c.C
  count : (R.card : ℝ) ≤ 4*c.a.U c.i c.C
  child : ∀ v ∈ c.kids, (c.G.internal R v).card ≤ (c.a.leaves c.i c.A v).card - 2 ∧ c.a.onPaths c.i c.A v R

theorem exists_splits : ∃ R, c.Splits R := by
  obtain ⟨R,hR,hr,hB⟩ := c.a.split_merger c.ready.1 c.pre c.age_le c.invariant (C := c.C)
  exact ⟨R,⟨hR,hr,hB⟩⟩

theorem split_support {R : Edges c.G} (hR : c.Splits R) : R ⊆ c.Q.internal c.old c.scope := by
  intro e he
  obtain ⟨hF,hU,hV⟩ := mem_filter.mp (hR.internal he)
  exact mem_filter.mpr ⟨hF,(c.in_scope _).mpr hU,(c.in_scope _).mpr hV⟩

theorem split_degree {R : Edges c.G} (hR : c.Splits R) {v : V c.Q} (hv : v ∈ c.scope) :
    c.Q.degree (c.old \ R) v ≤ 2 := by
  obtain ⟨u,rfl⟩ := c.G.denseComponent_surjective c.inside c.n_pos v
  have hu : u ∈ c.C := (c.in_scope u).mp hv
  have hu' : u ∈ c.kids.biUnion id := by rw [c.a.kids_biUnion c.ready.1 c.i c.C c.parent]; exact hu
  obtain ⟨D,hD,huD⟩ := mem_biUnion.mp hu'
  have hDA : D ∈ c.G.components c.A := c.pre.2.2.symm ▸ (mem_filter.mp hD).1
  have hBlock : c.G.component c.inside u ∈ c.a.blocks c.i c.A D := mem_filter.mpr
    ⟨(c.G.mem_components_iff _ _).mpr ⟨u,rfl⟩,c.G.component_subset_of_mem sdiff_subset hDA huD⟩
  have hb := c.a.workingGraph_block_degree (i := c.i) (A := c.A) (R := R) c.n_pos u
  change c.Q.degree (c.old \ R) (c.vertex u) ≤ 2
  rw [hb]
  exact (hR.child D hD).2 _ hBlock

end PurchaseSite
end WeightedECSS.Graph.Climb
