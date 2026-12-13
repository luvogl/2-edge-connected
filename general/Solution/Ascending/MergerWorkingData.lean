module

public import Solution.Ascending.PurchaseSite
import Solution.Ascending.SmallFresh
import Solution.Banks.PairTriple
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.ComponentRefinement
import Solution.Parameters
import Mathlib.Tactic

/-! Form the complementary-bank instance at a large merger. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

structure Merger where
  G : Graph
  a : Climb G
  t : Trace G
  i : ℕ
  C : Shore G
  ready : a.ready t i
  large : a.large i C

namespace Merger

variable (c : Merger)

@[reducible, expose] def site : PurchaseSite :=
  ⟨c.G,c.a,c.t,c.i,c.C,c.ready,c.large.1⟩

abbrev A := c.t.entry c.i
abbrev X := c.a.external c.i c.C
abbrev kids := c.a.kids c.i c.C
abbrev save := c.C ∈ c.t.saving c.i
abbrev pre := c.ready.2.2.2.2.2.1

theorem n_pos : 0 < c.G.n := c.site.n_pos

theorem age_le : age c.t c.i ≤ periodB := c.site.age_le

theorem invariant : c.a.invariant c.i c.A (age c.t c.i) (c.t.flags c.i) := c.site.invariant

abbrev old := c.a.workingForest c.i c.A
abbrev inside := c.a.workingInterior c.i c.A
@[reducible, expose] def Q := c.a.workingGraph c.i c.A c.n_pos
abbrev vertex := c.a.workingVertex c.i c.A c.n_pos
abbrev shore := c.a.workingShore c.i c.A c.n_pos
abbrev scope := c.shore c.C
abbrev eligible := (c.a.eligibleKids c.i c.C).image c.shore

theorem forest : c.Q.forest c.old := c.site.forest

theorem external_between : c.Q.betweenChildren c.old c.X := c.site.external_between

theorem boxed : c.Q.boxed c.a.x := c.site.boxed

theorem parent_flat : c.G.cut c.inside c.C = ∅ := c.site.parent_flat

theorem in_scope (v : V c.G) : c.vertex v ∈ c.scope ↔ v ∈ c.C := c.site.in_scope v

theorem children_count : (c.Q.bankChildren c.old c.scope).card = c.kids.card := c.site.children_count

theorem eligible_subset : c.eligible ⊆ c.Q.bankChildren c.old c.scope := by
  rw [c.a.working_bankChildren c.n_pos c.ready.1 c.pre c.large.1]
  exact image_subset_image (filter_subset _ _)

theorem external_connected : ∀ u ∈ c.scope, ∀ v ∈ c.scope, c.Q.joined (c.old ∪ c.X) u v :=
  c.site.external_connected

theorem external_supported : c.X ⊆ c.Q.internal univ c.scope := c.site.external_supported

theorem total_slack : (∑ D ∈ c.Q.bankChildren c.old c.scope, c.Q.childSlack c.a.x D) ≤ c.a.U c.i c.C := by
  rw [c.a.working_bankChildren c.n_pos c.ready.1 c.pre c.large.1]
  have hInj : Set.InjOn c.shore ↑c.kids := fun _ hV _ hW he => c.a.workingShore_injOn c.i c.A c.n_pos
    (c.pre.2.2.symm ▸ (mem_filter.mp hV).1) (c.pre.2.2.symm ▸ (mem_filter.mp hW).1) he
  rw [sum_image hInj]
  have hEq : (∑ v ∈ c.kids, c.Q.childSlack c.a.x (c.shore v)) =
      ∑ v ∈ c.kids, c.G.halfSlack c.a.x v :=
    sum_congr rfl fun v hv => c.a.working_child_slack c.n_pos c.pre c.large hv
  rw [hEq]
  exact c.a.total_child_slack_le_account c.ready.1 c.i c.C

abbrev Splits (R : Edges c.G) : Prop := c.site.Splits R

theorem exists_splits : ∃ R, c.Splits R := c.site.exists_splits

theorem split_support {R : Edges c.G} (hR : c.Splits R) : R ⊆ c.Q.internal c.old c.scope :=
  c.site.split_support hR

theorem split_degree {R : Edges c.G} (hR : c.Splits R) {v : V c.Q} (hv : v ∈ c.scope) :
    c.Q.degree (c.old \ R) v ≤ 2 := c.site.split_degree hR hv

theorem split_eligible {R : Edges c.G} (hR : c.Splits R) {D : Shore c.Q} (hD : D ∈ c.eligible) :
    c.Q.internal R D = ∅ := by
  obtain ⟨V,hV,rfl⟩ := mem_image.mp hD
  obtain ⟨hV,hE⟩ := mem_filter.mp hV
  have hl := c.a.eligible_leaf_count c.ready.1 c.pre c.age_le c.invariant (mem_filter.mp hV).1 hE
  change (c.a.leaves c.i c.A V).card ≤ 2 at hl
  have hs := (hR.child V hV).1
  change (c.G.internal R V).card ≤ (c.a.leaves c.i c.A V).card - 2 at hs
  have hZero := card_eq_zero.mp (show (c.G.internal R V).card = 0 by omega)
  have hVA : V ∈ c.G.components c.A := c.pre.2.2.symm ▸ (mem_filter.mp hV).1
  have hv : c.G.cut c.inside V = ∅ := component_flat sdiff_subset hVA
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he,h₀,h₁⟩ := mem_filter.mp he
  have hx : e ∈ c.G.internal R V := mem_filter.mpr
    ⟨he,(c.a.mem_workingShore_iff c.n_pos hv _).mp h₀,(c.a.mem_workingShore_iff c.n_pos hv _).mp h₁⟩
  exact notMem_empty e (hZero ▸ hx)

theorem bank_instance {R : Edges c.G} (hR : c.Splits R) : c.Q.bankInstance c.old c.X R c.scope c.eligible c.a.x := by
  refine ⟨c.forest,c.a.working_bankChildren_cover c.n_pos c.ready.1 c.pre c.large.1,?_,c.external_between,c.external_supported,
    c.external_connected,c.split_support hR,fun _ hv => c.split_degree hR hv,c.eligible_subset,fun _ hD => c.split_eligible hR hD,
    fun e => (c.boxed.1 e).1,c.boxed.2⟩
  rw [c.children_count]
  have h := c.large.2
  change largeL < c.kids.card at h
  norm_num [largeL] at h
  omega

end Merger
end WeightedECSS.Graph.Climb
