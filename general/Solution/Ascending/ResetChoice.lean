module

public import Solution.Ascending.PrefixEncoding
public import Solution.Ascending.WorkingQuotient
public import Solution.Banks.ComponentQuotient
import Solution.Ascending.ResetHistory
import all Solution.Graph.DenseComponentEncoding
import Solution.Graph.Connectivity
import Solution.Terminal.ReplayActions
import Mathlib.Tactic

/-! Choose the least vertex of every leaf block at a reset and identify
each stored label by the parent of its left endpoint. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.PrefixInput
open Graph

variable (d : PrefixInput)

abbrev B := d.t.bought d.i
abbrev inside := d.x.climb.workingInterior d.i d.B
abbrev leafBlocks := (d.x.climb.parts d.i).biUnion (d.x.climb.leaves d.i d.B)

@[expose] def choice (v : V d.x.G) : Prop :=
  d.x.G.componentRoot d.inside v = v ∧ (d.x.G.cut d.B (d.x.G.component d.inside v)).card = 1

@[expose] def chosen : Shore d.x.G := univ.filter d.choice

private theorem mem_leafBlocks (C : Shore d.x.G) :
    C ∈ d.leafBlocks ↔ C ∈ d.x.G.components d.inside ∧ (d.x.G.cut d.B C).card = 1 := by
  constructor
  · intro h
    obtain ⟨v,_,hC⟩ := mem_biUnion.mp h
    exact ⟨(mem_filter.mp (mem_filter.mp hC).1).1,(mem_filter.mp hC).2⟩
  · intro h
    obtain ⟨u,hu⟩ := d.x.G.components_nonempty _ h.1
    let v := d.x.G.component d.B u
    have hv : v ∈ d.x.G.components d.B := (d.x.G.mem_components_iff _ _).mpr ⟨u,rfl⟩
    have hsub : C ⊆ v := by
      rw [← d.x.G.component_eq_of_mem h.1 hu]
      intro w hw
      exact (d.x.G.mem_component_iff _ _ _).mpr
        (d.x.G.joined_mono sdiff_subset ((d.x.G.mem_component_iff _ _ _).mp hw))
    refine mem_biUnion.mpr ⟨v,?_,mem_filter.mpr ⟨mem_filter.mpr ⟨h.1,hsub⟩,h.2⟩⟩
    exact (d.x.climb.history_bought_prefixOK d.x.valid d.hist).2.2 ▸ hv

theorem chosen_subset : d.chosen ⊆ d.leafBlocks.biUnion id := by
  intro u hu
  have h := (mem_filter.mp hu).2
  let C := d.x.G.component d.inside u
  have hC : C ∈ d.leafBlocks := (d.mem_leafBlocks C).mpr
    ⟨(d.x.G.mem_components_iff _ _).mpr ⟨u,rfl⟩,h.2⟩
  exact mem_biUnion.mpr ⟨C,hC,(d.x.G.mem_component_iff _ _ _).mpr (d.x.G.joined_refl _ _)⟩

theorem chosen_one {C : Shore d.x.G} (hC : C ∈ d.leafBlocks) : (C ∩ d.chosen).card = 1 := by
  have hc := (d.mem_leafBlocks C).mp hC
  obtain ⟨v,hv⟩ := d.x.G.components_nonempty _ hc.1
  let r := d.x.G.componentRoot d.inside v
  have hRv : r ∈ C := (d.x.G.component_eq_of_mem hc.1 hv) ▸ d.x.G.componentRoot_mem d.inside v
  have hFix : d.x.G.componentRoot d.inside r = r :=
    (componentRoot_fixed_iff _ _ _).mpr (d.x.G.componentRoot_mem_roots d.inside v)
  apply card_eq_one.mpr
  refine ⟨r,?_⟩
  ext u
  simp only [mem_inter,mem_singleton]
  constructor
  · rintro ⟨hu,hU⟩
    have hComp := (d.x.G.component_eq_of_mem hc.1 hu).trans (d.x.G.component_eq_of_mem hc.1 hv).symm
    exact ((mem_filter.mp hU).2.1).symm.trans ((d.x.G.componentRoot_eq_iff _ _ _).mpr
      ((d.x.G.component_eq_iff _ _ _).mp hComp))
  · rintro rfl
    exact ⟨hRv,mem_filter.mpr ⟨mem_univ _,hFix,(d.x.G.component_eq_of_mem hc.1 hRv).symm ▸ hc.2⟩⟩

@[expose] def resetLabel (j : Fin d.i) (e : E d.x.G) : Prop :=
  let C := d.x.climb.partAt (j.val+1) (d.x.G.ends e).1
  (C ∩ d.chosen).Nonempty ∧ e ∈ d.t.stored j.val C

@[expose] def resetAdditions : Edges d.x.G := univ.filter fun e => ∃ j : Fin d.i, d.resetLabel j e

theorem additions_eq :
    d.resetAdditions = (range d.i).biUnion fun j =>
      ((d.x.climb.parts (j+1)).filter fun C => (C ∩ d.chosen).Nonempty).biUnion (d.t.stored j) := by
  ext e
  simp only [resetAdditions,mem_filter,mem_biUnion,mem_univ,true_and,mem_range]
  constructor
  · rintro ⟨j,hC,he⟩
    exact ⟨j.val,j.isLt,_,⟨d.x.climb.partAt_mem _ _,hC⟩,he⟩
  · rintro ⟨j,hj,C,⟨hC,hChosen⟩,hStored⟩
    have hX := d.x.climb.stored_external (d.hist.2.2.2 j hj).2.2.2.2 hC hStored
    have hLeft := (mem_filter.mp (mem_filter.mp hX).1).2.1
    exact ⟨⟨j,hj⟩,by simpa only [resetLabel,d.x.climb.partAt_eq hC hLeft] using And.intro hChosen hStored⟩

@[expose] def afterReset : Edges d.x.G := if Climb.resetAt d.t d.i then d.B ∪ d.resetAdditions else d.B

@[expose] def updated : Trace d.x.G := Climb.updateEntry d.t d.i d.afterReset

theorem reset_rule : d.x.climb.resetRule d.updated d.i := by
  have he : d.updated.entry d.i = d.afterReset := by simp [updated,Climb.updateEntry]
  have hReset : Climb.resetAt d.updated d.i = Climb.resetAt d.t d.i := rfl
  unfold Climb.resetRule
  rw [hReset,he]
  by_cases h : Climb.resetAt d.t d.i
  · rw [ite_eq_left h,afterReset,ite_eq_left h]
    exact ⟨d.chosen,d.chosen_subset,fun _ => d.chosen_one,d.additions_eq ▸ rfl⟩
  · rw [ite_eq_right h,afterReset,ite_eq_right h]
    rfl

theorem updated_prefix : d.x.climb.history d.updated d.i :=
  (Climb.updateEntry_same d.t d.i d.afterReset).history d.x.climb d.hist

theorem updated_plan : d.x.climb.plan d.updated :=
  (Climb.updateEntry_same d.t d.i d.afterReset).plan d.x.climb d.plan

theorem updated_ready (hi : d.i < d.x.p.count) : d.x.climb.ready d.updated d.i :=
  d.x.climb.ready_after_reset d.x.valid d.updated_plan hi d.updated_prefix d.reset_rule

end WeightedECSS.PrefixInput
