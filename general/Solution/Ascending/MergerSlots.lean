module

public import Solution.Ascending.MergerCutTransfer
public import Solution.Ascending.TerminalIncidence
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.CutSums
import Solution.Graph.ForestPaths
import Solution.Graph.PathEnds
import Solution.Parameters
import Mathlib.Tactic

/-! Relate the eligible terminal blocks to degree slots in the working graph. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

variable (c : Merger)

abbrev eligibleShore := c.eligible.biUnion id

theorem child_component {v : Shore c.G} (hv : v ∈ c.kids) : v ∈ c.G.components c.A :=
  c.pre.2.2.symm ▸ (mem_filter.mp hv).1

theorem child_flat {v : Shore c.G} (hv : v ∈ c.kids) : c.G.cut c.inside v = ∅ :=
  component_flat sdiff_subset (c.child_component hv)

theorem childQ_component {v : Shore c.G} (hv : v ∈ c.kids) : c.shore v ∈ c.Q.components c.old := by
  rw [c.a.workingGraph_components]
  exact mem_image.mpr ⟨v,c.child_component hv,rfl⟩

theorem mem_childQ {v : Shore c.G} (hv : v ∈ c.kids) (u : V c.G) : c.vertex u ∈ c.shore v ↔ u ∈ v :=
  c.a.mem_workingShore_iff c.n_pos (c.child_flat hv) u

theorem working_block_from_vertex {v : Shore c.G} (hv : v ∈ c.kids) {u : V c.G} (hu : u ∈ v) :
    c.G.component c.inside u ∈ c.a.blocks c.i c.A v :=
  mem_filter.mpr ⟨(c.G.mem_components_iff _ _).mpr ⟨u,rfl⟩,
    c.G.component_subset_of_mem sdiff_subset (c.child_component hv) hu⟩

theorem block_degree (u : V c.G) : c.Q.degree c.old (c.vertex u) = (c.G.cut c.A (c.G.component c.inside u)).card := by
  have h := c.a.workingGraph_block_degree (i := c.i) (A := c.A) (R := ∅) c.n_pos u
  rw [sdiff_empty,sdiff_empty] at h
  exact h

theorem cut_at_block (K : Edges c.G) (u : V c.G) :
    c.Q.cut K {c.vertex u} = c.G.cut K (c.G.component c.inside u) :=
  (c.G.denseLift_cut c.inside c.n_pos K _).trans (congrArg (c.G.cut K) (c.G.denseLift_singleton c.inside c.n_pos u))

theorem eligible_paths {v : Shore c.G} (hv : v ∈ c.kids) (he : c.a.eligibleChild c.i v) :
    ∀ q ∈ c.shore v, c.Q.degree c.old q ≤ 2 := by
  intro q hq
  obtain ⟨u,hu,huq⟩ := (mem_image (f := c.vertex) (s := v)).mp hq
  have hB := c.working_block_from_vertex hv hu
  have h := c.a.eligible_onPaths c.ready.1 c.pre c.age_le c.invariant (mem_filter.mp hv).1 he _ hB
  rw [sdiff_empty] at h
  rw [← huq,c.block_degree]
  exact h

theorem in_eligibleShore {u : V c.G} : c.vertex u ∈ c.eligibleShore ↔
    ∃ D ∈ c.kids, c.a.eligibleChild c.i D ∧ u ∈ D := by
  constructor
  · intro hm
    obtain ⟨T,hT,hu⟩ := mem_biUnion.mp hm
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hT
    obtain ⟨hD,he⟩ := mem_filter.mp hD
    exact ⟨D,hD,he,(c.mem_childQ hD u).mp hu⟩
  · rintro ⟨D,hD,he,hu⟩
    exact mem_biUnion.mpr ⟨c.shore D,mem_image.mpr ⟨D,mem_filter.mpr ⟨hD,he⟩,rfl⟩,(c.mem_childQ hD u).mpr hu⟩

theorem candidates_end_iff (u : V c.G) : u ∈ (c.a.candidateBlocks c.i c.A c.C).biUnion id ↔
    c.vertex u ∈ c.eligibleShore ∧ c.Q.degree c.old (c.vertex u) ≤ 1 := by
  rw [c.block_degree,c.in_eligibleShore]
  constructor
  · intro hu
    obtain ⟨B,hB,huB⟩ := mem_biUnion.mp hu
    obtain ⟨D,hD,hBT⟩ := mem_biUnion.mp hB
    obtain ⟨hD,he⟩ := mem_filter.mp hD
    obtain ⟨hBlock,hd⟩ := mem_filter.mp hBT
    obtain ⟨hComp,hSub⟩ := mem_filter.mp hBlock
    have hEq : c.G.component c.inside u = B := c.G.component_eq_of_mem hComp huB
    exact ⟨⟨D,hD,he,hSub huB⟩,hEq.symm ▸ hd⟩
  · rintro ⟨⟨D,hD,he,hu⟩,hd⟩
    let B := c.G.component c.inside u
    have hB : B ∈ c.a.terminals c.i c.A D := mem_filter.mpr ⟨c.working_block_from_vertex hD hu,hd⟩
    exact mem_biUnion.mpr ⟨B,mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hD,he⟩,hB⟩,
      (c.G.mem_component_iff _ _ _).mpr (c.G.joined_refl _ _)⟩

theorem cut_eligible_disjoint {K : Edges c.G} (hK : K ⊆ c.Q.internal c.X c.eligibleShore) {v : Shore c.G}
    (hv : v ∈ c.kids) (hn : ¬ c.a.eligibleChild c.i v) : c.G.cut K v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨heK,hc⟩ := (c.G.mem_cut_iff _ _ _).mp he
  have hends := (mem_filter.mp (hK heK)).2
  have hnone (u : V c.G) (hu : c.vertex u ∈ c.eligibleShore) (huv : u ∈ v) : False := by
    obtain ⟨w,hw,he,hu⟩ := c.in_eligibleShore.mp hu
    by_cases h : w = v
    · exact hn (h ▸ he)
    · exact disjoint_left.mp (c.G.components_disjoint c.A w (c.child_component hw) v (c.child_component hv) h) hu huv
  exact hc (iff_of_false (hnone _ hends.1) (hnone _ hends.2))

theorem local_openChains {K : Edges c.G}
    (hK : K ⊆ c.Q.internal c.X c.eligibleShore) (hForest : c.Q.forest (c.old ∪ K))
    (hDegree : ∀ q ∈ c.eligibleShore, c.Q.degree (c.old ∪ K) q ≤ 2) : c.a.openChains c.i c.A c.C K := by
  have hX : K ⊆ c.X := hK.trans (filter_subset _ _)
  have hDis : Disjoint c.old K := disjoint_left.mpr fun e he hk => c.external_between e (hX hk) (c.Q.joined_of_mem he)
  have hD (u : V c.G) (hu : c.vertex u ∈ c.eligibleShore) :
      (c.G.cut c.A (c.G.component c.inside u)).card + (c.G.cut K (c.G.component c.inside u)).card ≤ 2 := by
    have h := hDegree (c.vertex u) hu
    change (c.Q.cut (c.old ∪ K) {c.vertex u}).card ≤ 2 at h
    have hdis : Disjoint (c.Q.cut c.old {c.vertex u}) (c.Q.cut K {c.vertex u}) :=
      hDis.mono (filter_subset _ _) (filter_subset _ _)
    rw [c.Q.cut_union,card_union_of_disjoint hdis] at h
    rw [← c.block_degree u,← c.cut_at_block K u]
    exact h
  have hCand : K ⊆ c.a.candidates c.i c.A c.C := by
    intro e he
    have hends := (mem_filter.mp (hK he)).2
    have hnx : (c.Q.ends e).1 ≠ (c.Q.ends e).2 := c.Q.forest_ends_ne hForest (mem_union_right _ he)
    have hposL : e ∈ c.Q.cut K {c.vertex (c.G.ends e).1} := (c.Q.mem_cut_iff _ _ _).mpr ⟨he,by
      change ¬ ((c.Q.ends e).1 ∈ {(c.Q.ends e).1} ↔ (c.Q.ends e).2 ∈ {(c.Q.ends e).1})
      simp [Ne.symm hnx]⟩
    have hposR : e ∈ c.Q.cut K {c.vertex (c.G.ends e).2} := (c.Q.mem_cut_iff _ _ _).mpr ⟨he,by
      change ¬ ((c.Q.ends e).1 ∈ {(c.Q.ends e).2} ↔ (c.Q.ends e).2 ∈ {(c.Q.ends e).2})
      simp [hnx]⟩
    rw [c.cut_at_block] at hposL hposR
    have hL := hD (c.G.ends e).1 hends.1
    have hR := hD (c.G.ends e).2 hends.2
    have h1 := card_pos.mpr ⟨e,hposL⟩
    have h2 := card_pos.mpr ⟨e,hposR⟩
    refine mem_filter.mpr ⟨hX he,(c.candidates_end_iff _).mpr ⟨hends.1,?_⟩,(c.candidates_end_iff _).mpr ⟨hends.2,?_⟩⟩ <;>
      rw [c.block_degree] <;> omega
  refine ⟨hCand,c.forest_attachment hForest,fun v hv => ?_⟩
  by_cases he : c.a.eligibleChild c.i v
  · have hSlots (B : Shore c.G) (hB : B ∈ c.a.terminals c.i c.A v) :
        (c.G.cut K B).card ≤ terminalDemandAt c.A B := by
      have hBComp := (mem_filter.mp (mem_filter.mp hB).1).1
      obtain ⟨u,heq⟩ := (c.G.mem_components_iff _ _).mp hBComp
      change c.G.component c.inside u = B at heq
      have huB : u ∈ B := heq ▸ (c.G.mem_component_iff _ _ _).mpr (c.G.joined_refl _ _)
      have hu : c.vertex u ∈ c.eligibleShore := c.in_eligibleShore.mpr
        ⟨v,hv,he,(mem_filter.mp (mem_filter.mp hB).1).2 huB⟩
      have h := hD u hu
      rw [heq] at h
      have hb := (mem_filter.mp hB).2
      unfold terminalDemandAt
      by_cases hcut : c.G.cut c.A B = ∅
      · rw [ite_eq_left hcut]
        omega
      · rw [ite_eq_right hcut]
        have hi := card_pos.mpr (nonempty_iff_ne_empty.mpr hcut)
        omega
    refine ⟨?_,fun B hB => ?_⟩
    · have hsub : c.G.cut K v ⊆ (c.a.terminals c.i c.A v).biUnion (c.G.cut K) := by
        intro e hcut
        obtain ⟨heK,hcross⟩ := (c.G.mem_cut_iff _ _ _).mp hcut
        have hmem {u : V c.G} (hu : u ∈ v)
            (hside : ¬ ((c.G.ends e).1 ∈ c.G.component c.inside u ↔ (c.G.ends e).2 ∈ c.G.component c.inside u))
            (hterm : c.Q.degree c.old (c.vertex u) ≤ 1) : e ∈ (c.a.terminals c.i c.A v).biUnion (c.G.cut K) :=
          mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨c.working_block_from_vertex hv hu,c.block_degree u ▸ hterm⟩,
            (c.G.mem_cut_iff _ _ _).mpr ⟨heK,hside⟩⟩
        have hterm := (mem_filter.mp (hCand heK)).2
        have hu (u : V c.G) : u ∈ c.G.component c.inside u := (c.G.mem_component_iff _ _ _).mpr (c.G.joined_refl _ _)
        by_cases hleft : (c.G.ends e).1 ∈ v
        · have hright : (c.G.ends e).2 ∉ v := fun h => hcross (iff_of_true hleft h)
          have hblock := (mem_filter.mp (c.working_block_from_vertex hv hleft)).2
          exact hmem hleft (fun hh => hright (hblock (hh.mp (hu _)))) ((c.candidates_end_iff _).mp hterm.1).2
        · have hright : (c.G.ends e).2 ∈ v := by by_contra hn; exact hcross (iff_of_false hleft hn)
          have hblock := (mem_filter.mp (c.working_block_from_vertex hv hright)).2
          exact hmem hright (fun hh => hleft (hblock (hh.mpr (hu _)))) ((c.candidates_end_iff _).mp hterm.2).2
      have hp := c.a.eligible_onPaths c.ready.1 c.pre c.age_le c.invariant (mem_filter.mp hv).1 he
      calc
        _ ≤ _ := card_le_card hsub
        _ ≤ ∑ B ∈ c.a.terminals c.i c.A v, (c.G.cut K B).card := card_biUnion_le
        _ ≤ ∑ B ∈ c.a.terminals c.i c.A v, terminalDemandAt c.A B := sum_le_sum hSlots
        _ = 2 := (c.a.terminalDemand_sum c.pre (mem_filter.mp hv).1 hp).1
    · have hh := (mem_filter.mp hB).2
      have hNon : c.G.cut c.A B ≠ ∅ := by intro h; rw [h,card_empty] at hh; contradiction
      have hT : B ∈ c.a.terminals c.i c.A v := mem_filter.mpr ⟨(mem_filter.mp hB).1,hh.trans_le (by omega)⟩
      have h := hSlots B hT
      rwa [terminalDemandAt,ite_eq_right hNon] at h
  · have hcut := c.cut_eligible_disjoint hK hv he
    refine ⟨by simp [hcut],fun B hB => ?_⟩
    have hBV := (mem_filter.mp (mem_filter.mp hB).1).2
    have hf : c.G.cut K B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e heB
      obtain ⟨heK,hc⟩ := (c.G.mem_cut_iff _ _ _).mp heB
      have hs := (mem_filter.mp (hK heK)).2
      have himp (u : V c.G) (hu : c.vertex u ∈ c.eligibleShore) : u ∉ B := by
        intro huB
        obtain ⟨w,hw,hwE,huw⟩ := c.in_eligibleShore.mp hu
        have hne : w ≠ v := fun h => he (h ▸ hwE)
        exact disjoint_left.mp (c.G.components_disjoint c.A w (c.child_component hw) v (c.child_component hv) hne) huw (hBV huB)
      exact hc (iff_of_false (himp _ hs.1) (himp _ hs.2))
    simp [hf]

end WeightedECSS.Graph.Climb.Merger
