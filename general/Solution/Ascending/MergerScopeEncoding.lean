module

public import Solution.Ascending.MergerPathData
import all Solution.Ascending.MergerTables
import all Solution.Ascending.MergerSelectors
import all Solution.Graph.DenseComponentEncoding
import Solution.Ascending.EligibilityEncoding
import Solution.Ascending.WorkingQuotient
import Solution.Graph.ShoreEncoding
import Solution.Machines.FamilyMembership
import Solution.Machines.UnaryLookups
import Mathlib.Tactic

/-! Project the parent and its eligible children into the working graph and its parent restriction. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

private def mergerWorkingGraph : WordQuery WireInput.working (fun x => graphWord x.c.Q) :=
  (WordQuery.id WireInput.working).right.right.right.right.left

private def mergerRoots : WordQuery WireInput.working (fun x => setWord (x.c.G.componentRoots x.c.inside)) :=
  (WordQuery.id WireInput.working).right.right.right.right.right.right

private theorem project_roots_eq (c : Merger) (S : Shore c.G) (hS : c.G.cut c.inside S = ∅) :
    c.G.projectShore (c.G.componentRoots c.inside) S = c.shore S := by
  ext v
  let r := c.G.shoreVertex (c.G.componentRoots c.inside) v
  have hr := c.G.shoreVertex_mem (c.G.componentRoots c.inside) v
  have hv : c.vertex r = v := by
    change c.G.shoreIndex (c.G.componentRoots c.inside) (c.G.componentRoots_pos c.inside c.n_pos) (c.G.componentRoot c.inside r) = v
    rw [(componentRoot_fixed_iff _ _ _).mpr hr,c.G.shoreIndex_shoreVertex]
  change v ∈ c.G.projectShore (c.G.componentRoots c.inside) S ↔ v ∈ c.shore S
  simp only [projectShore,mem_filter,mem_univ,true_and]
  exact (c.a.mem_workingShore_iff c.n_pos hS r).symm.trans (by change c.vertex r ∈ c.shore S ↔ v ∈ c.shore S; rw [hv])

private def mergerScope : WordQuery WireInput.working (fun x => setWord x.c.scope) :=
  (mergerRoots.pair mergerShore).mapOutput Machine.projectShoreMask fun x => by
    simpa only [x.c.project_roots_eq x.c.C x.c.parent_flat] using
      Machine.runs_projectShoreMask x.c.G (x.c.G.componentRoots x.c.inside) x.c.C

private def scopedGraphQuery : WordQuery WireInput.working (fun x => graphWord x.c.scopedGraph) :=
  (mergerWorkingGraph.pair mergerScope).mapOutput Machine.shoreGraphWord (fun x => Machine.runs_shoreGraphWord _ _ x.c.scope_pos)

private def scopedForestQuery : WordQuery WireInput.working (fun x => setWord x.c.scopedForest) :=
  let old := (WordQuery.id WireInput.working).right.left
  mergerWorkingGraph.internalMask (G := fun x : WireInput => x.c.Q) old mergerScope

private def countChildBit : WordQuery mergerVertexWord (fun v => [decide (childRepresentative v.1.c v.2)]) :=
  (childRoot.andBit childWithin).castOutput fun v => by
    simp only [← Bool.decide_and,childRepresentative]
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private def mergerChildren : WordQuery WireInput.working (fun x => familyWord x.c.kids) :=
  let raw := WordQuery.id WireInput.working
  let width := mergerGraph.vertexTicks (G := fun x : WireInput => x.c.G)
  let emit : WordQuery mergerVertexWord (fun v => @ite Word (childRepresentative v.1.c v.2) (Classical.propDecidable _)
      (batchEntryWord (setWord (v.1.c.childAt v.2))) []) :=
    (countChildBit.choose childMask.frame (WordQuery.const mergerVertexWord [])).castOutput
      (fun v => by by_cases h : childRepresentative v.1.c v.2 <;> simp [h])
  (width.pair raw).representedFamily (dataWord := WireInput.working) (p := fun x (v : V x.c.G) => childRepresentative x.c v)
    (s := fun x v => x.c.childAt v) width emit (fun x => childRepresentative_spec x.c) (fun x => childRepresentative_inj x.c)

private def mergerChildCount : WordQuery WireInput.working (fun x => natWord x.c.kids.card) :=
  mergerChildren.mapOutput Machine.readNatWord (fun x => by rw [familyWord_eq]; exact Machine.runs_readNatWord _ _)

private def eligibleRepresentative (c : Merger) (v : V c.G) : Prop := childRepresentative c v ∧ c.a.eligibleChild c.i (c.childAt v)

private def eligibleChildMask : WordQuery mergerVertexWord (fun v => setWord (v.1.c.shore (v.1.c.childAt v.2))) :=
  let roots := (WordQuery.id mergerVertexWord).right.pipe (mergerRoots.reindex fun v : MergerVertex => v.1)
  (roots.pair childMask).mapOutput Machine.projectShoreMask fun v => by
    have hC : v.1.c.childAt v.2 ∈ v.1.c.G.components v.1.c.A := v.1.c.pre.2.2.symm ▸ v.1.c.childAt_mem v.2
    have hf := component_flat (sdiff_subset (s := v.1.c.A) (t := v.1.c.old)) hC
    simpa only [Function.comp_def,v.1.c.project_roots_eq (v.1.c.childAt v.2) hf] using
      Machine.runs_projectShoreMask v.1.c.G (v.1.c.G.componentRoots v.1.c.inside) (v.1.c.childAt v.2)

private def restrictedChildMask : WordQuery mergerVertexWord (fun v => setWord (v.1.c.project (v.1.c.shore (v.1.c.childAt v.2)))) :=
  let scope := (WordQuery.id mergerVertexWord).right.pipe (mergerScope.reindex fun v : MergerVertex => v.1)
  (scope.pair eligibleChildMask).mapOutput Machine.projectShoreMask
    (fun v => Machine.runs_projectShoreMask v.1.c.Q v.1.c.scope (v.1.c.shore (v.1.c.childAt v.2)))

private theorem eligible_representative_spec (c : Merger) (S : Shore c.Q) : S ∈ c.eligible ↔
    ∃ v, eligibleRepresentative c v ∧ c.shore (c.childAt v) = S := by
  simp only [mem_image,mem_filter,Climb.eligibleKids,childRepresentative_spec,eligibleRepresentative]
  constructor
  · rintro ⟨_,⟨⟨v,hv,rfl⟩,he⟩,rfl⟩
    exact ⟨v,⟨hv,he⟩,rfl⟩
  · rintro ⟨v,⟨hv,he⟩,rfl⟩
    exact ⟨c.childAt v,⟨⟨v,hv,rfl⟩,he⟩,rfl⟩

private theorem restricted_representative_spec (c : Merger) (S : Shore c.scopedGraph) : S ∈ c.scopedEligible ↔
    ∃ v, eligibleRepresentative c v ∧ c.project (c.shore (c.childAt v)) = S := by
  rw [show c.scopedEligible = c.eligible.image c.project from rfl,mem_image]
  exact ⟨fun ⟨U,hU,he⟩ => by
    obtain ⟨v,hv,rfl⟩ := (eligible_representative_spec c U).mp hU
    exact ⟨v,hv,he⟩,fun ⟨v,hv,he⟩ => ⟨_,(eligible_representative_spec c _).mpr ⟨v,hv,rfl⟩,he⟩⟩

private theorem eligible_representative_inj (c : Merger) : Set.InjOn (c.shore ∘ c.childAt) {v | eligibleRepresentative c v} := by
  intro u hu v hv he
  refine c.childRepresentative_inj hu.1 hv.1 ?_
  exact c.a.workingShore_injOn c.i c.A c.n_pos (c.pre.2.2.symm ▸ c.childAt_mem u) (c.pre.2.2.symm ▸ c.childAt_mem v) he

private theorem restricted_representative_inj (c : Merger) : Set.InjOn (c.project ∘ c.shore ∘ c.childAt) {v | eligibleRepresentative c v} := by
  intro u hu v hv he
  apply c.eligible_representative_inj hu hv
  have hS (z : V c.G) (hz : eligibleRepresentative c z) : c.shore (c.childAt z) ⊆ c.scope := image_subset_image hz.1.2
  ext q
  by_cases hq : q ∈ c.scope
  · have hh := congrArg (fun D : Shore c.scopedGraph => c.projectVertex q ∈ D) he
    simpa only [Function.comp_def,projectShore,mem_filter,mem_univ,true_and,c.Q.shoreVertex_shoreIndex c.scope c.scope_pos hq] using hh.to_iff
  · exact iff_of_false (fun h => hq (hS u hu h)) (fun h => hq (hS v hv h))

private def eligibleRepresentativeBit : WordQuery mergerVertexWord (fun v => [decide (eligibleRepresentative v.1.c v.2)]) :=
  (countChildBit.andBit childEligible).castOutput fun _ => by
    simp only [← Bool.decide_and,eligibleRepresentative]
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private def mergerEligible : WordQuery WireInput.working (fun x => familyWord x.c.eligible) :=
  let count := mergerGraph.vertexTicks (G := fun x : WireInput => x.c.G)
  let width := mergerWorkingGraph.vertexTicks (G := fun x : WireInput => x.c.Q)
  let emit : WordQuery mergerVertexWord (fun v => @ite Word (eligibleRepresentative v.1.c v.2) (Classical.propDecidable _)
      (batchEntryWord (setWord (v.1.c.shore (v.1.c.childAt v.2)))) []) :=
    (eligibleRepresentativeBit.choose eligibleChildMask.frame (WordQuery.const mergerVertexWord [])).castOutput
      (fun v => by by_cases h : eligibleRepresentative v.1.c v.2 <;> simp [h])
  (count.pair (WordQuery.id WireInput.working)).representedFamily (dataWord := WireInput.working)
    (p := fun x (v : V x.c.G) => eligibleRepresentative x.c v) (s := fun x v => x.c.shore (x.c.childAt v)) width emit
    (fun x => eligible_representative_spec x.c) (fun x => eligible_representative_inj x.c)

private def scopedEligibleQuery : WordQuery WireInput.working (fun x => familyWord x.c.scopedEligible) :=
  let count := mergerGraph.vertexTicks (G := fun x : WireInput => x.c.G)
  let width := scopedGraphQuery.vertexTicks (G := fun x : WireInput => x.c.scopedGraph)
  let emit : WordQuery mergerVertexWord (fun v => @ite Word (eligibleRepresentative v.1.c v.2) (Classical.propDecidable _)
      (batchEntryWord (setWord (v.1.c.project (v.1.c.shore (v.1.c.childAt v.2))))) []) :=
    (eligibleRepresentativeBit.choose restrictedChildMask.frame (WordQuery.const mergerVertexWord [])).castOutput
      (fun v => by by_cases h : eligibleRepresentative v.1.c v.2 <;> simp [h])
  (count.pair (WordQuery.id WireInput.working)).representedFamily (dataWord := WireInput.working)
    (p := fun x (v : V x.c.G) => eligibleRepresentative x.c v) (s := fun x v => x.c.project (x.c.shore (x.c.childAt v))) width emit
    (fun x => restricted_representative_spec x.c) (fun x => restricted_representative_inj x.c)

private def mergerSave : WordQuery WireInput.working (fun x => [decide x.c.save]) :=
  let raw := WordQuery.id WireInput.working
  let marks := raw.left.right.right.right.right.right.right.right
  let width := mergerGraph.vertexTicks (G := fun x : WireInput => x.c.G)
  (width.pair (mergerShore.pair marks)).mapOutput Machine.memberMaskFamily
    (fun x => Machine.runs_memberMaskFamily x.c.C (x.c.t.saving x.c.i) x.c.n_pos)

end WeightedECSS.Graph.Climb.Merger
