module

public import Solution.Ascending.BandParents
public import Solution.Ascending.SiteAccounts
import Solution.Ascending.EligibilityEncoding
import Solution.Graph.ShoreMaskEncoding
import Solution.Machines.FamilyMembership
import Solution.Terminal.ReplayActions
import Mathlib.Tactic

/-! Carry forward surviving flags and install the flags of the saving
mergers selected at this band. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

def bandLargeBit : WordQuery bandVertexWord (fun v => [decide (v.1.x.climb.large v.1.i v.C)]) :=
  let count := bandSiteInput.pipe (siteChildren.reindex BandVertex.siteInput)
  ((WordQuery.const bandVertexWord (natWord largeL)).compareNat count).castOutput fun v => by
    congr 1
    exact decide_eq_decide.mpr (and_iff_right (v.1.x.climb.partAt_mem _ _)).symm

private abbrev FlagChild := (v : BandVertex) × V v.1.x.G

private def flagChildWord (f : FlagChild) : Word := frameWord (List.replicate f.2.val true) (bandVertexWord f.1)

private abbrev FlagChild.part (f : FlagChild) := f.1.1.x.climb.partAt f.1.1.i f.2

private def FlagChild.keeps (f : FlagChild) : Prop :=
  f.part ∈ f.1.1.x.climb.kids f.1.1.i f.1.C ∧ f.part ∈ f.1.1.t.flags f.1.1.i ∧
    (¬ f.1.1.x.climb.large f.1.1.i f.1.C ∨ ¬ f.1.1.x.climb.eligibleChild f.1.1.i f.part)

private def flagChildBit : WordQuery flagChildWord (fun f => [decide f.keeps]) :=
  let raw := WordQuery.id flagChildWord
  let x := raw.right.pipe (bandSiteInput.reindex (fun f : FlagChild => f.1))
  let graph := x.pipe (siteGraph.reindex (fun f : FlagChild => f.1.siteInput))
  let guide := x.pipe (siteGuide.reindex (fun f : FlagChild => f.1.siteInput))
  let parent := x.pipe (siteShore.reindex (fun f : FlagChild => f.1.siteInput))
  let old := x.pipe (siteOldRow.reindex (fun f : FlagChild => f.1.siteInput))
  let next := x.pipe (siteNextRow.reindex (fun f : FlagChild => f.1.siteInput))
  let child := old.bandPartAt (v := fun f : FlagChild => f.2) raw.left
  let flags := raw.right.right.pipe (prefixFlags.reindex (fun f : FlagChild => f.1.1.state))
  let flagged := ((graph.vertexTicks (G := fun f : FlagChild => f.1.1.x.G)).pair
    (child.pair flags)).mapOutput Machine.memberMaskFamily (fun f => Machine.runs_memberMaskFamily f.part _ f.1.1.state.positive)
  let eligible := (graph.pair (guide.pair (child.pair (old.left.pair next.left)))).mapOutput
    Machine.childEligible (fun f => Machine.runs_childEligible f.1.1.x.climb f.1.1.x.g rfl f.1.1.i f.part)
  let large := raw.right.pipe (bandLargeBit.reindex (fun f : FlagChild => f.1))
  ((child.subsetBit parent).andBit (flagged.andBit (large.notBit.orBit eligible.notBit))).castOutput fun f => by
    simp only [← Bool.decide_or,← Bool.decide_and,← decide_not,FlagChild.keeps,Climb.kids,childrenAt,mem_filter]
    congr 1
    apply decide_eq_decide.mpr
    exact and_congr_left (fun _ => (and_iff_right (f.1.1.x.climb.partAt_mem _ _)).symm)

private def oldFlag (v : BandVertex) : Prop :=
  ∃ D ∈ v.1.x.climb.kids v.1.i v.C, D ∈ v.1.t.flags v.1.i ∧
    (¬ v.1.x.climb.large v.1.i v.C ∨ ¬ v.1.x.climb.eligibleChild v.1.i D)

private theorem oldFlag_iff (v : BandVertex) : (∃ u : V v.1.x.G, FlagChild.keeps ⟨v,u⟩) ↔ oldFlag v := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨_,h.1,h.2⟩
  · rintro ⟨D,hD,h⟩
    obtain ⟨u,hu⟩ := v.1.x.G.components_nonempty _ (mem_filter.mp hD).1
    have he := v.1.x.climb.partAt_eq (mem_filter.mp hD).1 hu
    refine ⟨u,?_⟩
    unfold FlagChild.keeps
    change v.1.x.climb.partAt v.1.i u ∈ v.1.x.climb.kids v.1.i v.C ∧
      v.1.x.climb.partAt v.1.i u ∈ v.1.t.flags v.1.i ∧ _
    have hh := he.symm ▸ h.2
    exact ⟨he.symm ▸ hD,he.symm ▸ h.1,hh⟩

private def stillFlagged : WordQuery bandVertexWord (fun v => [decide (oldFlag v)]) :=
  let raw := WordQuery.id bandVertexWord
  let graph := raw.right.pipe (prefixGraph.reindex (fun v : BandVertex => v.1.state))
  ((graph.vertexTicks (G := fun v : BandVertex => v.1.x.G)).pair raw).checkExists
    (dataWord := bandVertexWord) (p := fun v (u : V v.1.x.G) => FlagChild.keeps ⟨v,u⟩) flagChildBit
    |>.castOutput fun v => by
      congr 1
      exact decide_eq_decide.mpr (oldFlag_iff v)

private def newFlag (v : BandVertex) : Prop := v.C ∈ v.1.t.saving v.1.i ∨ oldFlag v

private def newFlagBit : WordQuery bandVertexWord (fun v => [decide (newFlag v)]) :=
  let raw := WordQuery.id bandVertexWord
  let graph := raw.right.pipe (prefixGraph.reindex (fun v : BandVertex => v.1.state))
  let saving := raw.right.pipe (prefixSaving.reindex (fun v : BandVertex => v.1.state))
  let saves := ((graph.vertexTicks (G := fun v : BandVertex => v.1.x.G)).pair
    (bandParentMask.pair saving)).mapOutput Machine.memberMaskFamily (fun v => Machine.runs_memberMaskFamily v.C _ v.1.state.positive)
  (saves.orBit stillFlagged).castOutput fun v => by
    simp only [← Bool.decide_or,newFlag]
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private def flagRepresentative (v : BandVertex) : Prop := v.rep ∧ newFlag v

private theorem flag_representatives (d : ActiveBand) (C : Shore d.x.G) :
    C ∈ d.x.climb.nextFlags d.i (d.t.flags d.i) (d.t.saving d.i) ↔
      ∃ u : V d.x.G, flagRepresentative ⟨d,u⟩ ∧ d.x.climb.partAt (d.i+1) u = C := by
  constructor
  · intro h
    obtain ⟨hC,hFlag⟩ := mem_filter.mp h
    obtain ⟨u,hRep,he⟩ := (d.parent_representative C).mp hC
    exact ⟨u,⟨hRep,by simpa only [newFlag,oldFlag,BandVertex.C,he] using hFlag⟩,he⟩
  · rintro ⟨u,⟨hRep,hFlag⟩,rfl⟩
    exact mem_filter.mpr ⟨d.x.climb.partAt_mem _ _,hFlag⟩

def nextFlagFamily : WordQuery ActiveBand.word (fun d => familyWord (d.x.climb.nextFlags d.i (d.t.flags d.i) (d.t.saving d.i))) :=
  let raw := WordQuery.id ActiveBand.word
  let width := (raw.pipe (prefixGraph.reindex ActiveBand.state)).vertexTicks (G := fun d : ActiveBand => d.x.G)
  let representative := (bandParentRepresentative.andBit newFlagBit).castOutput
    (right := fun v => [decide (flagRepresentative v)]) (fun v => by
      simp only [← Bool.decide_and,flagRepresentative]
      congr 1
      exact decide_eq_decide.mpr Iff.rfl)
  let entry := (representative.choose bandParentMask.frame (WordQuery.const bandVertexWord [])).castOutput
    (right := fun v => if flagRepresentative v then batchEntryWord (setWord v.C) else [])
    (fun v => by by_cases h : flagRepresentative v <;> simp [h])
  (width.pair raw).representedFamily (p := fun d v => flagRepresentative ⟨d,v⟩)
    (s := fun d => d.x.climb.partAt (d.i+1)) width entry flag_representatives
    (fun d _ hu _ hv he => d.parent_rep_injective hu.1 hv.1 he)

end WeightedECSS
