module

public import Solution.Ascending.PrefixEncoding
public import Solution.Ascending.SiteEncoding
import all Solution.Ascending.BandChildCount
import all Solution.Graph.DenseComponentEncoding
import Solution.Graph.ShoreMaskEncoding
public import Solution.Terminal.ReplayActions
import Mathlib.Tactic

/-! Visit each parent component once, using its least vertex as the
representative, and form the input to its local purchase. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

structure ActiveBand where
  state : PrefixInput
  ready : state.x.climb.ready state.t state.i

abbrev ActiveBand.x (d : ActiveBand) := d.state.x
abbrev ActiveBand.i (d : ActiveBand) := d.state.i
abbrev ActiveBand.t (d : ActiveBand) := d.state.t

@[expose] def ActiveBand.word (d : ActiveBand) : Word := d.state.word

abbrev BandVertex := (d : ActiveBand) × V d.x.G

@[expose] def bandVertexWord (v : BandVertex) : Word := frameWord (List.replicate v.2.val true) v.1.word

abbrev BandVertex.C (v : BandVertex) := v.1.x.climb.partAt (v.1.i+1) v.2

@[reducible, expose] def BandVertex.siteInput (v : BandVertex) : SiteInput :=
  ⟨v.1.x,⟨v.1.i,v.1.ready.2.2.1⟩,v.1.t,v.C,v.1.ready,v.1.x.climb.partAt_mem _ _⟩

def bandParentRow : WordQuery ActiveBand.word (fun d => d.x.climb.bandRow (d.i+1)) :=
  let raw := WordQuery.id ActiveBand.word
  let idx := raw.pipe (prefixIndex.reindex ActiveBand.state)
  let table := raw.pipe (prefixBands.reindex ActiveBand.state)
  table.bandRowAt (G := fun d : ActiveBand => d.x.G) (a := fun d : ActiveBand => d.x.climb)
    (j := fun d : ActiveBand => d.i+1) (fun d => Nat.lt_succ_self _) idx.nextTicks

def bandParentMask : WordQuery bandVertexWord (fun v => setWord v.C) :=
  let raw := WordQuery.id bandVertexWord
  (raw.right.pipe (bandParentRow.reindex (fun v : BandVertex => v.1))).bandPartAt
    (v := fun v : BandVertex => v.2) raw.left

def bandSiteInput : WordQuery bandVertexWord (fun v => v.siteInput.word) :=
  let raw := WordQuery.id bandVertexWord
  let state := raw.right
  let entry := state.pipe (prefixEntry.reindex (fun v : BandVertex => v.1.state))
  state.left.pair (state.right.left.pair (bandParentMask.pair entry))

@[expose] def BandVertex.rep (v : BandVertex) : Prop :=
  v.1.x.G.componentRoot (univ \ v.1.x.climb.rest (v.1.i+1)) v.2 = v.2

def bandParentRepresentative : WordQuery bandVertexWord (fun v => [decide v.rep]) :=
  let idx := (WordQuery.id bandVertexWord).left
  let min : WordQuery bandVertexWord
      (fun v => List.replicate (v.1.x.G.componentRoot (univ \ v.1.x.climb.rest (v.1.i+1)) v.2).val true) :=
    bandParentMask.mapOutput Machine.minimumMaskIndex (fun v => Machine.runs_minimumMaskIndex _
      (v.1.x.G.component_nonempty_at _ _))
  (min.natValue.eqNat idx.natValue).castOutput fun v => by
    simp only [Fin.val_inj,BandVertex.rep]
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

theorem ActiveBand.parent_representative (d : ActiveBand) (C : Shore d.x.G) :
    C ∈ d.x.climb.parts (d.i+1) ↔ ∃ v : V d.x.G, BandVertex.rep ⟨d,v⟩ ∧
      d.x.climb.partAt (d.i+1) v = C := by
  let F := (univ : Edges d.x.G) \ d.x.climb.rest (d.i+1)
  constructor
  · intro hC
    obtain ⟨v,hv⟩ := d.x.G.components_nonempty F hC
    let u := d.x.G.componentRoot F v
    have hu : u ∈ C := (d.x.climb.partAt_eq hC hv) ▸ d.x.G.componentRoot_mem F v
    exact ⟨u,(componentRoot_fixed_iff _ _ _).mpr (d.x.G.componentRoot_mem_roots F v),
      d.x.climb.partAt_eq hC hu⟩
  · rintro ⟨v,_,rfl⟩
    exact d.x.climb.partAt_mem _ _

theorem ActiveBand.parent_rep_injective (d : ActiveBand) :
    Set.InjOn (d.x.climb.partAt (d.i+1)) {v | BandVertex.rep ⟨d,v⟩} := by
  intro u hu v hv he
  let F := (univ : Edges d.x.G) \ d.x.climb.rest (d.i+1)
  have hr := (d.x.G.componentRoot_eq_iff F u v).mpr ((d.x.G.component_eq_iff F u v).mp he)
  exact (show d.x.G.componentRoot F u = u from hu).symm.trans
    (hr.trans (show d.x.G.componentRoot F v = v from hv))

end WeightedECSS
