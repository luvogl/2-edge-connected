module

public import Solution.Ascending.BandTables
import all Solution.Graph.DenseComponentEncoding
import Solution.Ascending.EligibilityEncoding
import Solution.Graph.ComponentEdges
import Mathlib.Tactic

/-! Count the distinct child components under an arbitrary parent mask. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

private structure CountData where
  G : Graph
  a : Climb G
  j : ℕ
  C : Shore G

private def CountData.input (x : CountData) : Word := frameWord (graphWord x.G) (frameWord (x.a.bandRow x.j) (setWord x.C))

private def CountData.canonical (x : CountData) (v : V x.G) : Prop :=
  x.G.componentRoot (univ \ x.a.rest x.j) v = v ∧ x.a.partAt x.j v ⊆ x.C

private theorem CountData.image_eq (x : CountData) :
    (univ.filter x.canonical).image (x.a.partAt x.j) = x.a.kids x.j x.C := by
    ext S
    constructor
    · rintro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(x.G.mem_components_iff _ _).mpr ⟨v,rfl⟩,(mem_filter.mp hv).2.2⟩
    · intro h
      obtain ⟨hS,hC⟩ := mem_filter.mp h
      obtain ⟨u,hu⟩ := (x.G.mem_components_iff _ _).mp hS
      let v := x.G.componentRoot (univ \ x.a.rest x.j) u
      have hv := x.G.componentRoot_mem (univ \ x.a.rest x.j) u
      have hEq : x.a.partAt x.j v = S := x.G.component_eq_of_mem hS (hu ▸ hv)
      have hRoot : x.G.componentRoot (univ \ x.a.rest x.j) v = v :=
        (componentRoot_fixed_iff _ _ _).mpr (x.G.componentRoot_mem_roots _ _)
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hRoot,hEq.symm ▸ hC⟩,hEq⟩
private theorem CountData.canonical_inj (x : CountData) :
    Set.InjOn (x.a.partAt x.j) (↑(univ.filter x.canonical)) := by
  intro u hu v hv he
  have hr := (x.G.componentRoot_eq_iff (univ \ x.a.rest x.j) u v).mpr
    ((x.G.component_eq_iff (univ \ x.a.rest x.j) u v).mp he)
  exact (mem_filter.mp hu).2.1.symm.trans (hr.trans (mem_filter.mp hv).2.1)

private theorem CountData.card_eq (x : CountData) : (univ.filter x.canonical).card = (x.a.kids x.j x.C).card := by
  rw [← x.image_eq,card_image_of_injOn x.canonical_inj]

private abbrev CountVertex := (x : CountData) × V x.G

private def countVertexWord (v : CountVertex) : Word := frameWord (List.replicate v.2.val true) v.1.input

private def countVertexBit : WordQuery countVertexWord (fun v => [decide (v.1.canonical v.2)]) :=
  let raw := WordQuery.id countVertexWord
  let part := raw.right.right.left.bandPartAt (v := fun v : CountVertex => v.2) raw.left
  let min : WordQuery countVertexWord (fun v => List.replicate (v.1.G.componentRoot (univ \ v.1.a.rest v.1.j) v.2).val true) :=
    part.mapOutput Machine.minimumMaskIndex (fun v => Machine.runs_minimumMaskIndex _ (v.1.G.component_nonempty_at _ _))
  ((min.natValue.eqNat raw.left.natValue).andBit (part.subsetBit raw.right.right.right)).castOutput fun v => by
    simp only [← Bool.decide_and,Fin.val_inj,CountData.canonical]
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private def countChildren : WordQuery CountData.input (fun x => natWord (x.a.kids x.j x.C).card) :=
  let raw := WordQuery.id CountData.input
  let jobs := (raw.left.vertexTicks (G := CountData.G)).pair raw
  ((jobs.writeMask (dataWord := CountData.input) (p := fun x (v : V x.G) => x.canonical v) countVertexBit).maskCard).castOutput
    (fun x => congrArg natWord x.card_eq)

def Machine.bandChildCount : Machine := countChildren.machine

theorem Machine.runs_bandChildCount {G : Graph} (a : Climb G) (j : ℕ) (C : Shore G) :
    Machine.bandChildCount.runs (frameWord (graphWord G) (frameWord (a.bandRow j) (setWord C))) (natWord (a.kids j C).card) :=
  countChildren.runs ⟨G,a,j,C⟩

end WeightedECSS
