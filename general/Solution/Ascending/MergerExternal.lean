module

public import Solution.Ascending.BandTables
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Mathlib.Tactic

/-! Read the labels inside the parent whose endpoints belong to distinct old parts. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

theorem Graph.Climb.mem_external_iff {G : Graph} (a : Climb G) (i : ℕ) (C : Shore G) (e : E G)
    (ha : a.valid) (hC : C ∈ a.parts (i+1)) :
    e ∈ a.external i C ↔ e ∈ G.internal (a.now i) C ∧ (G.ends e).2 ∉ a.partAt i (G.ends e).1 := by
  have hcover := a.kids_biUnion ha i C hC
  have hEnds (v : Shore G) (hv : v ∈ a.kids i C) (h : (G.ends e).1 ∈ v) : v = a.partAt i (G.ends e).1 := by
    change v = G.component (univ \ a.rest i) (G.ends e).1
    have hv' : v ∈ G.components (univ \ a.rest i) := (mem_filter.mp hv).1
    obtain ⟨u,rfl⟩ := (G.mem_components_iff _ _).mp hv'
    exact (G.component_eq_iff _ _ _).mpr ((G.mem_component_iff _ _ _).mp h)
  simp only [Climb.external,mem_filter]
  constructor
  · rintro ⟨hI,v,hv,hcut⟩
    refine ⟨hI,?_⟩
    intro hright
    have hj := (G.mem_component_iff _ _ _).mp hright
    obtain ⟨u,hu⟩ := (G.mem_components_iff _ v).mp ((mem_filter.mp hv).1 : v ∈ G.components (univ \ a.rest i))
    have hFlat : G.cut (univ \ a.rest i) v = ∅ := by rw [← hu]; exact G.cut_component _ _
    exact ((G.mem_cut_iff _ _ _).mp hcut).2 ((G.joined_iff _ _ _).mp hj _ hFlat)
  · rintro ⟨hI,hsep⟩
    have he := mem_filter.mp hI
    have hleft : (G.ends e).1 ∈ (a.kids i C).biUnion id := hcover.symm ▸ he.2.1
    obtain ⟨v,hv,hu⟩ := mem_biUnion.mp hleft
    refine ⟨hI,v,hv,(G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,?_⟩⟩
    intro h
    exact hsep (hEnds v hv hu ▸ h.mp hu)

private structure ExternalData where
  G : Graph
  a : Climb G
  i : ℕ
  C : Shore G
  valid : a.valid
  parent : C ∈ a.parts (i+1)

private def ExternalData.word (x : ExternalData) : Word :=
  frameWord (graphWord x.G) (frameWord (setWord x.C)
    (frameWord (setWord (x.a.now x.i)) (x.a.bandRow x.i)))

private abbrev ExternalEdge := (x : ExternalData) × E x.G

private def externalEdgeWord (e : ExternalEdge) : Word := frameWord (List.replicate e.2.val true) e.1.word

private def externalEdgeBit : WordQuery externalEdgeWord (fun e => [decide (e.2 ∈ e.1.a.external e.1.i e.1.C)]) :=
  let raw := WordQuery.id externalEdgeWord
  let vertex := raw.left.endTicks (G := fun e : ExternalEdge => e.1.G) (e := fun e : ExternalEdge => e.2) raw.right.left
  let child := raw.right.right.right.right.bandPartAt (v := fun e : ExternalEdge => (e.1.G.ends e.2).1) vertex.left
  let now := raw.left.maskBit (i := fun e : ExternalEdge => e.2) raw.right.right.right.left
  let inLeft := vertex.left.maskBit (i := fun e : ExternalEdge => (e.1.G.ends e.2).1) raw.right.right.left
  let inRight := vertex.right.maskBit (i := fun e : ExternalEdge => (e.1.G.ends e.2).2) raw.right.right.left
  let joins := vertex.right.maskBit (i := fun e : ExternalEdge => (e.1.G.ends e.2).2) child
  ((now.andBit (inLeft.andBit inRight)).andBit joins.notBit).castOutput fun e => by
    simp only [← Bool.decide_and,← decide_not,e.1.a.mem_external_iff e.1.i e.1.C e.2 e.1.valid e.1.parent,Graph.internal,mem_filter]

private def externalQuery : WordQuery ExternalData.word (fun x => setWord (x.a.external x.i x.C)) :=
  let raw := WordQuery.id ExternalData.word
  ((raw.left.edgeTicks (G := ExternalData.G)).pair raw).writeMask (dataWord := ExternalData.word)
    (p := fun x (e : E x.G) => e ∈ x.a.external x.i x.C) externalEdgeBit |>.castOutput fun x => by congr 1; ext e; simp

def Machine.externalMask : Machine := externalQuery.machine

theorem Machine.runs_externalMask {G : Graph} (a : Climb G) (i : ℕ) (C : Shore G) (ha : a.valid) (hC : C ∈ a.parts (i+1)) :
    Machine.externalMask.runs (frameWord (graphWord G) (frameWord (setWord C) (frameWord (setWord (a.now i)) (a.bandRow i))))
      (setWord (a.external i C)) := externalQuery.runs ⟨G,a,i,C,ha,hC⟩

end WeightedECSS
