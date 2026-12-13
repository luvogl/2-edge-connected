module

public import Solution.Ascending.BandTables
import Solution.Graph.Connectivity
import Solution.Optimization.RationalQueries
import Solution.Ascending.GuideMasks
import Mathlib.Tactic

/-! Read the reserve from past internal labels, then identify the exposed bridges by deletion. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

theorem Graph.Climb.mem_reserve_iff {G : Graph} (a : Climb G) (i : ℕ) (A : Edges G) (e : E G) :
    e ∈ a.reserve i A ↔ e ∉ A ∧ ∃ j : Fin i, e ∈ a.now j.val ∧ (G.ends e).2 ∈ a.partAt j.val (G.ends e).1 := by
  simp only [Climb.reserve,mem_sdiff,mem_biUnion,mem_range]
  constructor
  · rintro ⟨⟨j,hj,h⟩,hne⟩
    change ∃ v ∈ G.components (univ \ a.rest j), e ∈ G.internal (a.now j) v at h
    obtain ⟨v,hv,he⟩ := h
    obtain ⟨u,rfl⟩ := (G.mem_components_iff _ _).mp hv
    obtain ⟨hin,h₀,h₁⟩ := mem_filter.mp he
    exact ⟨hne,⟨j,hj⟩,hin,(G.mem_component_iff _ _ _).mpr
      (G.joined_trans (G.joined_symm ((G.mem_component_iff _ _ _).mp h₀)) ((G.mem_component_iff _ _ _).mp h₁))⟩
  · rintro ⟨hne,j,hnow,hpart⟩
    refine ⟨⟨j.val,j.isLt,a.partAt j.val (G.ends e).1,?_,?_⟩,hne⟩
    · exact (G.mem_components_iff _ _).mpr ⟨(G.ends e).1,rfl⟩
    · exact mem_filter.mpr ⟨hnow,(G.mem_component_iff _ _ _).mpr (G.joined_refl _ _),hpart⟩

private structure ReserveData where
  G : Graph
  a : Climb G
  i : ℕ
  A : Edges G

private def ReserveData.context (x : ReserveData) : Word :=
  frameWord (graphWord x.G) (frameWord (setWord x.A)
    (frameWord (List.replicate x.i true) (x.a.bandTable (x.i+2))))

private abbrev ReserveEdge := (x : ReserveData) × E x.G

private def reserveEdgeWord (e : ReserveEdge) : Word := frameWord (List.replicate e.2.val true) e.1.context

private abbrev ReservePast := (e : ReserveEdge) × Fin e.1.i

private def reservePastWord (p : ReservePast) : Word := frameWord (List.replicate p.2.val true) (reserveEdgeWord p.1)

private def reservePastBit : WordQuery reservePastWord (fun p => [decide
    (p.1.2 ∈ p.1.1.a.now p.2.val ∧ (p.1.1.G.ends p.1.2).2 ∈ p.1.1.a.partAt p.2.val (p.1.1.G.ends p.1.2).1)]) :=
  let raw := WordQuery.id reservePastWord
  let e := raw.right.left
  let graph := raw.right.right.left
  let table := raw.right.right.right.right.right
  let endpoints := e.endTicks (G := fun p : ReservePast => p.1.1.G) (e := fun p : ReservePast => p.1.2) graph
  let past := table.bandRowAt (j := fun p : ReservePast => p.2.val) (by intro p; have := p.2.isLt; omega) raw.left
  let labels := table.bandNowAt (j := fun p : ReservePast => p.2.val) (by intro p; have := p.2.isLt; omega) raw.left
  ((e.maskBit (i := fun p => p.1.2) labels).andBit
    (endpoints.right.maskBit (i := fun p => (p.1.1.G.ends p.1.2).2) (past.bandPartAt endpoints.left))).castOutput
      (fun p => by simp only [Bool.decide_and])

private def reserveEdgeBit : WordQuery reserveEdgeWord (fun e => [decide (e.2 ∈ e.1.a.reserve e.1.i e.1.A)]) :=
  let raw := WordQuery.id reserveEdgeWord
  let visited := (raw.right.right.right.left.pair raw).checkExists (dataWord := reserveEdgeWord)
    (p := fun e (j : Fin e.1.i) => e.2 ∈ e.1.a.now j.val ∧ (e.1.G.ends e.2).2 ∈ e.1.a.partAt j.val (e.1.G.ends e.2).1) reservePastBit
  let bought := raw.left.maskBit (i := fun e => e.2) raw.right.right.left
  (bought.notBit.andBit visited).castOutput fun e => by
    simp only [e.1.a.mem_reserve_iff,Bool.decide_and,decide_not]

private def reserveQuery : WordQuery ReserveData.context (fun x => setWord (x.a.reserve x.i x.A)) :=
  let raw := WordQuery.id ReserveData.context
  ((raw.left.edgeTicks (G := ReserveData.G)).pair raw).writeMask (dataWord := ReserveData.context)
    (p := fun x (e : E x.G) => e ∈ x.a.reserve x.i x.A) reserveEdgeBit |>.castOutput fun x => by congr 1; ext e; simp

def Machine.reserveMask : Machine := reserveQuery.machine

theorem Machine.runs_reserveMask {G : Graph} (a : Climb G) (i : ℕ) (A : Edges G) :
    Machine.reserveMask.runs (frameWord (graphWord G) (frameWord (setWord A)
      (frameWord (List.replicate i true) (a.bandTable (i+2))))) (setWord (a.reserve i A)) := reserveQuery.runs ⟨G,a,i,A⟩

private structure ExposedData where
  G : Graph
  g : Guide G
  A : Edges G
  R : Edges G

private def ExposedData.context (x : ExposedData) : Word :=
  frameWord (graphWord x.G) (frameWord (guideWord x.g) (frameWord (setWord x.A) (setWord x.R)))

private abbrev ExposedEdge := (x : ExposedData) × E x.G

private def exposedEdgeWord (e : ExposedEdge) : Word := frameWord (List.replicate e.2.val true) e.1.context

private def exposedEdgeBit : WordQuery exposedEdgeWord (fun e => [decide (e.2 ∈ e.1.G.exposedBridges (realPoint e.1.g) e.1.A e.1.R)]) :=
  let raw := WordQuery.id exposedEdgeWord
  let graph := raw.right.left
  let A := raw.right.right.right.left
  let R := raw.right.right.right.right
  let Adelete := A.eraseBit (f := fun e => e.2) raw.left
  let components := graph.componentMasks (G := fun e : ExposedEdge => e.1.G) Adelete
  let ends := raw.left.endTicks (G := fun e : ExposedEdge => e.1.G) (e := fun e : ExposedEdge => e.2) graph
  let shore := ends.left.batchLookup (i := fun e => (e.1.G.ends e.2).1)
    (record := fun e u => setWord (e.1.G.component (e.1.A.erase e.2) u)) components
  let separate := (ends.right.maskBit (i := fun e => (e.1.G.ends e.2).2) shore).notBit
  let cut := graph.cutMask (G := fun e => e.1.G) R shore
  let mass : WordQuery exposedEdgeWord (fun e => ratWord (e.1.G.cost e.1.g
      (e.1.G.cut e.1.R (e.1.G.component (e.1.A.erase e.2) (e.1.G.ends e.2).1)))) :=
    (cut.pair raw.right.right.left).mapOutput Machine.maskedGuideSum (fun e => Machine.runs_maskedGuideSum e.1.g _)
  (((raw.left.maskBit (i := fun e => e.2) A).andBit separate).andBit
    (mass.lessRat (WordQuery.const exposedEdgeWord (ratWord rho)))).castOutput fun e => by
      have hm (W : Edges e.1.G) : (e.1.G.cost e.1.g W : ℝ) = e.1.G.mass (realPoint e.1.g) W := by
        simp [Graph.cost,Graph.mass,realPoint,Rat.cast_sum]
      simp only [← Bool.decide_and,← decide_not,exposedBridges,mem_filter,Graph.bridge,
        Graph.mem_component_iff,← hm,Rat.cast_lt]
      congr 1
      apply decide_eq_decide.mpr
      tauto

private def exposedQuery : WordQuery ExposedData.context (fun x => setWord (x.G.exposedBridges (realPoint x.g) x.A x.R)) :=
  let raw := WordQuery.id ExposedData.context
  ((raw.left.edgeTicks (G := ExposedData.G)).pair raw).writeMask (dataWord := ExposedData.context)
    (p := fun x (e : E x.G) => e ∈ x.G.exposedBridges (realPoint x.g) x.A x.R) exposedEdgeBit |>.castOutput fun x => by congr 1; ext e; simp

def Machine.exposedBridgeMask : Machine := exposedQuery.machine

theorem Machine.runs_exposedBridgeMask (G : Graph) (g : Guide G) (A R : Edges G) :
    Machine.exposedBridgeMask.runs (frameWord (graphWord G) (frameWord (guideWord g) (frameWord (setWord A) (setWord R))))
      (setWord (G.exposedBridges (realPoint g) A R)) := exposedQuery.runs ⟨G,g,A,R⟩

end WeightedECSS
