module

public import Solution.Graph.ShoreEncoding
public import Solution.Paths.MixedCertificate
import all Solution.Graph.ShoreGraph
import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Solution.Graph.CutSums
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.QueryFields
import Mathlib.Tactic

/-! Apply the mixed certificate inside one merger and count only its components. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem supported_component_subset {C : Shore G} {P : Edges G} (hP : P ⊆ G.internal univ C)
    {u : V G} (hu : u ∈ C) : G.component P u ⊆ C := by
  intro v hv
  have hCut : G.cut P C = ∅ := (G.cut_eq_empty_iff _ _).mpr fun e he =>
    iff_of_true (mem_filter.mp (hP he)).2.1 (mem_filter.mp (hP he)).2.2
  exact ((G.joined_iff _ _ _).mp ((G.mem_component_iff _ _ _).mp hv) C hCut).mp hu

theorem shoreGraph_component_image (C : Shore G) (hn : 0 < C.card) {P : Edges G}
    (hP : P ⊆ G.internal univ C) (u : Fin C.card) :
    G.liftShore C ((G.shoreGraph C hn).component P u) = G.component P (G.shoreVertex C u) := by
  ext v
  by_cases hv : v ∈ C
  · rw [G.mem_liftShore_iff C hn hv,(G.shoreGraph C hn).mem_component_iff,G.mem_component_iff]
    conv_lhs => rw [← G.shoreIndex_shoreVertex C hn u]
    exact G.shoreGraph_joined C hn hP (G.shoreVertex_mem C u) hv
  · have hnL : v ∉ G.liftShore C ((G.shoreGraph C hn).component P u) := fun h => by
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact hv (G.shoreVertex_mem C i)
    exact iff_of_false hnL (fun h => hv (G.supported_component_subset hP (G.shoreVertex_mem C u) h))

theorem shoreGraph_components_card (C : Shore G) (hn : 0 < C.card) {P : Edges G}
    (hP : P ⊆ G.internal univ C) : ((G.shoreGraph C hn).components P).card = (G.bankChildren P C).card := by
  let Q := G.shoreGraph C hn
  let f : Shore Q ↪ Shore G := ⟨G.liftShore C,map_injective (G.shoreVertex C)⟩
  have he : (Q.components P).map f = G.bankChildren P C := by
    ext D
    constructor
    · rintro h
      obtain ⟨Z,hZ,rfl⟩ := mem_map.mp h
      obtain ⟨u,rfl⟩ := (Q.mem_components_iff _ _).mp hZ
      have hh := G.shoreGraph_component_image C hn hP u
      change G.liftShore C (Q.component P u) ∈ G.bankChildren P C
      rw [hh]
      exact mem_filter.mpr ⟨(G.mem_components_iff _ _).mpr ⟨_,rfl⟩,
        G.supported_component_subset hP (G.shoreVertex_mem C u)⟩
    · intro h
      obtain ⟨hD,hC⟩ := mem_filter.mp h
      obtain ⟨u,hu⟩ := G.components_nonempty P hD
      have hU := G.component_eq_of_mem hD hu
      let i := G.shoreIndex C hn u
      refine mem_map.mpr ⟨Q.component P i,(Q.mem_components_iff _ _).mpr ⟨i,rfl⟩,?_⟩
      change G.liftShore C (Q.component P i) = D
      rwa [G.shoreGraph_component_image C hn hP,G.shoreVertex_shoreIndex C hn (hC hu)]
  rw [← he,card_map]

end WeightedECSS.Graph

namespace WeightedECSS.Bank

private structure ScopedInput where
  graph : Graph
  scope : Shore graph
  paths : Edges graph
  labels : Edges graph
  positive : 0 < scope.card

private def ScopedInput.word (a : ScopedInput) : Word :=
  frameWord (graphWord a.graph) (frameWord (setWord a.scope) (frameWord (setWord a.paths) (setWord a.labels)))

private def prepareScoped : WordQuery ScopedInput.word
    (fun a => graphWord (a.graph.shoreGraph a.scope a.positive) ++ setWord a.paths ++ setWord a.labels ++
      familyWord (∅ : Finset (Finset (Fin a.scope.card)))) :=
  let raw := WordQuery.id ScopedInput.word
  let graph := (raw.left.pair raw.right.left).mapOutput Machine.shoreGraphWord (fun a =>
    Machine.runs_shoreGraphWord a.graph a.scope a.positive)
  let family : WordQuery ScopedInput.word (fun a => familyWord (∅ : Finset (Finset (Fin a.scope.card)))) :=
    (WordQuery.const ScopedInput.word (natWord 0)).castOutput fun a => by simp [familyWord,listWord]
  ((graph.append raw.right.right.left).append raw.right.right.right).append family

private theorem scoped_mixed_certificate : ∃ M : Machine, ∀ (G : Graph) (C : Shore G) (P X : Edges G)
    (hn : 0 < C.card), P ⊆ G.internal univ C → X ⊆ G.internal univ C →
    G.paths P → G.betweenChildren P X →
    ∃ H ⊆ X, M.runs (ScopedInput.word ⟨G,C,P,X,hn⟩) (setWord H) ∧
      H.card ≤ 4*(G.bankChildren P C).card ∧ ∀ e ∈ X \ H, G.protectedLabel (P ∪ H) e := by
  obtain ⟨M,hM⟩ := mixed_certificate
  refine ⟨prepareScoped.machine.compose M,?_⟩
  intro G C P X hn hP hX hp hx
  let Q := G.shoreGraph C hn
  have hBetween : Q.betweenChildren P X := by
    intro e he h
    obtain ⟨hu,hv⟩ := G.supports_ends hX he
    exact hx e he ((G.shoreGraph_joined C hn hP hu hv).mp h)
  obtain ⟨H,hHX,hRun,hCost,hProtected⟩ := hM Q P X ∅ (G.shoreGraph_paths C hn hP hp) hBetween
    (empty_subset _) (by simp)
  have hBudget : H.card ≤ 4*(G.bankChildren P C).card := by
    simpa only [Q,card_empty,Nat.mul_zero,zero_add,sdiff_empty,G.shoreGraph_components_card C hn hP] using hCost
  refine ⟨H,hHX,Machine.runs_compose _ _ _ _ _ (prepareScoped.runs ⟨G,C,P,X,hn⟩) hRun,hBudget,?_⟩
  intro e he
  obtain ⟨hu,hv⟩ := G.supports_ends hX (mem_sdiff.mp he).1
  apply (G.shoreGraph_robust C hn (union_subset hP (hHX.trans hX)) hu hv).mp
  exact hProtected e he

end WeightedECSS.Bank
