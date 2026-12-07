module

public import Solution.Paths.BlockMembership
import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity

/-! Test induced quotient reachability directly in the original vertex coordinates. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

@[expose] def induceEdges (A : Edges G) (S : Shore G) : Edges G :=
  A.filter fun e => (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S

private lemma joined_induced_component {P X : Edges G} {B : Groups G} {C : Shore G}
    (hBP : B ⊆ G.components P) (hC : C ∈ B) {u v : V G} (hu : u ∈ C) (hv : v ∈ C) :
    G.joined (G.induceEdges (P ∪ X) (B.biUnion id)) u v := by
  apply joined_mono G _ (joined_componentEdges_of_mem G (hBP hC) hu hv)
  intro e he
  obtain ⟨heP,heC⟩ := (mem_componentEdges G).mp he
  exact mem_filter.mpr ⟨mem_union_left _ heP,mem_biUnion.mpr ⟨C,hC,heC⟩,
    mem_biUnion.mpr ⟨C,hC,(componentEnds G (hBP hC) heP).mp heC⟩⟩

private lemma quotientWalk_joined {P X : Edges G} {B : Groups G} {C D : Shore G}
    (hBP : B ⊆ G.components P) (p : (G.quotientGraph X).Walk C D)
    (hSupport : ∀ c ∈ p.support, c ∈ B) {u v : V G} (hu : u ∈ C) (hv : v ∈ D) :
    G.joined (G.induceEdges (P ∪ X) (B.biUnion id)) u v := by
  induction p generalizing u v with
  | nil =>
    exact joined_induced_component G hBP (hSupport _ (by simp)) hu hv
  | @cons C D E a p ih =>
    obtain ⟨_,e,he,b,heC,heD⟩ := a
    have hC : C ∈ B := hSupport C (by simp)
    have hD : D ∈ B := hSupport D (List.mem_cons_of_mem _ p.start_mem_support)
    have h₁ := joined_induced_component G (X := X) hBP hC hu heC
    have h₂ := ih (fun c hc => hSupport c (List.mem_cons_of_mem _ hc)) heD hv
    have hE : e ∈ G.induceEdges (P ∪ X) (B.biUnion id) := by
      have hc : (G.arcEnds (e,b)).1 ∈ B.biUnion id := mem_biUnion.mpr ⟨C,hC,heC⟩
      have hd : (G.arcEnds (e,b)).2 ∈ B.biUnion id := mem_biUnion.mpr ⟨D,hD,heD⟩
      cases b
      · exact mem_filter.mpr ⟨mem_union_right _ he,hc,hd⟩
      · exact mem_filter.mpr ⟨mem_union_right _ he,hd,hc⟩
    have hj : G.joined (G.induceEdges (P ∪ X) (B.biUnion id)) (G.arcEnds (e,b)).1 (G.arcEnds (e,b)).2 := by
      cases b
      · exact joined_of_mem G hE
      · exact joined_symm G (joined_of_mem G hE)
    exact joined_trans G h₁ (joined_trans G hj h₂)

theorem quotientReach_iff_joined {P X : Edges G} {B : Groups G} (hB : B ⊆ G.components P) (u v : V G) :
    G.quotientReach X B (G.component P u) (G.component P v) ↔
      u ∈ B.biUnion id ∧ v ∈ B.biUnion id ∧ G.joined (G.induceEdges (P ∪ X) (B.biUnion id)) u v := by
  classical
  constructor
  · rintro ⟨p,_,hp⟩
    have hu := (mem_component_iff G P u u).mpr (joined_refl G P u)
    have hv := (mem_component_iff G P v v).mpr (joined_refl G P v)
    exact ⟨mem_biUnion.mpr ⟨_,hp _ p.start_mem_support,hu⟩,mem_biUnion.mpr ⟨_,hp _ p.end_mem_support,hv⟩,
      quotientWalk_joined G hB p hp hu hv⟩
  · rintro ⟨hu,hv,hj⟩
    have huB := (mem_biUnion_components_iff G hB u).mp hu
    have hvB := (mem_biUnion_components_iff G hB v).mp hv
    obtain ⟨Z,hZ,huZ,hconn,hclosed⟩ := exists_closed_qConnected G (X := X) huB
    by_cases hvZ : G.component P v ∈ Z
    · exact quotientReach_mono G hZ (exists_quotient_path G hconn huZ hvZ)
    · have hZP : Z ⊆ G.components P := hZ.trans hB
      have hS : G.separates (Z.biUnion id) u v :=
        ⟨(mem_biUnion_components_iff G hZP u).mpr huZ,fun h => hvZ ((mem_biUnion_components_iff G hZP v).mp h)⟩
      obtain ⟨e,he⟩ := hj _ hS
      obtain ⟨hE,hcross⟩ := (mem_cut_iff G _ _ _).mp he
      let a := (G.ends e).1
      let b := (G.ends e).2
      obtain ⟨he',ha,hb⟩ := mem_filter.mp hE
      have haB := (mem_biUnion_components_iff G hB a).mp ha
      have hbB := (mem_biUnion_components_iff G hB b).mp hb
      have hCross : ¬(G.component P a ∈ Z ↔ G.component P b ∈ Z) := by
        rw [← mem_biUnion_components_iff G hZP a,← mem_biUnion_components_iff G hZP b]
        exact hcross
      have hne : G.component P a ≠ G.component P b := fun h => hCross (h ▸ Iff.rfl)
      have heX : e ∈ X := (mem_union.mp he').resolve_left fun h => hne ((component_eq_iff G P a b).mpr (joined_of_mem G h))
      have hAdj : G.adjacent X (G.component P a) (G.component P b) :=
        ⟨hne,e,heX,false,(mem_component_iff G P a a).mpr (joined_refl G P a),
          (mem_component_iff G P b b).mpr (joined_refl G P b)⟩
      exact (hCross ⟨fun h => hclosed _ h _ hbB hAdj,fun h => hclosed _ h _ haB (adjacent_symm G hAdj)⟩).elim

end BoundedWeights.Graph
