module

public import Model
import Solution.Graph.Connectivity
import Solution.Paths.TerminalLinks

/-! The orientation of each free path distributes one unit of terminal demand to each port. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

abbrev FreeComponent (G : Graph) := {C // C ∈ G.components G.free}

lemma vertex_mem_freeComponent (G : Graph) (v : V G) (C : FreeComponent G) :
    v ∈ C.val ↔ G.comp v = C := by
  constructor
  · intro hv
    obtain ⟨u, hu⟩ := (mem_components_iff G _ _).mp C.property
    have hj : G.joined G.free u v := (mem_component_iff G _ _ _).mp (hu.symm ▸ hv)
    apply Subtype.ext
    exact ((component_eq_iff G _ _ _).mpr (joined_symm G hj)).trans hu
  · intro he
    rw [← he]
    exact (mem_component_iff G _ _ _).mpr (joined_refl G _ _)

def portValue (G : Graph) (v : V G) (outgoing b : Bool) : ℝ := by
  classical
  exact if G.degree G.free v = 0 then 1/2 else
    let first := ∀ u ∈ G.terminals (G.component G.free v), v ≤ u
    if decide first == (b == outgoing) then 1 else 0

lemma portValue_eq (G : Graph) {l : ℕ} (s : G.levelState l) (v : V G) (outgoing : Bool) :
    G.port s v outgoing = portValue G v outgoing (s (G.comp v)).2 := by
  classical
  rfl

lemma portValue_sum (G : Graph) (v : V G) (outgoing : Bool) :
    portValue G v outgoing true + portValue G v outgoing false = 1 := by
  classical
  unfold portValue
  by_cases h : G.degree G.free v = 0
  · norm_num [h]
  · simp only [ite_eq_right h]
    cases outgoing <;> cases decide (∀ u ∈ G.terminals (G.component G.free v), v ≤ u) <;> simp

lemma portValue_nonneg_le_one (G : Graph) (v : V G) (d b : Bool) :
    0 ≤ portValue G v d b ∧ portValue G v d b ≤ 1 := by
  classical
  unfold portValue
  split
  · norm_num
  · dsimp only
    split <;> norm_num

lemma portValue_sum_directions (G : Graph) (v : V G) (b : Bool) :
    portValue G v true b + portValue G v false b = 1 := by
  classical
  unfold portValue
  by_cases h : G.degree G.free v = 0
  · norm_num [h]
  · simp only [ite_eq_right h]
    cases b <;> cases decide (∀ u ∈ G.terminals (G.component G.free v), v ≤ u) <;> simp

private lemma degree_zero_component (G : Graph) (u : V G) (h : G.degree G.free u = 0) :
    G.component G.free u = {u} := by
  ext v
  rw [mem_component_iff, mem_singleton]
  constructor
  · intro hv
    have he : G.cut G.free {u} = ∅ := card_eq_zero.mp h
    simpa using ((joined_iff G _ _ _).mp hv {u} he).mp (mem_singleton_self u)
  · rintro rfl
    exact joined_refl G _ _

lemma sum_terminal_demand (G : Graph) (C : FreeComponent G) (hp : G.paths G.free)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) : ∑ v ∈ G.terminals C.val, G.demand v = 2 := by
  classical
  rw [terminals, sum_filter]
  have he (v : V G) : (if G.terminal v then G.demand v else 0) = G.demand v := by
    by_cases h : G.terminal v
    · simp [h]
    · have hz : G.demand v = 0 := Nat.eq_zero_of_not_pos h
      simp [hz]
  simp only [he]
  exact component_demand G C.property hp hloop

/-- Each direction receives one unit of demand under either orientation of a free path. -/
theorem portValue_demand (G : Graph) (C : FreeComponent G) (hp : G.paths G.free)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (d b : Bool) :
    ∑ v ∈ G.terminals C.val, portValue G v d b * G.demand v = 1 := by
  classical
  let S := G.terminals C.val
  have hv (v : V G) (hv : v ∈ S) : G.component G.free v = C.val :=
    congrArg Subtype.val ((vertex_mem_freeComponent G v C).mp ((terminals_spec G).mp hv).1)
  by_cases hzero : ∃ v ∈ S, G.degree G.free v = 0
  · obtain ⟨v, hvt, hz⟩ := hzero
    have hC : C.val = {v} := (hv v hvt).symm.trans (degree_zero_component G v hz)
    have hS : S = {v} := by
      ext u
      simp only [S, terminals_spec, hC, mem_singleton]
      exact ⟨And.left, fun h => ⟨h, h.symm ▸ ((terminals_spec G).mp hvt).2⟩⟩
    change (∑ v ∈ S, _) = _
    rw [hS, sum_singleton]
    norm_num [portValue, demand, hz]
  have hd (v : V G) (ht : v ∈ S) : G.demand v = 1 := by
    have hp₁ := hp.2 v
    have ht₁ : 0 < G.demand v := ((terminals_spec G).mp ht).2
    have hne : G.degree G.free v ≠ 0 := fun h => hzero ⟨v,ht,h⟩
    unfold demand at ht₁ ⊢
    omega
  have hcard : S.card = 2 := by
    have hsum := sum_terminal_demand G C hp hloop
    change (∑ v ∈ S, _) = 2 at hsum
    simpa [sum_congr rfl (fun v hv => hd v hv)] using hsum
  have hpair (u v : V G) (huv : u < v) (hS : S = {u,v}) :
      (∑ v ∈ S, portValue G v d b * G.demand v) = 1 := by
    have hu' : u ∈ S := hS.symm ▸ mem_insert_self _ _
    have hv' : v ∈ S := hS.symm ▸ mem_insert.mpr (Or.inr (mem_singleton_self _))
    have hufirst : ∀ a ∈ G.terminals (G.component G.free u), u ≤ a := by
      rw [hv u hu']
      change ∀ a ∈ S, u ≤ a
      rw [hS]
      simp [huv.le]
    have hvfirst : ¬ (∀ a ∈ G.terminals (G.component G.free v), v ≤ a) := by
      rw [hv v hv']
      exact fun h => (not_le_of_gt huv) (h u hu')
    have hne₁ : G.degree G.free u ≠ 0 := fun h => hzero ⟨u,hu',h⟩
    have hne₂ : G.degree G.free v ≠ 0 := fun h => hzero ⟨v,hv',h⟩
    rw [hS, sum_pair huv.ne, hd u hu', hd v hv']
    simp only [portValue, ite_eq_right hne₁, ite_eq_right hne₂,
      decide_eq_true hufirst, decide_eq_false hvfirst]
    cases d <;> cases b <;> norm_num
  obtain ⟨u,v,huv,hS⟩ := card_eq_two.mp hcard
  rcases lt_or_gt_of_ne huv with h | h
  · exact hpair u v h hS
  · exact hpair v u h (hS.trans (pair_comm _ _))

end BoundedWeights
