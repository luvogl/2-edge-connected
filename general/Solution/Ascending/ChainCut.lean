module

public import Solution.Ascending.LocalCrossings
public import Solution.Ascending.AwayCrossings
import Mathlib.Tactic

/-! Project the local chain tests onto the physical shore in the global
purchase. The long-label test is unchanged by taking the cut. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem fresh_eq_local_cut {t : Trace G} {i : ℕ} (ha : a.valid) (hp : a.prefixOK i (t.entry i))
    (hs : a.bandStep t i) {C S : Shore G} {f : E G}
    (hcut : G.cut (t.bought (i+1)) S = {f})
    (hf : f ∈ G.internal (t.bought (i+1)) C)
    (hex : f ∈ G.exposedBridges a.x (t.bought (i+1)) (a.reserve (i+1) (t.bought (i+1)))) :
    let A := t.entry i
    let P := A ∪ G.internal (t.bought (i+1) \ A) C
    let D := G.unprotected a.x P (a.reserve (i+1) P) (a.external i C)
    a.fresh t i C S = G.cut D S := by
  dsimp only
  refine Subset.antisymm (a.fresh_unprotected_subset ha hp hs hcut hf hex) ?_
  intro e he
  obtain ⟨he,hsep⟩ := (G.mem_cut_iff _ _ _).mp he
  obtain ⟨heX,heA⟩ := mem_sdiff.mp (mem_filter.mp he).1
  refine (G.mem_cut_iff _ _ _).mpr ⟨mem_sdiff.mpr ⟨heX,?_⟩,hsep⟩
  intro heB
  obtain ⟨_,hL,hR⟩ := mem_filter.mp (mem_filter.mp heX).1
  by_cases h : e ∈ t.entry i
  · exact heA (mem_union_left _ h)
  · exact heA (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨heB,h⟩,hL,hR⟩))

theorem cut_longLabels (i : ℕ) (C S : Shore G) (K D : Edges G) :
    G.cut (a.longLabels i C K D) S = a.longLabels i C K (G.cut D S) := by
  ext e
  simp only [longLabels,mem_filter,G.mem_cut_iff]
  tauto

theorem cut_not_long (i : ℕ) (C S : Shore G) (K D : Edges G) :
    G.cut (D \ a.longLabels i C K D) S = G.cut D S \ a.longLabels i C K (G.cut D S) := by
  ext e
  simp only [longLabels,mem_filter,G.mem_cut_iff,mem_sdiff]
  tauto

theorem cut_fresh_chain_tests {t : Trace G} {i : ℕ} (ha : a.valid) (hp : a.prefixOK i (t.entry i))
    (hs : a.bandStep t i) {C S : Shore G} (hc : a.large i C) {f : E G}
    (hcut : G.cut (t.bought (i+1)) S = {f}) (hf : f ∈ G.internal (t.bought (i+1)) C)
    (hex : f ∈ G.exposedBridges a.x (t.bought (i+1)) (a.reserve (i+1) (t.bought (i+1))))
    (hF : (a.fresh t i C S).Nonempty) :
    let A := t.entry i
    let B := t.bought (i+1)
    let F := a.fresh t i C S
    let long := a.longLabels i C (t.connectors i C) F
    G.mass a.x long ≤ (if C ∈ t.saving i then (tinyT : ℝ) else 0) ∧
    ((G.cut A S = ∅ ∧ (F = long ∨ ∃ v ∈ a.kids i C, ∃ w ∈ a.kids i C,
      v ≠ w ∧ a.eligibleChild i v ∧ a.eligibleChild i w ∧
        G.cut B S ∪ (F \ long) ⊆ G.betweenParts v w)) ∨
    ∃ v ∈ a.kids i C, a.eligibleChild i v ∧ (G.cut (G.internal A v) S).Nonempty ∧
      G.proper (S \ v) ∧ G.proper (S ∪ v) ∧ G.away F v ⊆ long) := by
  dsimp only
  let A := t.entry i
  let B := t.bought (i+1)
  let Y := G.internal (B \ A) C
  let K := t.connectors i C
  let D := G.unprotected a.x (A ∪ Y) (a.reserve (i+1) (A ∪ Y)) (a.external i C)
  let F := a.fresh t i C S
  let long := a.longLabels i C K F
  have hstep := hs.2.2.2.2 C hc.1
  rw [ite_eq_left hc] at hstep
  have ht := hstep.2.1.2.2.2.2.2.2
  have hEq : G.cut D S = F := (a.fresh_eq_local_cut ha hp hs hcut hf hex).symm
  have hlocal := a.local_exposed ha hp hs hcut hf hex
  have hf' : (G.cut D S).Nonempty := hEq.symm ▸ hF
  obtain ⟨hm,hc'⟩ := ht S hlocal hf'
  have hm' : G.mass a.x (G.cut (a.longLabels i C K D) S) ≤ (if C ∈ t.saving i then (tinyT : ℝ) else 0) := by
    by_cases hsave : C ∈ t.saving i <;> simpa [hsave,K,D,Y,A,B] using hm
  rw [a.cut_longLabels,hEq] at hm'
  refine ⟨hm',?_⟩
  rcases hc' with ⟨hA,hLong | hBank⟩ | ⟨v,hv,hgood,hsplit,hShore₁,hShore₂,haway⟩
  · left
    refine ⟨hA,Or.inl ?_⟩
    have he : G.cut (D \ a.longLabels i C K D) S = ∅ := hLong
    rw [a.cut_not_long,hEq] at he
    exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) (filter_subset _ _)
  · left
    refine ⟨hA,Or.inr ?_⟩
    obtain ⟨v,hv,w,hw,hne,hvgood,hwgood,hb⟩ := hBank
    refine ⟨v,hv,w,hw,hne,hvgood,hwgood,?_⟩
    have hfy : f ∈ Y := by
      obtain ⟨hfB,hfL,hfR⟩ := mem_filter.mp hf
      have hno : f ∉ A := by
        intro h
        have hs := ((G.mem_cut_iff _ _ _).mp (hcut ▸ mem_singleton_self f)).2
        exact notMem_empty f (hA ▸ (G.mem_cut_iff _ _ _).mpr ⟨h,hs⟩)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hfB,hno⟩,hfL,hfR⟩
    have hCY : G.cut Y S = G.cut B S := (G.cut_of_subset_of_singleton
      ((filter_subset _ _).trans sdiff_subset) hcut hfy).trans hcut.symm
    have hb' : G.cut (Y ∪ (D \ a.longLabels i C K D)) S ⊆ G.betweenParts v w := hb
    rw [cut_union,hCY,a.cut_not_long,hEq] at hb'
    exact hb'
  · right
    refine ⟨v,hv,hgood,hsplit,hShore₁,hShore₂,?_⟩
    intro e he
    have hf' : e ∈ G.away (G.cut D S) v := hEq.symm ▸ he
    have he' : e ∈ a.longLabels i C K D := haway hf'
    refine mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he').2⟩

end WeightedECSS.Graph.Climb
