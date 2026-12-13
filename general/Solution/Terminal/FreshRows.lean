module

public import Solution.Terminal.PrimitiveRows
public import Solution.Ascending.AwayCrossings
import Solution.Ascending.SmallCertificates
import Mathlib.Tactic

/-! Read the three forms of a fresh penalty as an ordinary row combination.
The coverage assumptions allow the same row to be replayed after a reset. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem evalPenalty_sorted (D : Edges G) (cs : List (Shore G)) (x : Point G) :
    G.evalPenalty ⟨D.sort (· ≤ ·),cs⟩ x = G.mass x D +
      (cs.map fun S => G.mass x (G.cut univ S) - 2).sum := by
  have h : ((D.sort (· ≤ ·)).map x).sum = G.mass x D := by
    change (Multiset.map x ((D.sort (· ≤ ·) : List (E G)) : Multiset (E G))).sum = _
    rw [Finset.sort_eq]
    rfl
  simp only [evalPenalty,h]

theorem shifted_generated {S v : Shore G} {D L : Edges G} {P : Penalty G}
    (hP : Climb.shifted S v D P) (hcover : G.away (G.cut univ S) v ⊆ L ∪ G.away D v) :
    G.generated 2 (fun x => G.mass x L + G.evalPenalty P x - 1) := by
  obtain ⟨hv,hl,hr,rfl⟩ := hP
  have h := G.generated_congr (G.generated_shift_row S v hv hl hr) (fun x =>
    add_sub_assoc (G.mass x (G.away (G.cut univ S) v)) _ _)
  apply G.generated_congr (G.generated_cover_mass h hcover)
  intro x
  simp only [evalPenalty_sorted,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  ring

namespace Climb

variable {G : Graph} (a : Climb G)

theorem fresh_generated {t : Trace G} {i : ℕ} {C S : Shore G} {f : E G} {P : Penalty G} {L : Edges G}
    (hc : a.large i C) (hcut : G.cut (t.bought (i+1)) S = {f})
    (hP : a.freshPenalty t i C S P)
    (hbase : G.cut (t.entry i) S = ∅ → (G.cut univ S).erase f ⊆ L ∪ a.fresh t i C S)
    (hshift : ∀ v ∈ a.kids i C, (G.cut (G.internal (t.entry i) v) S).Nonempty →
      G.away (G.cut univ S) v ⊆ L ∪ G.away (a.fresh t i C S) v) :
    G.generated 2 (fun x => G.mass x L + G.evalPenalty P x - 1) := by
  let D := a.fresh t i C S
  let long := a.longLabels i C (t.connectors i C) D
  have hf : f ∈ G.cut univ S := G.cut_mono (subset_univ _) S (hcut ▸ mem_singleton_self f)
  change (if G.cut (t.entry i) S = ∅ then _ else _) at hP
  by_cases hold : G.cut (t.entry i) S = ∅
  · rw [ite_eq_left hold] at hP
    by_cases hD : D = long
    · have hD' : a.fresh t i C S = a.longLabels i C (t.connectors i C) (a.fresh t i C S) := hD
      rw [ite_eq_left hD'] at hP
      have hb := hbase hold
      change _ ⊆ L ∪ D at hb
      rw [hD] at hb
      have h := G.generated_congr (G.generated_basic_row S (G.proper_of_cut_nonempty ⟨f,hf⟩) hf)
        (fun x => sub_eq_add_neg (G.mass x ((G.cut univ S).erase f)) 1)
      apply G.generated_congr (G.generated_cover_mass h hb)
      intro x
      rw [hP,evalPenalty_sorted]
      simp only [List.map_nil,List.sum_nil,add_zero]
      ring
    · have hD' : a.fresh t i C S ≠ a.longLabels i C (t.connectors i C) (a.fresh t i C S) := hD
      rw [ite_eq_right hD'] at hP
      obtain ⟨v,hv,w,hw,hvS,hwS,_,_,hu,hbank,hP⟩ := hP
      have hvw : Disjoint v w := disjoint_left.mpr fun u hu hv => disjoint_left.mp hwS hv (hvS hu)
      have hn : 2 ≤ (a.kids i C).card := by
        have hl : 2 ≤ largeL := by norm_num [largeL]
        exact hl.trans hc.2.le
      have hcover : G.cut univ S ⊆ (L ∪ long) ∪ G.betweenParts v w := by
        intro e he
        by_cases hef : e = f
        · exact mem_union_right _ (hbank (mem_union_left _ (hcut ▸ mem_singleton.mpr hef)))
        · rcases mem_union.mp (hbase hold (mem_erase.mpr ⟨hef,he⟩)) with h | h
          · exact mem_union_left _ (mem_union_left _ h)
          · by_cases hel : e ∈ long
            · exact mem_union_left _ (mem_union_right _ hel)
            · exact mem_union_right _ (hbank (mem_union_right _ (mem_sdiff.mpr ⟨h,hel⟩)))
      apply G.generated_congr (G.generated_bank_row (G.proper_of_cut_nonempty ⟨f,hf⟩)
        (a.kid_proper i C hn v hv) (a.kid_proper i C hn w hw) hu hvw hcover)
      intro x
      rw [hP,evalPenalty_sorted]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      ring
  · rw [ite_eq_right hold] at hP
    obtain ⟨v,hv,_,hvcut,haway,hP⟩ := hP
    apply G.shifted_generated hP
    intro e he
    rcases mem_union.mp (hshift v hv hvcut he) with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨haway h,(mem_filter.mp h).2⟩)

end Climb
end WeightedECSS.Graph
