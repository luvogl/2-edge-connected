module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Paths.Ports
import Solution.Paths.TerminalLinks
import Solution.Paths.Unbiased

/-! Positive layered arcs attach at terminals and a matching keeps physical degree at most two. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph) {l : ℕ} {s : G.levelState l} {x : Point G}

lemma positiveArc (a : Arc G) (h : 0 < G.y s x a) :
    a.1 ∈ G.terminalLinks ∧ 0 < G.port s (G.arcEnds a).1 true ∧ 0 < G.port s (G.arcEnds a).2 false := by
  classical
  unfold y at h
  change 0 < (if a.1 ∈ G.terminalLinks ∧ _ then
    2*(l:ℝ)*x a.1*G.port s (G.arcEnds a).1 true*G.port s (G.arcEnds a).2 false else 0) at h
  split at h
  · rename_i hArc
    refine ⟨hArc.1,?_ ,?_⟩
    · apply lt_of_le_of_ne
      · rw [portValue_eq]
        exact (portValue_nonneg_le_one G _ _ _).1
      · intro hz
        simp [← hz] at h
    · apply lt_of_le_of_ne
      · rw [portValue_eq]
        exact (portValue_nonneg_le_one G _ _ _).1
      · intro hz
        simp [← hz] at h
  · exact (lt_irrefl _ h).elim

lemma matching_label_injective (hl : 3 ≤ l) {M : Arcs G} (hM : G.matching s x M) :
    (↑M : Set (Arc G)).InjOn Prod.fst := by
  rintro ⟨e,b⟩ he ⟨f,d⟩ hf h
  change e = f at h
  subst f
  have h₁ := hM.1 (e,b) he
  have h₂ := hM.1 (e,d) hf
  cases b <;> cases d
  · rfl
  · exact (no_opposite_arc G hl s x e ⟨h₂,h₁⟩).elim
  · exact (no_opposite_arc G hl s x e ⟨h₁,h₂⟩).elim
  · rfl

private lemma port_not_both (v : V G) (h : G.degree G.free v ≠ 0) :
    ¬ (0 < G.port s v true ∧ 0 < G.port s v false) := by
  classical
  simp only [port,ite_eq_right h]
  cases (s (G.comp v)).2 <;> cases decide (∀ u ∈ G.terminals (G.component G.free v), v ≤ u) <;> simp

private lemma matching_incident_count {M : Arcs G} (hM : G.matching s x M) (v : V G) :
    let O := M.filter fun a => (G.arcEnds a).1 = v
    let I := M.filter fun a => (G.arcEnds a).2 = v
    O.card ≤ 1 ∧ I.card ≤ 1 ∧ (G.cut (M.image Prod.fst) {v}).card ≤ O.card + I.card ∧
      (G.degree G.free v ≠ 0 → O = ∅ ∨ I = ∅) := by
  classical
  let O := M.filter fun a => (G.arcEnds a).1 = v
  let I := M.filter fun a => (G.arcEnds a).2 = v
  have ho : O.card ≤ 1 := card_le_one.mpr fun a ha b hb => by
    obtain ⟨ha,hav⟩ := mem_filter.mp ha
    obtain ⟨hb,hbv⟩ := mem_filter.mp hb
    by_contra hn
    exact (hM.2 a ha b hb hn).1 (congrArg G.comp (hav.trans hbv.symm))
  have hi : I.card ≤ 1 := card_le_one.mpr fun a ha b hb => by
    obtain ⟨ha,hav⟩ := mem_filter.mp ha
    obtain ⟨hb,hbv⟩ := mem_filter.mp hb
    by_contra hn
    exact (hM.2 a ha b hb hn).2 (congrArg G.comp (hav.trans hbv.symm))
  have hsub : G.cut (M.image Prod.fst) {v} ⊆ (O ∪ I).image Prod.fst := by
    intro e he
    obtain ⟨heM,hcross⟩ := (mem_cut_iff G _ _ _).mp he
    obtain ⟨⟨f,b⟩,hf,rfl⟩ := mem_image.mp heM
    apply mem_image_of_mem (a := (f,b)) Prod.fst
    have h : (G.ends f).1 = v ∨ (G.ends f).2 = v := by
      by_contra hn
      push Not at hn
      exact hcross (by simp [hn.1,hn.2])
    simp only [O,I,mem_union,mem_filter,hf,true_and]
    cases b <;> simpa [arcEnds,or_comm] using h
  refine ⟨ho,hi,(card_le_card hsub).trans (card_image_le.trans (card_union_le _ _)),fun hdeg => ?_⟩
  rcases O.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · exact Or.inl h
  rcases I.eq_empty_or_nonempty with h | ⟨b,hb⟩
  · exact Or.inr h
  obtain ⟨ha,hav⟩ := mem_filter.mp ha
  obtain ⟨hb,hbv⟩ := mem_filter.mp hb
  have hpo := (positiveArc G a (hM.1 a ha)).2.1
  have hpi := (positiveArc G b (hM.1 b hb)).2.2
  exact (port_not_both G v hdeg ⟨hav ▸ hpo,hbv ▸ hpi⟩).elim

lemma matching_union_degree {M : Arcs G} (hP : G.paths G.free) (hM : G.matching s x M) (v : V G) :
    G.degree (G.free ∪ M.image Prod.fst) v ≤ 2 := by
  classical
  have hsum : G.degree (G.free ∪ M.image Prod.fst) v ≤ G.degree G.free v + G.degree (M.image Prod.fst) v := by
    unfold degree
    rw [cut_union]
    exact card_union_le _ _
  obtain ⟨ho,hi,hcnt,hempty⟩ := matching_incident_count G hM v
  change G.degree (M.image Prod.fst) v ≤ _ at hcnt
  by_cases hz : G.degree G.free v = 0
  · rw [hz,zero_add] at hsum
    exact hsum.trans (hcnt.trans (Nat.add_le_add ho hi))
  by_cases heM : (G.cut (M.image Prod.fst) {v}).Nonempty
  · obtain ⟨e,he⟩ := heM
    obtain ⟨heM,hcross⟩ := (mem_cut_iff G _ _ _).mp he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp heM
    have hT := ((terminalLinks_spec G).mp (positiveArc G a (hM.1 a ha)).1).2
    have hvT : G.terminal v := by
      by_cases h : (G.ends a.1).1 = v
      · exact h ▸ hT.1
      · have hv : (G.ends a.1).2 = v := by by_contra hn; exact hcross (by simp [h,hn])
        exact hv ▸ hT.2
    have hD : G.degree G.free v ≤ 1 := by
      change 0 < 2-G.degree G.free v at hvT
      omega
    rcases hempty hz with h | h
    · rw [h,card_empty,zero_add] at hcnt
      omega
    · rw [h,card_empty,add_zero] at hcnt
      omega
  · have hzero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp heM)
    change G.degree (M.image Prod.fst) v = 0 at hzero
    exact hsum.trans (by rw [hzero,add_zero]; exact hP.2 v)

end BoundedWeights
