module

public import Solution.Terminal.ResetRows
import Solution.Ascending.SmallCertificates
import Mathlib.Tactic

/-! Read back a demand along the unique sequence of carries. A reset or
new certificate replaces the preceding rows, ending the replay. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

private theorem basic_generated {S : Shore G} {f : E G} {L : Edges G}
    (hf : f ∈ G.cut univ S) (hcover : (G.cut univ S).erase f ⊆ L) :
    G.generated 2 (fun x => G.mass x L + G.evalPenalty ⟨[],[]⟩ x - 1) := by
  have h := G.generated_congr (G.generated_basic_row S (G.proper_of_cut_nonempty ⟨f,hf⟩) hf)
    (fun x => sub_eq_add_neg (G.mass x ((G.cut univ S).erase f)) 1)
  have h := G.generated_cover_mass h (hcover.trans (subset_union_left (s₂ := (∅ : Edges G))))
  apply G.generated_congr h
  intro x
  simp [evalPenalty,mass]
  ring

theorem step_generated {t : Trace G} {i : ℕ} (ha : a.valid) (hp : a.prefixOK i (t.entry i))
    (hs : a.bandStep t i) {S : Shore G} {f : E G} (hcut : G.cut (t.bought (i+1)) S = {f})
    (hprev : G.cut (t.entry i) S = {f} → ∀ P, a.entryPenalty t i S P →
      G.generated 2 (fun x => G.mass x (G.cut (a.reserve i (t.entry i) ∪ a.rest i) S) +
        G.evalPenalty P x - 1))
    {P : Penalty G} (hP : a.postPenalty t i S P) :
    G.generated 2 (fun x => G.mass x (G.cut (a.reserve (i+1) (t.bought (i+1)) ∪ a.rest (i+1)) S) +
      G.evalPenalty P x - 1) := by
  obtain ⟨C,hC,hCcut,hP⟩ := hP
  let L := G.cut (a.reserve (i+1) (t.bought (i+1)) ∪ a.rest (i+1)) S
  let D := a.fresh t i C S
  have hf : f ∈ G.internal (t.bought (i+1)) C := by
    obtain ⟨e,he⟩ := hCcut
    have he' := G.cut_mono (filter_subset _ _) S he
    exact (mem_singleton.mp (hcut ▸ he')) ▸ ((G.mem_cut_iff _ _ _).mp he).1
  have hsub {v : Shore G} (hv : (G.cut (G.internal (t.entry i) v) S).Nonempty) :
      f ∈ G.internal (t.entry i) v := by
    obtain ⟨e,he⟩ := hv
    obtain ⟨he,hsep⟩ := (G.mem_cut_iff _ _ _).mp he
    have heq : e = f := mem_singleton.mp (hcut ▸ (G.mem_cut_iff _ _ _).mpr
      ⟨hs.1 (mem_filter.mp he).1,hsep⟩)
    exact heq ▸ he
  change (if a.large i C ∧ D.Nonempty then _ else _) at hP
  by_cases hlarge : a.large i C ∧ D.Nonempty
  · rw [ite_eq_left hlarge] at hP
    exact a.fresh_generated hlarge.1 hcut hP (a.cut_basic_subset ha hp hs hC hcut hf)
      (fun v hv hvc => a.cut_away_subset ha hp hs hC hcut hf hv (hsub hvc))
  · rw [ite_eq_right hlarge] at hP
    by_cases hold : G.cut (t.entry i) S = ∅
    · rw [ite_eq_left hold] at hP
      obtain ⟨hD,rfl⟩ := hP
      have h := a.cut_basic_subset ha hp hs hC hcut hf hold
      change _ ⊆ L ∪ D at h
      rw [show D = ∅ from hD,union_empty] at h
      exact basic_generated (G.cut_mono (subset_univ _) S (hcut ▸ mem_singleton_self f)) h
    · rw [ite_eq_right hold] at hP
      obtain ⟨v,hv,hvc,hP⟩ := hP
      have hfA := hsub hvc
      by_cases hshift : a.large i C ∧ a.eligibleChild i v
      · rw [ite_eq_left hshift] at hP
        have hD : D = ∅ := by
          by_contra hn
          exact hlarge ⟨hshift.1,nonempty_iff_ne_empty.mpr hn⟩
        apply G.shifted_generated hP
        have h := a.cut_away_subset ha hp hs hC hcut hf hv hfA
        change _ ⊆ L ∪ G.away D v at h
        rwa [hD] at h
      · rw [ite_eq_right hshift] at hP
        obtain ⟨Q,hQ,rfl⟩ := hP
        have h := hprev (G.cut_of_subset_of_singleton hs.1 hcut (mem_filter.mp hfA).1) Q hQ
        have h := G.generated_congr h (fun x => add_sub_assoc _ (G.evalPenalty Q x) 1)
        have h := G.generated_cover_mass h (a.cut_carry_subset ha hp hs hC hcut hf (mem_filter.mp hfA).1)
        apply G.generated_congr h
        intro x
        rw [G.evalPenalty_append_coords]
        ring

theorem entry_generated {t : Trace G} {i : ℕ} (ha : a.valid) (h : a.history t i)
    (hr : a.resetRule t i) (hp : a.prefixOK i (t.entry i)) {S : Shore G} {f : E G}
    (hcut : G.cut (t.entry i) S = {f}) {P : Penalty G} (hP : a.entryPenalty t i S P) :
    G.generated 2 (fun x => G.mass x (G.cut (a.reserve i (t.entry i) ∪ a.rest i) S) +
      G.evalPenalty P x - 1) := by
  induction i generalizing P with
  | zero =>
    change P = ⟨[],[]⟩ at hP
    subst P
    exact basic_generated (G.cut_mono (subset_univ _) S (hcut ▸ mem_singleton_self f))
      ((a.basic_pending_cover ha hp hcut).trans ((erase_subset _ _).trans
        (G.cut_mono subset_union_right S)))
  | succ i ih =>
    rw [entryPenalty] at hP
    by_cases hreset : Climb.resetAt t (i+1)
    · rw [ite_eq_left hreset] at hP
      exact a.reset_generated ha h hr hp hcut hP
    · rw [ite_eq_right hreset] at hP
      have he : t.entry (i+1) = t.bought (i+1) := by
        unfold resetRule at hr
        rwa [ite_eq_right hreset] at hr
      rw [he] at hcut ⊢
      have hi := h.2.2.2 i (Nat.lt_succ_self _)
      have hprior : a.history t i := ⟨h.1,h.2.1,h.2.2.1,fun j hj => h.2.2.2 j (hj.trans (Nat.lt_succ_self _))⟩
      apply a.step_generated ha hi.2.1 hi.2.2.2.2 hcut _ hP
      intro hold Q hQ
      exact ih hprior hi.1 hi.2.1 hold hQ

end WeightedECSS.Graph.Climb
