module

public import Solution.Terminal.FreshRows
public import Solution.Terminal.ReplayCoverage
import Solution.Ascending.SmallCertificates
import Solution.Graph.ComponentEdges
import Mathlib.Tactic

/-! Read a penalty rebuilt at a reset. After the latest deferred crossing,
all surviving crossing labels are pending or reserve. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

private theorem reset_shift_rows {t : Trace G} {i k : ℕ} (ha : a.valid) (hki : k ≤ i)
    {A : Edges G} (hp : a.prefixOK k A) (hsub : A ⊆ t.entry i)
    {S v : Shore G} {f : E G} (hcut : G.cut (t.entry i) S = {f})
    (hv : v ∈ a.parts k) (hf : f ∈ G.internal A v)
    (hlast : ∀ j, k ≤ j → j < i → ∀ C ∈ a.parts (j+1),
      G.cut (a.external j C \ t.entry i) S = ∅)
    {P : Penalty G} (hP : shifted S v ∅ P) :
    G.generated 2 (fun x => G.mass x (G.cut (a.reserve i (t.entry i) ∪ a.rest i) S) +
      G.evalPenalty P x - 1) := by
  apply G.shifted_generated hP
  intro e he
  have heR := a.cut_away_pending hp (G.cut_of_subset_of_singleton hsub hcut (mem_filter.mp hf).1) hv hf he
  have hne : e ≠ f := fun h => (mem_filter.mp he).2.1 (h.symm ▸ (mem_filter.mp hf).2.1)
  exact mem_union_left _ (a.no_deferral_pending_cover ha hki hcut hlast (mem_erase.mpr ⟨hne,heR⟩))

theorem reset_generated {t : Trace G} {i : ℕ} (ha : a.valid) (h : a.history t i)
    (hr : a.resetRule t i) (hp : a.prefixOK i (t.entry i)) {S : Shore G} {f : E G}
    (hcut : G.cut (t.entry i) S = {f}) {P : Penalty G} (hP : a.resetPenalty t i S P) :
    G.generated 2 (fun x => G.mass x (G.cut (a.reserve i (t.entry i) ∪ a.rest i) S) +
      G.evalPenalty P x - 1) := by
  unfold resetPenalty at hP
  dsimp only at hP
  have hbuy {j : ℕ} (hj : j ≤ i) : t.bought j ⊆ t.entry i :=
    (a.replay_bought_subset h hj).trans (a.reset_bought_subset hr)
  split at hP
  · obtain ⟨j,hji,C,⟨hC,hCcut⟩,hlast,hP⟩ := hP
    have hl (k : ℕ) (hk : j+1 ≤ k) (hki : k < i) (D : Shore G) (hD : D ∈ a.parts (k+1)) :
        G.cut (a.external k D \ t.entry i) S = ∅ := by
      by_contra hn
      exact hlast k (by omega) hki D ⟨hD,nonempty_iff_ne_empty.mpr hn⟩
    have hj := h.2.2.2 j hji
    have hs := hj.2.2.2.2
    have hpre := hs.2.2.1
    have hB := hbuy (Nat.succ_le_iff.mpr hji)
    have hf : f ∈ G.internal (t.bought (j+1)) C := by
      obtain ⟨e,he⟩ := hCcut
      obtain ⟨he,hsep⟩ := (G.mem_cut_iff _ _ _).mp he
      have heC := mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1
      have hc : C ∈ G.components (t.bought (j+1)) := hpre.2.2.symm ▸ hC
      have hconn := G.joined_componentEdges_of_mem hc heC.2.1 heC.2.2
      have hne : G.cut (G.componentEdges (t.bought (j+1)) C) S ≠ ∅ :=
        fun he => hsep ((G.joined_iff _ _ _).mp hconn S he)
      obtain ⟨g,hg⟩ := nonempty_iff_ne_empty.mpr hne
      obtain ⟨hg,hsep'⟩ := (G.mem_cut_iff _ _ _).mp hg
      have hgB := (G.mem_componentEdges.mp hg).1
      have heq : g = f := mem_singleton.mp (hcut ▸ (G.mem_cut_iff _ _ _).mpr ⟨hB hgB,hsep'⟩)
      exact G.internal_of_connected_crossing hc heC.2.1 heC.2.2 hsep
        (G.cut_of_subset_of_singleton hB hcut (heq ▸ hgB))
    have hcutB := G.cut_of_subset_of_singleton hB hcut (mem_filter.mp hf).1
    by_cases hCbig : a.large j C
    · have hnot : ¬ ¬ a.large j C := fun hn => hn hCbig
      rw [ite_eq_right hnot] at hP
      split at hP
      · obtain ⟨k,hki,D,hrecv,v,hv,hCv,_,hP⟩ := hP
        have hjk : j+1 ≤ k := hrecv.1
        have hk := h.2.2.2 k hki
        have hK := (a.replay_bought_subset (i := k) ⟨h.1,h.2.1,h.2.2.1,
          fun l hl => h.2.2.2 l (hl.trans hki)⟩ hjk).trans (a.reset_bought_subset hk.1)
        have hsub := hk.2.2.2.2.1.trans (hbuy (Nat.succ_le_iff.mpr hki))
        have hf' : f ∈ G.internal (t.entry k) v := by
          obtain ⟨hf,h₁,h₂⟩ := mem_filter.mp hf
          exact mem_filter.mpr ⟨hK hf,hCv h₁,hCv h₂⟩
        exact a.reset_shift_rows ha hki.le hk.2.1 hsub hcut (mem_filter.mp hv).1 hf'
          (fun l hlk hli => hl l (hjk.trans hlk) hli) hP
      · have htransfer := a.reserve_pending_replay ha (Nat.succ_le_iff.mpr hji) hcut
          (mem_filter.mp hf).1 hpre hl
        apply a.fresh_generated hCbig hcutB hP
        · intro hold
          exact (a.cut_basic_subset ha hj.2.1 hs hC hcutB hf hold).trans
            (union_subset_union htransfer Subset.rfl)
        · intro v hv hvc
          obtain ⟨g,hg⟩ := hvc
          obtain ⟨hg,hsep⟩ := (G.mem_cut_iff _ _ _).mp hg
          have heq : g = f := mem_singleton.mp (hcutB ▸ (G.mem_cut_iff _ _ _).mpr
            ⟨hs.1 (mem_filter.mp hg).1,hsep⟩)
          exact (a.cut_away_subset ha hj.2.1 hs hC hcutB hf hv (heq ▸ hg)).trans
            (union_subset_union htransfer Subset.rfl)
    · rw [ite_eq_left hCbig] at hP
      exact a.reset_shift_rows ha (Nat.succ_le_iff.mpr hji) hpre hB hcut hC hf hl hP
  · rename_i hdef
    subst P
    have hl (j : ℕ) (_ : 0 ≤ j) (hji : j < i) (C : Shore G) (hC : C ∈ a.parts (j+1)) :
        G.cut (a.external j C \ t.entry i) S = ∅ := by
      by_contra hn
      exact hdef ⟨j,hji,C,hC,nonempty_iff_ne_empty.mpr hn⟩
    have hsub := (a.basic_pending_cover ha hp hcut).trans (a.no_deferral_pending_cover ha (Nat.zero_le i) hcut hl)
    have hf : f ∈ G.cut univ S := G.cut_mono (subset_univ _) S (hcut ▸ mem_singleton_self f)
    have h := G.generated_congr (G.generated_basic_row S (G.proper_of_cut_nonempty ⟨f,hf⟩) hf)
      (fun x => sub_eq_add_neg (G.mass x ((G.cut univ S).erase f)) 1)
    have h := G.generated_cover_mass h (hsub.trans (subset_union_left (s₂ := (∅ : Edges G))))
    apply G.generated_congr h
    intro x
    simp [evalPenalty,mass]
    ring

end WeightedECSS.Graph.Climb
