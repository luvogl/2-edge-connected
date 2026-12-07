module

public import Model
import Solution.Graph.Connectivity

/-! Two-edge connectivity in the cut model and its behavior under bridge deletion. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

lemma cut_erase (A : Edges G) (e : E G) (S : Shore G) :
    G.cut (A.erase e) S = (G.cut A S).erase e := by
  ext f
  simp only [mem_erase, mem_cut_iff]
  tauto

lemma robust_mono {A B : Edges G} (h : A ⊆ B) {u v : V G} (huv : G.robust A u v) :
    G.robust B u v := fun S hs => (huv S hs).trans (card_le_card (cut_mono G h S))

lemma robust_iff_erase (A : Edges G) (u v : V G) :
    G.robust A u v ↔ G.joined A u v ∧ ∀ e ∈ A, G.joined (A.erase e) u v := by
  classical
  constructor
  · intro h
    refine ⟨fun S hs => card_pos.mp (by have := h S hs; omega), ?_⟩
    intro e _ S hs
    have hcard := h S hs
    apply card_pos.mp
    rw [cut_erase]
    by_cases he : e ∈ G.cut A S
    · rw [card_erase_of_mem he]
      omega
    · rw [erase_eq_of_notMem he]
      omega
  · intro ⟨hj, he⟩ S hs
    have hn := card_pos.mpr (hj S hs)
    by_contra h
    obtain ⟨e, hcut⟩ := card_eq_one.mp (show (G.cut A S).card = 1 by omega)
    have hmem : e ∈ G.cut A S := hcut.symm ▸ mem_singleton_self e
    have hA := ((mem_cut_iff G _ _ _).mp hmem).1
    have hempty := he e hA S hs
    rw [cut_erase, hcut] at hempty
    simp at hempty

lemma robust_refl (A : Edges G) (u : V G) : G.robust A u u :=
  (robust_iff_erase G A u u).mpr ⟨joined_refl G A u, fun e _ => joined_refl G (A.erase e) u⟩

lemma robust_symm {A : Edges G} {u v : V G} (h : G.robust A u v) : G.robust A v u := by
  rw [robust_iff_erase] at h ⊢
  exact ⟨joined_symm G h.1, fun e he => joined_symm G (h.2 e he)⟩

lemma robust_trans {A : Edges G} {u v w : V G} (h₁ : G.robust A u v) (h₂ : G.robust A v w) :
    G.robust A u w := by
  rw [robust_iff_erase] at h₁ h₂ ⊢
  exact ⟨joined_trans G h₁.1 h₂.1, fun e he => joined_trans G (h₁.2 e he) (h₂.2 e he)⟩

lemma robust_ends_iff_not_bridge {A : Edges G} {e : E G} (he : e ∈ A) :
    G.robust A (G.ends e).1 (G.ends e).2 ↔ ¬ G.bridge A e := by
  classical
  rw [robust_iff_erase]
  constructor
  · rintro ⟨_, h⟩ hb
    exact hb.2 (h e he)
  · intro h
    refine ⟨joined_of_mem G he, fun f _ => ?_⟩
    by_cases hf : f = e
    · subst f
      by_contra hn
      exact h ⟨he, hn⟩
    · exact joined_of_mem G (mem_erase.mpr ⟨Ne.symm hf, he⟩)

lemma bridge_cut {A : Edges G} {e : E G} (hb : G.bridge A e) :
    ∃ S, G.separates S (G.ends e).1 (G.ends e).2 ∧ G.cut A S = {e} := by
  classical
  obtain ⟨S, hs, hempty⟩ : ∃ S, G.separates S (G.ends e).1 (G.ends e).2 ∧ G.cut (A.erase e) S = ∅ := by
    by_contra h
    apply hb.2
    intro S hs
    by_contra hn
    exact h ⟨S, hs, not_nonempty_iff_eq_empty.mp hn⟩
  refine ⟨S, hs, ?_⟩
  rw [← insert_erase hb.1, cut_insert, ite_eq_left (fun h => hs.2 (h.mp hs.1)), hempty]
  rfl

lemma bridge_of_single_cut {A : Edges G} {S : Shore G} {e : E G}
    (h : G.cut A S = {e}) : G.bridge A e := by
  have he := (mem_cut_iff G A S e).mp (h ▸ mem_singleton_self e)
  refine ⟨he.1,fun hj => he.2 ((joined_iff G _ _ _).mp hj S ?_)⟩
  rw [cut_erase,h]
  simp

lemma joined_erase_of_common_bridge {A B : Edges G} (hAB : A ⊆ B) {e : E G}
    (heA : e ∈ A) (heB : G.bridge B e) {u v : V G}
    (hA : G.joined A u v) (hB : G.joined (B.erase e) u v) : G.joined (A.erase e) u v := by
  rw [← insert_erase heA, joined_insert_iff] at hA
  have lift {p q : V G} (h : G.joined (A.erase e) p q) : G.joined (B.erase e) p q :=
    joined_mono G (fun f hf => mem_erase.mpr ⟨(mem_erase.mp hf).1,hAB (mem_erase.mp hf).2⟩) h
  rcases hA with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact h
  · exact (heB.2 (joined_trans G (joined_symm G (lift h₁)) (joined_trans G hB (joined_symm G (lift h₂))))).elim
  · exact (heB.2 (joined_trans G (lift h₂) (joined_trans G (joined_symm G hB) (lift h₁)))).elim

/-- Removing a bridge preserves the equivalence relation of robust connectivity. -/
lemma robust_erase_bridge {A : Edges G} {e : E G} (hb : G.bridge A e) (u v : V G) :
    G.robust (A.erase e) u v ↔ G.robust A u v := by
  classical
  refine ⟨robust_mono G (erase_subset _ _), fun h => ?_⟩
  rw [robust_iff_erase] at h ⊢
  have huv := h.2 e hb.1
  refine ⟨huv, fun f hf => ?_⟩
  have hfe := mem_erase.mp hf
  have he : e ∈ A.erase f := mem_erase.mpr ⟨Ne.symm hfe.1, hb.1⟩
  have hj := h.2 f hfe.2
  have hcomm : (A.erase f).erase e = (A.erase e).erase f := by
    ext a
    simp only [mem_erase]
    tauto
  rw [← insert_erase he, hcomm, joined_insert_iff] at hj
  have lift {u v : V G} := joined_mono G (erase_subset f (A.erase e)) (u := u) (v := v)
  rcases hj with hj | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hj
  · exact (hb.2 (joined_trans G (joined_symm G (lift h₁))
      (joined_trans G huv (joined_symm G (lift h₂))))).elim
  · exact (hb.2 (joined_trans G (lift h₂)
      (joined_trans G (joined_symm G huv) (lift h₁)))).elim

lemma robust_crossing_cut {A : Edges G} {S : Shore G} {u v : V G} (h : G.robust A u v)
    (hS : ¬ (u ∈ S ↔ v ∈ S)) : 2 ≤ (G.cut A S).card := by
  classical
  by_cases hu : u ∈ S
  · exact h S ⟨hu, fun hv => hS (iff_of_true hu hv)⟩
  · have hv : v ∈ S := by by_contra hv; exact hS (iff_of_false hu hv)
    exact robust_symm G h S ⟨hv, hu⟩

private lemma robust_of_joined_no_bridge {A : Edges G} {u v : V G} (hj : G.joined A u v)
    (hA : ∀ e ∈ A, ¬ G.bridge A e) : G.robust A u v := by
  classical
  intro S hs
  have hpos := card_pos.mpr (hj S hs)
  by_contra h
  obtain ⟨e, he⟩ := card_eq_one.mp (show (G.cut A S).card = 1 by omega)
  have hmem : e ∈ G.cut A S := he.symm ▸ mem_singleton_self e
  obtain ⟨hmem, hcross⟩ := (mem_cut_iff G _ _ _).mp hmem
  have hr := (robust_ends_iff_not_bridge G hmem).mpr (hA e hmem)
  have ht := robust_crossing_cut G hr hcross
  simp [he] at ht

/-- The components after dropping all bridges are exactly the robust components. -/
lemma joined_nonbridges_iff_robust (A : Edges G) (u v : V G) :
    G.joined (A.filter fun e => ¬ G.bridge A e) u v ↔ G.robust A u v := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ e ∈ A, G.bridge A e
    · obtain ⟨e, he, hb⟩ := h
      have hfilter : (A.filter fun f => ¬ G.bridge A f) =
          (A.erase e).filter (fun f => ¬ G.bridge (A.erase e) f) := by
        ext f
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hf, hn⟩
          have hne : f ≠ e := fun hEq => hn (hEq.symm ▸ hb)
          have hf' := mem_erase.mpr ⟨hne, hf⟩
          refine ⟨⟨hne, hf⟩, (robust_ends_iff_not_bridge G hf').mp ?_⟩
          exact (robust_erase_bridge G hb _ _).mpr ((robust_ends_iff_not_bridge G hf).mpr hn)
        · rintro ⟨⟨hf, hfA⟩, hnot⟩
          have hf' := mem_erase.mpr ⟨hf, hfA⟩
          refine ⟨hfA, (robust_ends_iff_not_bridge G hfA).mp ?_⟩
          exact (robust_erase_bridge G hb _ _).mp ((robust_ends_iff_not_bridge G hf').mpr hnot)
      rw [hfilter, ih _ (erase_ssubset he)]
      exact robust_erase_bridge G hb _ _
    · have hno (e : E G) (he : e ∈ A) : ¬ G.bridge A e := fun hb => h ⟨e, he, hb⟩
      rw [filter_eq_self.mpr hno]
      exact ⟨fun hj => robust_of_joined_no_bridge G hj hno,
        fun hr => ((robust_iff_erase G _ _ _).mp hr).1⟩

end BoundedWeights.Graph
