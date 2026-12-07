module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.RobustConnectivity

/-! A sparse exterior set and the chain links cover every nonlocal link. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

lemma mem_exterior {P : Edges G} {e : E G} :
    e ∈ G.exterior P ↔ e ∈ G.links ∧ ¬ G.joined P (G.ends e).1 (G.ends e).2 := by
  classical
  exact mem_filter

lemma mem_residual {A : Edges G} {e : E G} :
    e ∈ G.residual A ↔ (e ∈ G.links ∧ e ∉ A) ∧ ¬ G.robust A (G.ends e).1 (G.ends e).2 := by
  classical
  simp only [Graph.residual, mem_filter, mem_sdiff]

private lemma cut_eq_singleton_of_mem {A : Edges G} {S : Shore G} {e : E G}
    (he : e ∈ G.cut A S) (h : ¬ 2 ≤ (G.cut A S).card) : G.cut A S = {e} := by
  have hpos := card_pos.mpr ⟨e, he⟩
  obtain ⟨f, hf⟩ := card_eq_one.mp (show (G.cut A S).card = 1 by omega)
  exact (mem_singleton.mp (hf ▸ he)) ▸ hf

private lemma sparse_exterior_robust {P Y : Edges G} (hF : G.free ⊆ P) (hfeas : G.feasible univ)
    (hY : G.sparse P (G.exterior P) Y) {e : E G} (he : e ∈ G.exterior P) :
    G.robust (P ∪ Y) (G.ends e).1 (G.ends e).2 := by
  classical
  by_cases heY : e ∈ Y
  · have heP : e ∉ P := fun heP => ((mem_exterior G).mp he).2 (joined_of_mem G heP)
    intro S hs
    by_contra hlow
    have hecut : e ∈ G.cut (P ∪ Y) S := (mem_cut_iff G _ _ _).mpr
      ⟨mem_union_right _ heY, fun h => hs.2 (h.mp hs.1)⟩
    have hsingle := cut_eq_singleton_of_mem G hecut hlow
    have hPempty : G.cut P S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      have h := cut_mono G (B := P ∪ Y) subset_union_left S hf
      rw [hsingle, mem_singleton] at h
      exact heP (h ▸ ((mem_cut_iff G _ _ _).mp hf).1)
    have hsub : G.cut univ S ⊆ G.cut (P ∪ Y) S := by
      intro f hf
      have hcross := ((mem_cut_iff G _ _ _).mp hf).2
      have hnot : ¬ G.joined P (G.ends f).1 (G.ends f).2 := fun h =>
        hcross ((joined_iff G _ _ _).mp h S hPempty)
      have hlink : f ∈ G.links := mem_sdiff.mpr
        ⟨mem_univ _, fun hfF => hnot (joined_of_mem G (hF hfF))⟩
      have hex : f ∈ G.exterior P := (mem_exterior G).mpr ⟨hlink, hnot⟩
      by_cases hfY : f ∈ Y
      · exact (mem_cut_iff G _ _ _).mpr ⟨mem_union_right _ hfY, hcross⟩
      · exact (hlow (robust_crossing_cut G (hY.2.2 f (mem_sdiff.mpr ⟨hex, hfY⟩)) hcross)).elim
    have hproper : G.proper S := ⟨⟨(G.ends e).1, hs.1⟩, fun h => hs.2 (h.symm ▸ mem_univ _)⟩
    exact hlow ((hfeas S hproper).trans (card_le_card hsub))
  · exact hY.2.2 e (mem_sdiff.mpr ⟨he, heY⟩)

private lemma degree_pos_at_ends {C : Edges G} {e : E G} (he : e ∈ C)
    (hne : (G.ends e).1 ≠ (G.ends e).2) :
    0 < G.degree C (G.ends e).1 ∧ 0 < G.degree C (G.ends e).2 := by
  constructor <;> apply card_pos.mpr <;> refine ⟨e, (mem_cut_iff G _ _ _).mpr ⟨he, ?_⟩⟩
  · simp [hne.symm]
  · simp [hne]

/-- The prepared purchase makes each nonlocal link robust, even if the link itself was retained. -/
theorem robust_of_nonlocal {P Y B : Edges G} {C : Finset (Edges G)} {t : ℕ}
    (hF : G.free ⊆ P) (hfeas : G.feasible univ) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hC : G.chainCover P C t) (hY : G.sparse P (G.exterior P) Y) (hB : G.chainLinks P C B)
    {e : E G} (he : e ∈ G.links) (hn : ¬ G.localLink C e) :
    G.robust (P ∪ Y ∪ B) (G.ends e).1 (G.ends e).2 := by
  classical
  by_cases hex : e ∈ G.exterior P
  · exact robust_mono G subset_union_left (sparse_exterior_robust G hF hfeas hY hex)
  have hP : e ∉ P := by
    intro hmem
    rw [← hC.1] at hmem
    obtain ⟨D, hD, heD⟩ := mem_biUnion.mp hmem
    have hdeg := degree_pos_at_ends G heD (hloop e)
    exact hn ⟨D, hD, hdeg.1, hdeg.2⟩
  have hj : G.joined P (G.ends e).1 (G.ends e).2 := by
    by_contra h
    exact hex ((mem_exterior G).mpr ⟨he, h⟩)
  have heNon : e ∈ G.sameNonlocal P C := by
    apply mem_filter.mpr
    exact ⟨mem_sdiff.mpr ⟨he, fun h => (mem_union.mp h).elim hP hex⟩, hn⟩
  let A := P ∪ Y ∪ B
  have hPA : P ⊆ A := subset_union_left.trans subset_union_left
  intro S hs
  by_contra hlow
  obtain ⟨f, hfcut⟩ := hj S hs
  have hf := ((mem_cut_iff G _ _ _).mp hfcut).1
  have hcutA := cut_eq_singleton_of_mem G (cut_mono G hPA S hfcut) hlow
  have hcutP := cut_eq_singleton_of_mem G hfcut (fun h => hlow (h.trans (card_le_card (cut_mono G hPA S))))
  have hfroute : f ∈ G.route P e := mem_filter.mpr
    ⟨hf, hj, fun h => hs.2 ((joined_erase_iff_of_singleton_cut G hcutP hj).mp h |>.mp hs.1)⟩
  obtain ⟨b, hb, hbroute⟩ := hB.2.2 e heNon f hfroute
  have hroute := (mem_filter.mp hbroute).2
  have hbcross : ¬ ((G.ends b).1 ∈ S ↔ (G.ends b).2 ∈ S) :=
    fun h => hroute.2 ((joined_erase_iff_of_singleton_cut G hcutP hroute.1).mpr h)
  have hbcut : b ∈ G.cut A S := (mem_cut_iff G _ _ _).mpr ⟨mem_union_right _ hb, hbcross⟩
  have hbP : b ∉ P := fun h => (mem_sdiff.mp (mem_filter.mp (hB.1 hb)).1).2 (mem_union_left _ h)
  rw [hcutA, mem_singleton] at hbcut
  exact hbP (hbcut.symm ▸ hf)

lemma residual_local {K : ℚ} {P A : Edges G} (hN : G.normal K)
    (hfeas : G.feasible univ) (hp : G.pathOutcome P)
    {C Y B} (hC : G.chainCover P C (layers K)) (hY : G.sparse P (G.exterior P) Y)
    (hB : G.chainLinks P C B) (hA : A = P ∪ Y ∪ B) {e : E G} (he : e ∈ G.residual A) :
    G.localLink C e := by
  classical
  by_contra h
  obtain ⟨⟨heL, _⟩, hrob⟩ := (mem_residual G).mp he
  exact hrob (hA.symm ▸ robust_of_nonlocal G hp.1 hfeas hN.2.1 hC hY hB heL h)

end BoundedWeights
