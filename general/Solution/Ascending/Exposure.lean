module

public import Solution.Ascending.WorkingLeaves
import Solution.Graph.RobustConnectivity
import Mathlib.Tactic

/-! A surviving bridge retains its reserve witnesses as the purchased
graph grows. This compares the two fundamental cuts on physical labels. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem exposed_restrict {x : Point G} {A B R R' : Edges G} {S : Shore G} {f : E G}
    (hx : ∀ e, 0 ≤ x e) (hAB : A ⊆ B) (hRR : R ⊆ R')
    (hR : ∀ e ∈ R, G.joined A (G.ends e).1 (G.ends e).2)
    (hA : G.cut A S = {f}) (hB : G.cut B S = {f})
    (hf : f ∈ G.exposedBridges x B R') : G.exposed x A R S := by
  let u := (G.ends f).1
  let P := G.component (A.erase f) u
  let Q := G.component (B.erase f) u
  have hfA : f ∈ A := ((mem_cut_iff G _ _ _).mp (hA ▸ mem_singleton_self f)).1
  have hfBridge : G.bridge A f := by
    refine ⟨hfA,?_⟩
    have hc := (mem_cut_iff G _ _ _).mp (hA ▸ mem_singleton_self f)
    have he := G.joined_erase_iff_of_singleton_cut hA (joined_of_mem G hfA)
    exact fun h => hc.2 (he.mp h)
  have heq (v : V G) (hv : G.joined A u v) : v ∈ P ↔ v ∈ Q := by
    simp only [P,Q,mem_component_iff]
    rw [G.joined_erase_iff_of_singleton_cut hA hv,
      G.joined_erase_iff_of_singleton_cut hB (joined_mono G hAB hv)]
  have hsub : G.cut R P ⊆ G.cut R' Q := by
    intro e he
    obtain ⟨heR,hcross⟩ := (mem_cut_iff G _ _ _).mp he
    have hconn := hR e heR
    have hent : G.joined A u (G.ends e).1 ∧ G.joined A u (G.ends e).2 := by
      by_cases hl : (G.ends e).1 ∈ P
      · have hj := joined_mono G (erase_subset _ _) ((mem_component_iff G _ _ _).mp hl)
        exact ⟨hj,joined_trans G hj hconn⟩
      · have hr : (G.ends e).2 ∈ P := by
          by_contra hn
          exact hcross (iff_of_false hl hn)
        have hj := joined_mono G (erase_subset _ _) ((mem_component_iff G _ _ _).mp hr)
        exact ⟨joined_trans G hj (joined_symm G hconn),hj⟩
    exact (mem_cut_iff G _ _ _).mpr ⟨hRR heR,fun h => hcross
      ((heq _ hent.1).trans (h.trans (heq _ hent.2).symm))⟩
  have hmass : G.mass x (G.cut R P) ≤ G.mass x (G.cut R' Q) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx e)
  exact ⟨f,mem_filter.mpr ⟨hfA,hfBridge,hmass.trans_lt (mem_filter.mp hf).2.2⟩,hA⟩

namespace Climb
variable {G : Graph} (a : Climb G)

theorem reserve_joined {i : ℕ} (ha : a.valid) {A : Edges G} (hA : a.prefixOK i A)
    {e : E G} (he : e ∈ a.reserve i A) : G.joined A (G.ends e).1 (G.ends e).2 := by
  let W := univ \ a.rest i
  have hj : G.joined W (G.ends e).1 (G.ends e).2 := joined_of_mem G (a.reserve_subset_processed ha i A he)
  let C := G.component W (G.ends e).1
  have hC : C ∈ G.components A := hA.2.2.symm ▸ (mem_components_iff G _ _).mpr ⟨_,rfl⟩
  obtain ⟨u,hu⟩ := (mem_components_iff G _ _).mp hC
  have hu₁ : (G.ends e).1 ∈ C := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
  have hu₂ : (G.ends e).2 ∈ C := (mem_component_iff G _ _ _).mpr hj
  exact joined_trans G (joined_symm G ((mem_component_iff G _ _ _).mp (hu.symm ▸ hu₁)))
    ((mem_component_iff G _ _ _).mp (hu.symm ▸ hu₂))

theorem bandStep_reserve_mono {t : Trace G} {i : ℕ} (ha : a.valid) (hs : a.bandStep t i) :
    a.reserve i (t.entry i) ⊆ a.reserve (i+1) (t.bought (i+1)) := by
  intro e he
  obtain ⟨hm,heA⟩ := mem_sdiff.mp he
  refine mem_sdiff.mpr ⟨?_,?_⟩
  · obtain ⟨j,hj,h⟩ := mem_biUnion.mp hm
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (by have := mem_range.mp hj; omega),h⟩
  · intro heB
    obtain ⟨C,hC,heX⟩ := mem_biUnion.mp (hs.2.1 (mem_sdiff.mpr ⟨heB,heA⟩))
    have hnow := (mem_filter.mp (mem_filter.mp heX).1).1
    rw [a.band_eq_rest_diff] at hnow
    exact (mem_sdiff.mp (a.reserve_subset_processed ha i _ he)).2 (mem_sdiff.mp hnow).1

theorem bandStep_old_exposed {t : Trace G} {i : ℕ} (ha : a.valid)
    (hp : a.prefixOK i (t.entry i)) (hs : a.bandStep t i) {S : Shore G}
    (he : G.exposed a.x (t.bought (i+1)) (a.reserve (i+1) (t.bought (i+1))) S)
    (hn : (G.cut (t.entry i) S).Nonempty) : G.exposed a.x (t.entry i) (a.reserve i (t.entry i)) S := by
  obtain ⟨f,hf,hS⟩ := he
  have hcut : G.cut (t.entry i) S = {f} := by
    apply Subset.antisymm ((G.cut_mono hs.1 S).trans_eq hS)
    obtain ⟨e,he⟩ := hn
    have hef := mem_singleton.mp (hS ▸ G.cut_mono hs.1 S he)
    exact singleton_subset_iff.mpr (hef ▸ he)
  exact G.exposed_restrict (fun e => (ha.1.2.2.2.1.1.1 e).1) hs.1
    (a.bandStep_reserve_mono ha hs) (fun e he => a.reserve_joined ha hp he) hcut hS hf

end Climb
end WeightedECSS.Graph
