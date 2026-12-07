module

public import Model
import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting

/-! Paths in a forest are the minimal connecting edge sets of their endpoints. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

@[expose] def incident (v : V G) (e : E G) : Prop := (G.ends e).1 = v ∨ (G.ends e).2 = v

lemma path_subset (P : Edges G) (u v : V G) : G.path P u v ⊆ P := by
  classical
  exact filter_subset _ _

lemma path_symm (P : Edges G) (u v : V G) : G.path P u v = G.path P v u := by
  classical
  ext e
  simp only [path,mem_filter]
  exact and_congr_right fun _ => and_congr ⟨joined_symm G,joined_symm G⟩
    (not_congr ⟨joined_symm G,joined_symm G⟩)

lemma path_self (P : Edges G) (u : V G) : G.path P u u = ∅ := by
  classical
  exact eq_empty_iff_forall_notMem.mpr fun f hf => (mem_filter.mp hf).2.2 (joined_refl G _ _)

lemma path_subset_of_joined {T A : Edges G} (hAT : A ⊆ T) {u v : V G} (hA : G.joined A u v) :
    G.path T u v ⊆ A := by
  classical
  intro e he
  by_contra hn
  have hsub : A ⊆ T.erase e := fun f hf => mem_erase.mpr ⟨fun h => hn (h ▸ hf),hAT hf⟩
  exact (mem_filter.mp he).2.2 (joined_mono G hsub hA)

lemma path_of_edge {P : Edges G} (hP : G.forest P) {e : E G} (he : e ∈ P) :
    G.path P (G.ends e).1 (G.ends e).2 = {e} := by
  classical
  refine Subset.antisymm (path_subset_of_joined G (singleton_subset_iff.mpr he)
    (joined_of_mem G (mem_singleton_self e))) (singleton_subset_iff.mpr ?_)
  exact mem_filter.mpr ⟨he,joined_of_mem G he,(hP e he).2⟩

/-- A cut-defined forest path connects its endpoints and has no edges outside that component. -/
lemma path_connected {P : Edges G} {u v : V G} (hP : G.forest P) (hjoin : G.joined P u v) :
    G.joined (G.path P u v) u v ∧ ∀ e ∈ G.path P u v,
      G.joined (G.path P u v) u (G.ends e).1 ∧ G.joined (G.path P u v) u (G.ends e).2 := by
  classical
  let choices := P.powerset.filter (fun S => G.joined S u v)
  have hn : P ∈ choices := mem_filter.mpr ⟨mem_powerset_self P, hjoin⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image choices Finset.card ⟨P, hn⟩
  have hSS := mem_powerset.mp (mem_filter.mp hS).1
  have hsj := (mem_filter.mp hS).2
  have hneeded (e : E G) (he : e ∈ S) : ¬ G.joined (S.erase e) u v := by
    intro hj
    have hem : S.erase e ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hSS), hj⟩
    have hc := hmin (S.erase e) hem
    have hlt := card_lt_card (erase_ssubset he)
    omega
  have hconnect (e : E G) (he : e ∈ S) :
      (G.joined (S.erase e) u (G.ends e).1 ∧ G.joined (S.erase e) (G.ends e).2 v) ∨
      (G.joined (S.erase e) u (G.ends e).2 ∧ G.joined (S.erase e) (G.ends e).1 v) := by
    have hj := hsj
    rw [← insert_erase he, joined_insert_iff] at hj
    exact hj.resolve_left (hneeded e he)
  have hEq : S = G.path P u v := by
    ext e
    rw [path, mem_filter]
    constructor
    · intro he
      have heP := hSS he
      refine ⟨heP, hjoin, fun hj => ?_⟩
      have lift {a b : V G} (h : G.joined (S.erase e) a b) : G.joined (P.erase e) a b := by
        refine joined_mono G (fun f hf => ?_) h
        exact mem_erase.mpr ⟨(mem_erase.mp hf).1, hSS (mem_erase.mp hf).2⟩
      rcases hconnect e he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact (hP e heP).2 (joined_trans G (joined_symm G (lift hu))
          (joined_trans G hj (joined_symm G (lift hv))))
      · exact (hP e heP).2 (joined_trans G (lift hv)
          (joined_trans G (joined_symm G hj) (lift hu)))
    · rintro ⟨_, _, h⟩
      by_contra he
      have hsub : S ⊆ P.erase e := by
        intro f hf
        exact mem_erase.mpr ⟨fun hfEq => he (hfEq ▸ hf), hSS hf⟩
      exact h (joined_mono G hsub hsj)
  rw [← hEq]
  refine ⟨hsj, fun e he => ?_⟩
  have lift {a b : V G} := joined_mono G (erase_subset e S) (u := a) (v := b)
  rcases hconnect e he with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨lift hu, joined_trans G hsj (joined_symm G (lift hv))⟩
  · exact ⟨joined_trans G hsj (joined_symm G (lift hv)), lift hu⟩

lemma path_eq_of_forest_extension {P T : Edges G} (hP : G.forest P) (hT : G.forest T)
    (hPT : P ⊆ T) {u v : V G} (hj : G.joined P u v) : G.path P u v = G.path T u v := by
  have h : G.path T u v ⊆ G.path P u v := path_subset_of_joined G
    ((path_subset G P u v).trans hPT) (path_connected G hP hj).1
  exact Subset.antisymm
    (path_subset_of_joined G (h.trans (path_subset G P u v)) (path_connected G hT (joined_mono G hPT hj)).1) h

lemma onPath_joined {P : Edges G} (hP : G.forest P) {u v w : V G}
    (huv : G.joined P u v) (hw : G.onPath P (G.path P u v) w) :
    G.joined (G.path P u v) u w := by
  classical
  obtain ⟨hn,p,q,heq,hpos⟩ := hw
  have hp := path_connected G hP huv
  have hj : G.joined (G.path P u v) u p := by
    obtain ⟨e,he⟩ := hn
    have he' : e ∈ G.path P p q := heq ▸ he
    have hpq := path_connected G hP (mem_filter.mp he').2.1
    exact joined_trans G (hp.2 e he).1 (joined_symm G (heq.symm ▸ (hpq.2 e he').1))
  rcases hpos with hwp | hwq | ⟨e,he,hepos⟩
  · exact hwp.symm ▸ hj
  · obtain ⟨e,he⟩ := hn
    have he' : e ∈ G.path P p q := heq ▸ he
    have h := (path_connected G hP (mem_filter.mp he').2.1).1
    exact hwq.symm ▸ joined_trans G hj (heq.symm ▸ h)
  · rcases hepos with h | h
    · exact h ▸ (hp.2 e he).1
    · exact h ▸ (hp.2 e he).2

lemma degree_mono {P Q : Edges G} (hPQ : P ⊆ Q) (v : V G) : G.degree P v ≤ G.degree Q v :=
  card_le_card (cut_mono G hPQ {v})

lemma forest_ends_ne {P : Edges G} (hP : G.forest P) {e : E G} (he : e ∈ P) :
    (G.ends e).1 ≠ (G.ends e).2 := by
  intro h
  exact (hP e he).2 (h ▸ joined_refl G (P.erase e) (G.ends e).1)

/-- An edge-nonempty path in a path forest has exactly two degree-one vertices. -/
lemma path_card_degree_one {P : Edges G} {u v : V G} (hp : G.paths P)
    (hpath : (G.path P u v).Nonempty) :
    ((univ : Shore G).filter fun w => G.degree (G.path P u v) w = 1).card = 2 := by
  classical
  let A := G.path P u v
  let C := G.component A u
  obtain ⟨e, he⟩ := hpath
  have hj := (mem_filter.mp he).2.1
  have heC (e : E G) (he : e ∈ A) : (G.ends e).1 ∈ C ∧ (G.ends e).2 ∈ C := by
    have h := (path_connected G hp.1 hj).2 e he
    exact ⟨(mem_component_iff G _ _ _).mpr h.1, (mem_component_iff G _ _ _).mpr h.2⟩
  have hC : C ∈ G.components A := (mem_components_iff G _ _).mpr ⟨u, rfl⟩
  have hA : G.forest A := forest_mono G hp.1 (path_subset G P u v)
  have hrestrict : G.componentEdges A C = A := by
    ext f
    exact (mem_componentEdges G).trans ⟨And.left, fun hf => ⟨hf, (heC f hf).1⟩⟩
  have hcard := card_componentEdges_add_one G hA hC
  rw [hrestrict] at hcard
  have hdegree (w : V G) : G.degree A w = if w ∈ C then G.degree A w else 0 := by
    have h := degree_componentEdges G hC w
    rwa [hrestrict] at h
  have hpos (w : V G) (hw : w ∈ C) : 0 < G.degree A w := by
    obtain ⟨h₁, h₂⟩ := heC e he
    have hex : ∃ a ∈ C, a ≠ w := by
      by_cases h : (G.ends e).1 = w
      · exact ⟨_, h₂, fun hh => forest_ends_ne G hA he (h.trans hh.symm)⟩
      · exact ⟨_, h₁, h⟩
    obtain ⟨a, ha, hne⟩ := hex
    have hwj := (mem_component_iff G _ _ _).mp hw
    have haj := (mem_component_iff G _ _ _).mp ha
    exact card_pos.mpr (joined_trans G (joined_symm G hwj) haj {w}
      ⟨mem_singleton_self _, by simpa using hne⟩)
  have hmax (w : V G) : G.degree A w ≤ 2 :=
    (degree_mono G (path_subset G P u v) w).trans (hp.2 w)
  have hsum : (∑ w ∈ C, G.degree A w) = 2 * A.card := by
    have hreal : (∑ w : V G, (G.degree A w : ℝ)) = 2 * A.card := by
      simpa [degree] using sum_singleton_cut G A (fun _ => 1) (fun _ he => forest_ends_ne G hA he)
    have hnat : (∑ w : V G, G.degree A w) = 2 * A.card := by exact_mod_cast hreal
    calc
      _ = ∑ w : V G, if w ∈ C then G.degree A w else 0 := by rw [← sum_filter]; simp
      _ = _ := by simp_rw [← hdegree]; exact hnat
  have hc : ((univ : Shore G).filter fun w => G.degree A w = 1) = C.filter (fun w => G.degree A w = 1) := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    by_contra hn
    simpa [h, hn] using hdegree w
  have hcount : (∑ w ∈ C, G.degree A w) + (C.filter (fun w => G.degree A w = 1)).card = 2 * C.card := by
    rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ C, (2 : ℕ) := by
        apply sum_congr rfl
        intro w hw
        have hlo := hpos w hw
        have hup := hmax w
        split_ifs <;> omega
      _ = _ := by simp [mul_comm]
  change ((univ : Shore G).filter fun w => G.degree A w = 1).card = 2
  rw [hc]
  omega

end BoundedWeights.Graph
