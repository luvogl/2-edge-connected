module

public import Model
public import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Graph.ForestPaths
import Solution.Graph.RobustConnectivity

/-! A component of a path forest with edges is the path between its degree-one vertices. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

lemma incident_of_positive_degree {A : Edges G} {u : V G} (hu : 0 < G.degree A u) :
    ∃ e ∈ A, (G.ends e).1 = u ∨ (G.ends e).2 = u := by
  classical
  obtain ⟨e,he⟩ := card_pos.mp hu
  obtain ⟨heA,hcross⟩ := (mem_cut_iff G _ _ _).mp he
  refine ⟨e,heA,?_⟩
  by_contra hn
  push Not at hn
  exact hcross (by simp [hn.1,hn.2])

/-- Only the two given endpoints can be degree-one vertices on a nontrivial forest path. -/
lemma degree_one_of_path {P : Edges G} (hp : G.forest P) {u v w : V G}
    (hdeg : G.degree (G.path P u v) w = 1) : w = u ∨ w = v := by
  classical
  by_contra hn
  push Not at hn
  let A := G.path P u v
  obtain ⟨e,he⟩ := card_eq_one.mp hdeg
  have heA : e ∈ A := ((mem_cut_iff G A {w} e).mp (he ▸ mem_singleton_self e)).1
  have hends : (G.ends e).1 = w ∨ (G.ends e).2 = w := by
    have heS := ((mem_cut_iff G A {w} e).mp (he ▸ mem_singleton_self e)).2
    by_contra h
    push Not at h
    exact heS (by simp [h.1,h.2])
  have hcut : G.cut (A.erase e) {w} = ∅ := by rw [cut_erase, he]; simp
  have hno (r : V G) (hr : r ≠ w) (h : G.joined (A.erase e) r w) : False :=
    hr (mem_singleton.mp (((joined_iff G _ _ _).mp h {w} hcut).mpr (mem_singleton_self w)))
  have hu := (path_connected G hp (mem_filter.mp heA).2.1).1
  change G.joined A u v at hu
  rw [← insert_erase heA,joined_insert_iff] at hu
  have hsub : A.erase e ⊆ P.erase e := fun f hf =>
    mem_erase.mpr ⟨(mem_erase.mp hf).1,path_subset G P u v (mem_erase.mp hf).2⟩
  rcases hu with hj | ⟨hj,hj'⟩ | ⟨hj,hj'⟩
  · exact (mem_filter.mp heA).2.2 (joined_mono G hsub hj)
  · rcases hends with h | h
    · exact hno u (Ne.symm hn.1) (h ▸ hj)
    · exact hno v (Ne.symm hn.2) (h ▸ joined_symm G hj')
  · rcases hends with h | h
    · exact hno v (Ne.symm hn.2) (h ▸ joined_symm G hj')
    · exact hno u (Ne.symm hn.1) (h ▸ hj)

lemma path_endpoint_degree {P : Edges G} (hp : G.paths P)
    {u v : V G} (hn : (G.path P u v).Nonempty) :
    G.degree (G.path P u v) u = 1 ∧ G.degree (G.path P u v) v = 1 := by
  classical
  let L := (univ : Shore G).filter (fun w => G.degree (G.path P u v) w = 1)
  have hL : L.card = 2 := path_card_degree_one G hp hn
  have hs : L ⊆ {u,v} := fun w hw => by
    simpa only [mem_insert,mem_singleton] using degree_one_of_path G hp.1 (mem_filter.mp hw).2
  have hcard : ({u,v} : Shore G).card ≤ 2 := by
    by_cases he : u = v
    · simp [he]
    · simp [card_pair he]
  have heq := eq_of_subset_of_card_le hs (hcard.trans_eq hL.symm)
  have hu : u ∈ L := heq.symm ▸ mem_insert_self u {v}
  have hv : v ∈ L := heq.symm ▸ mem_insert_of_mem (mem_singleton_self v)
  exact ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩

lemma component_degree_one_count {P : Edges G} (hp : G.paths P)
    {C : Shore G} (hC : C ∈ G.components P)
    (hn : (G.componentEdges P C).Nonempty) : (C.filter (fun w => G.degree P w = 1)).card = 2 := by
  classical
  let A := G.componentEdges P C
  obtain ⟨e,he⟩ := hn
  have heP := ((mem_componentEdges G).mp he).1
  have ha := ((mem_componentEdges G).mp he).2
  have hb := (componentEnds G hC heP).mp ha
  have hpos (w : V G) (hw : w ∈ C) : 0 < G.degree P w := by
    have H (z : V G) (hz : z ∈ C) (hn : z ≠ w) : 0 < G.degree P w := by
      have hj := joined_mono G (fun f hf => ((mem_componentEdges G).mp hf).1)
        (joined_componentEdges_of_mem G hC hw hz)
      exact card_pos.mpr (hj {w} ⟨mem_singleton_self _,fun h => hn (mem_singleton.mp h)⟩)
    by_cases hw' : (G.ends e).1 = w
    · exact H _ hb (fun h => forest_ends_ne G hp.1 heP (hw'.trans h.symm))
    · exact H _ ha hw'
  have hsum : (∑ w ∈ C, G.degree P w) = 2*A.card := by
    have hreal : (∑ w : V G, (G.degree A w : ℝ)) = 2*A.card := by
      simpa [degree] using sum_singleton_cut G A (fun _ => 1)
        (fun _ hf => forest_ends_ne G hp.1 ((mem_componentEdges G).mp hf).1)
    have hnat : (∑ w : V G, G.degree A w) = 2*A.card := by exact_mod_cast hreal
    simp only [A,degree_componentEdges G hC] at hnat
    have hfilter : (univ : Shore G).filter (· ∈ C) = C := by
      ext w
      simp
    rwa [← sum_filter,hfilter] at hnat
  have htotal : (∑ w ∈ C, G.degree P w) + (C.filter (fun w => G.degree P w = 1)).card = 2*C.card := by
    rw [card_eq_sum_ones,sum_filter,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ C, (2 : ℕ) := by
        apply sum_congr rfl
        intro w hw
        have h₁ := hpos w hw
        have h₂ := hp.2 w
        split_ifs <;> omega
      _ = _ := by simp [mul_comm]
  have hcard : A.card + 1 = C.card := card_componentEdges_add_one G hp.1 hC
  omega

theorem component_is_path {P : Edges G} (hp : G.paths P)
    {C : Shore G} (hC : C ∈ G.components P) (hn : (G.componentEdges P C).Nonempty) :
    ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ G.degree P u = 1 ∧ G.degree P v = 1 ∧
      G.path P u v = G.componentEdges P C := by
  classical
  obtain ⟨u,v,huv,he⟩ := card_eq_two.mp (component_degree_one_count G hp hC hn)
  obtain ⟨huC,hu⟩ := mem_filter.mp (he.symm ▸ mem_insert_self u {v})
  obtain ⟨hvC,hv⟩ := mem_filter.mp (he.symm ▸ mem_insert_of_mem (mem_singleton_self v))
  let A := G.componentEdges P C
  let B := G.path P u v
  have hB : B ⊆ A := path_subset_of_joined G (fun f hf => ((mem_componentEdges G).mp hf).1)
    (joined_componentEdges_of_mem G hC huC hvC)
  have hBn : B.Nonempty := by
    have hj := (path_connected G hp.1 (joined_mono G (fun f hf => ((mem_componentEdges G).mp hf).1)
      (joined_componentEdges_of_mem G hC huC hvC))).1
    exact (hj {u} ⟨mem_singleton_self _,fun h => huv (mem_singleton.mp h).symm⟩).mono
      (fun f hf => ((mem_cut_iff G _ _ _).mp hf).1)
  let D := G.component B u
  have huD : u ∈ D := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
  have hdegree (w : V G) (hw : w ∈ D) : G.degree B w = G.degree P w := by
    have hle : G.degree B w ≤ G.degree P w := degree_mono G (path_subset G P u v) w
    have hpos : 0 < G.degree B w := by
      have hwu := (mem_component_iff G _ _ _).mp hw
      by_cases heq : w = u
      · exact heq.symm ▸ (show 0 < G.degree B u from (path_endpoint_degree G hp hBn).1.symm ▸ Nat.one_pos)
      have hj := joined_symm G hwu
      exact card_pos.mpr (hj {w} ⟨mem_singleton_self _,by simp [Ne.symm heq]⟩)
    have h2 := hp.2 w
    by_cases h1 : G.degree B w = 1
    · rcases degree_one_of_path G hp.1 h1 with h | h
      · exact h1.trans (h.symm ▸ hu).symm
      · exact h1.trans (h.symm ▸ hv).symm
    · omega
  have hAD : A ⊆ B := by
    have hcut : G.cut A D = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
      have heA := (mem_cut_iff G _ _ _).mp he
      have heP := ((mem_componentEdges G).mp heA.1).1
      obtain ⟨w,hw,hwend⟩ : ∃ w ∈ D, (G.ends e).1 = w ∨ (G.ends e).2 = w := by
        by_cases h : (G.ends e).1 ∈ D
        · exact ⟨_,h,Or.inl rfl⟩
        · by_cases h' : (G.ends e).2 ∈ D
          · exact ⟨_,h',Or.inr rfl⟩
          · exact (heA.2 (iff_of_false h h')).elim
      have hsub := cut_mono G (path_subset G P u v) ({w} : Shore G)
      have hcard : (G.cut B {w}).card = (G.cut P {w}).card := hdegree w hw
      have hcutEq := eq_of_subset_of_card_le hsub hcard.ge
      have hmem : e ∈ G.cut P {w} := by
        refine (mem_cut_iff G _ _ _).mpr ⟨heP,?_⟩
        simp only [mem_singleton]
        rcases hwend with h | h
        · exact fun hiff => forest_ends_ne G hp.1 heP (h.trans (hiff.mp h).symm)
        · exact fun hiff => forest_ends_ne G hp.1 heP ((hiff.mpr h).trans h.symm)
      have heB := ((mem_cut_iff G _ _ _).mp (hcutEq.symm ▸ hmem)).1
      exact (eq_empty_iff_forall_notMem.mp (cut_component G B u)) e
        ((mem_cut_iff G _ _ _).mpr ⟨heB,heA.2⟩)
    have hCD : C ⊆ D := fun w hw =>
      ((joined_iff G _ _ _).mp (joined_componentEdges_of_mem G hC huC hw) D hcut).mp huD
    intro e he
    have huC := ((mem_componentEdges G).mp he).2
    have huD := hCD huC
    have hsub := cut_mono G (path_subset G P u v) ({(G.ends e).1} : Shore G)
    have hcard := hdegree (G.ends e).1 huD
    have hcutEq := eq_of_subset_of_card_le hsub hcard.ge
    have heP := ((mem_componentEdges G).mp he).1
    have hecut : e ∈ G.cut P {(G.ends e).1} :=
      (mem_cut_iff G _ _ _).mpr ⟨heP,by simp [Ne.symm (forest_ends_ne G hp.1 heP)]⟩
    exact ((mem_cut_iff G _ _ _).mp (hcutEq.symm ▸ hecut)).1
  exact ⟨u,huC,v,hvC,huv,hu,hv,Subset.antisymm hB hAD⟩

end BoundedWeights.Graph
