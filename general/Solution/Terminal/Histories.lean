module

public import Solution.Ascending.MergerAccounting
public import Solution.Terminal.Rows
public import Solution.Terminal.EntryRows
import Solution.Ascending.SmallCertificates
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! A ready history provides a valid terminal instance and its individual
demand inequalities on every feasible incidence vector. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

namespace Graph

variable {G : Graph} (a : Climb G)

private theorem terminal_block_in_working {i : ℕ} {A : Edges G} {C B : Shore G}
    (hB : B ∈ a.candidateBlocks i A C) :
    B ∈ G.components (A \ G.exposedBridges a.x A (a.reserve i A)) := by
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hB
  exact (mem_filter.mp (mem_filter.mp hv).1).1

private theorem terminal_block_in_kid {i : ℕ} {A : Edges G} {C B : Shore G}
    (hB : B ∈ a.candidateBlocks i A C) :
    ∃ v ∈ a.kids i C, B ⊆ v := by
  obtain ⟨v,hv,hBv⟩ := mem_biUnion.mp hB
  exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp (mem_filter.mp hBv).1).2⟩

private theorem component_eq_of_working_cut_empty {x : Point G} {A R : Edges G} {B : Shore G}
    (hB : B ∈ G.working x A R) (hcut : G.cut A B = ∅) : B ∈ G.components A := by
  obtain ⟨v,rfl⟩ := (mem_components_iff G _ _).mp hB
  refine (mem_components_iff G A _).mpr ⟨v,?_⟩
  ext w
  constructor
  · intro h
    exact (joined_iff G A _ _).mp ((mem_component_iff G A _ _).mp h) _ hcut |>.mp
      ((mem_component_iff G _ _ _).mpr (joined_refl G _ _))
  · intro h
    exact (mem_component_iff G A _ _).mpr (joined_mono G sdiff_subset ((mem_component_iff G _ _ _).mp h))

private theorem terminal_label_endpoints {i : ℕ} {A : Edges G} {C : Shore G} {e : E G}
    (he : e ∈ a.candidates i A C) :
    ∃ v ∈ a.candidateBlocks i A C, ∃ w ∈ a.candidateBlocks i A C, v ≠ w ∧
      (G.ends e).1 ∈ v ∧ (G.ends e).2 ∈ w := by
  obtain ⟨heX,heL,heR⟩ := mem_filter.mp he
  obtain ⟨v,hv,hvL⟩ := mem_biUnion.mp heL
  obtain ⟨w,hw,hwR⟩ := mem_biUnion.mp heR
  refine ⟨v,hv,w,hw,?_,hvL,hwR⟩
  intro hn
  obtain ⟨D,hD,heD⟩ := (mem_filter.mp heX).2
  obtain ⟨F,hF,hvF⟩ := terminal_block_in_kid a hv
  have heFL := hvF hvL
  have heFR := hvF (hn.symm ▸ hwR)
  have heCut := (G.mem_cut_iff univ D e).mp heD
  have hD' : D ∈ G.components (univ \ a.rest i) := (mem_filter.mp hD).1
  have hF' : F ∈ G.components (univ \ a.rest i) := (mem_filter.mp hF).1
  by_cases hDF : D = F
  · subst D
    exact heCut.2 (iff_of_true heFL heFR)
  · have hh := disjoint_left.mp (G.components_disjoint _ D hD' F hF' hDF)
    exact heCut.2 (iff_of_false (fun h => hh h heFL) (fun h => hh h heFR))

theorem Climb.terminalAt_terminalOK {t : Trace G} {i : ℕ} {C : Shore G} {T : Terminal G}
    (hT : a.terminalAt t i C T) : G.terminalOK T := by
  refine ⟨?_,?_,?_⟩
  · intro B hB
    have hB' := terminal_block_in_working a (hT.1 ▸ hB)
    refine ⟨G.components_nonempty _ hB', ?_⟩
    have h := hT.2.2.2 B hB
    by_cases hc : G.cut (t.entry i) B = ∅
    · simp only [hc,ite_true] at h
      rw [h.1,h.2]
      simp
    · rw [ite_eq_right hc] at h
      obtain ⟨hd,v,_,_,_,P,_,hP,heq⟩ := h
      rw [hd,heq]
      exact ⟨Or.inl rfl,hP.1⟩
  · intro B hB D hD hne
    exact G.components_disjoint _ B (terminal_block_in_working a (hT.1 ▸ hB))
      D (terminal_block_in_working a (hT.1 ▸ hD)) hne
  · intro e he
    rw [hT.1]
    exact terminal_label_endpoints a (hT.2.1 ▸ he)

private theorem terminalAt_labels_subset {t : Trace G} {i : ℕ} {C : Shore G} {T : Terminal G}
    (hT : a.terminalAt t i C T) : T.labels ⊆ a.rest i := by
  rw [hT.2.1]
  intro e he
  have hn : e ∈ a.now i := (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).1
  rw [a.band_eq_rest_diff] at hn
  exact (mem_sdiff.mp hn).1

private theorem mass_cut_split (x : Point G) {A B : Edges G} (h : B ⊆ A) (C : Shore G) :
    G.mass x (G.cut B C) + G.mass x (G.cut (A \ B) C) = G.mass x (G.cut A C) := by
  have he : G.cut (A \ B) C = G.cut A C \ G.cut B C := by
    ext e
    simp only [mem_cut_iff, mem_sdiff]
    tauto
  rw [he,add_comm]
  exact sum_sdiff (cut_mono G h C)

private theorem terminal_isolated_cut {t : Trace G} {i : ℕ} {C B : Shore G}
    (hready : a.ready t i) (hlarge : a.large i C) (hB : B ∈ a.candidateBlocks i (t.entry i) C)
    (hb : G.cut (t.entry i) B = ∅) : G.proper B ∧ G.cut (a.rest i) B = G.cut univ B := by
  have hB0 : B ∈ G.components (t.entry i) :=
    component_eq_of_working_cut_empty (terminal_block_in_working a hB) hb
  have hpre : G.components (t.entry i) = a.parts i := hready.2.2.2.2.2.1.2.2
  have hB1 : B ∈ G.components (univ \ a.rest i) := by
    change B ∈ a.parts i
    exact hpre ▸ hB0
  obtain ⟨v,hv,hBv⟩ := terminal_block_in_kid a hB
  have hcount : 2 ≤ (a.kids i C).card := by
    have hh := hlarge.2
    have hL : 2 ≤ largeL := by norm_num [largeL]
    omega
  have hvP := a.kid_proper i C hcount v hv
  refine ⟨⟨G.components_nonempty _ hB0,fun h => hvP.2
    (eq_univ_of_forall (fun u => hBv (h.symm ▸ mem_univ u)))⟩,?_⟩
  apply Subset.antisymm (cut_mono G (subset_univ _) _)
  intro e he
  obtain ⟨_,hcut⟩ := (G.mem_cut_iff univ B e).mp he
  refine (G.mem_cut_iff (a.rest i) B e).mpr ⟨?_,hcut⟩
  by_contra hn
  obtain ⟨u,rfl⟩ := (mem_components_iff G _ _).mp hB1
  have hc := joined_of_mem G (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
  simp only [mem_component_iff] at hcut
  exact hcut ⟨fun h => joined_trans G h hc,fun h => joined_trans G h (joined_symm G hc)⟩

theorem Climb.terminalAt_certified {t : Trace G} {i : ℕ} {C : Shore G} {T : Terminal G}
    (hready : a.ready t i) (hlarge : a.large i C) (hT : a.terminalAt t i C T) : G.certified T := by
  intro B hB
  let A := t.entry i
  let R := a.rest i
  let L := a.reserve i A ∪ R
  have hTsub := terminalAt_labels_subset a hT
  have hTsubL : T.labels ⊆ L := hTsub.trans subset_union_right
  have h := hT.2.2.2 B hB
  by_cases hb : G.cut A B = ∅
  · rw [ite_eq_left hb] at h
    obtain ⟨hproper,hboundary⟩ := terminal_isolated_cut a hready hlarge (hT.1 ▸ hB) hb
    apply G.generated_congr (G.generated_cut_row B hproper)
    intro x
    have hsplit := mass_cut_split x hTsub B
    rw [hboundary] at hsplit
    rw [demandSlack,h.1,h.2,G.evalPenalty_sorted]
    simp only [List.map_nil,List.sum_nil,add_zero,Nat.cast_ofNat]
    linarith only [hsplit]
  · rw [ite_eq_right hb] at h
    obtain ⟨hd,v,_,_,hv,P,hP,_,hpen⟩ := h
    obtain ⟨f,hcut⟩ := card_eq_one.mp (mem_filter.mp hv).2
    have hhist := hready.2.2.2.1
    have hreset := hready.2.2.2.2.1
    have hpre := hready.2.2.2.2.2.1
    apply G.generated_congr (a.entry_generated hready.1 hhist hreset hpre hcut hP)
    intro x
    have hsplit := mass_cut_split x hTsubL B
    rw [demandSlack,hd,hpen,G.evalPenalty_append_coords]
    simp only [Nat.cast_one]
    linarith only [hsplit]

theorem Climb.terminalAt_demandHolds {t : Trace G} {i : ℕ} {C : Shore G} {T : Terminal G}
    (hready : a.ready t i) (hlarge : a.large i C) (hT : a.terminalAt t i C T) :
    ∀ O, G.integral O → ∀ B ∈ T.blocks, G.demandHolds T B (G.incidence O) := by
  intro O hO B hB
  let A := t.entry i
  let R := a.rest i
  let y := G.incidence O
  let L := a.reserve i A ∪ R
  have hB' : B ∈ a.candidateBlocks i A C := hT.1 ▸ hB
  have hTsub := terminalAt_labels_subset a hT
  have hTsubL : T.labels ⊆ L := hTsub.trans subset_union_right
  have h := hT.2.2.2 B hB
  change 0 ≤ G.mass y (G.cut T.labels B) + G.evalPenalty (T.penalty B) y - T.demand B
  by_cases hb : G.cut A B = ∅
  · rw [ite_eq_left hb] at h
    obtain ⟨hproper,hboundary⟩ := terminal_isolated_cut a hready hlarge hB' hb
    have hmass := (G.ordinary_incidence hO).1.2 B hproper
    have hsplit := mass_cut_split y hTsub B
    change _ = G.mass y (G.cut R B) at hsplit
    rw [hboundary] at hsplit
    rw [h.1,h.2,G.evalPenalty_sorted]
    simp only [List.map_nil,List.sum_nil,add_zero,Nat.cast_ofNat]
    linarith
  · rw [ite_eq_right hb] at h
    obtain ⟨hd,v,_,_,_,P,_,hcert,he⟩ := h
    have hmass := (hcert.2.2.2 O hO).1
    change 1 ≤ G.mass y (G.cut L B) + G.evalPenalty P y at hmass
    have hsplit := mass_cut_split y hTsubL B
    rw [hd,he,G.evalPenalty_append_coords]
    simp only [Nat.cast_one]
    linarith

theorem hist_terminalOK_and_demands {d : Guide G} {p : Grid} {T : Terminal G}
    (hT : G.hist d p T) :
    G.terminalOK T ∧ ∀ O, G.integral O → ∀ B ∈ T.blocks, G.demandHolds T B (G.incidence O) := by
  obtain ⟨x,t,i,C,hready,hlarge,hterminal⟩ := hT
  let a : Climb G := ⟨d,p,x⟩
  exact ⟨a.terminalAt_terminalOK hterminal, a.terminalAt_demandHolds hready hlarge hterminal⟩

end Graph
end WeightedECSS
