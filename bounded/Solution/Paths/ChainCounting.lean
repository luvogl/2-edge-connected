module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Graph.ForestPaths
import Solution.Paths.TerminalLinks

/-! Count terminal pairs on disjoint chains using their terminal degrees. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

private def activeTerminals (C : Edges G) : Shore G := by
  classical
  exact univ.filter fun v => G.terminal v ∧ 0 < G.degree C v

private lemma mem_activeTerminals {C : Edges G} {v : V G} :
    v ∈ activeTerminals G C ↔ G.terminal v ∧ 0 < G.degree C v := by
  classical
  simp [activeTerminals]

private lemma card_edges_with_ends {K : ℚ} (hN : G.normal K) (S : Shore G) (A : Edges G)
    (hA : ∀ e ∈ A, (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S) : A.card ≤ S.card * (S.card - 1) := by
  classical
  let arcs := A ×ˢ (univ : Finset Bool)
  let fiber (p : V G × V G) := arcs.filter fun a => G.arcEnds a = p
  have hsub : arcs ⊆ S.offDiag.biUnion fiber := by
    intro a ha
    have he := (mem_product.mp ha).1
    obtain ⟨hu, hv⟩ := hA a.1 he
    refine mem_biUnion.mpr ⟨G.arcEnds a, ?_, mem_filter.mpr ⟨ha, rfl⟩⟩
    cases a with
    | mk e b =>
      cases b
      · exact mem_offDiag.mpr ⟨hu, hv, hN.2.1 e⟩
      · exact mem_offDiag.mpr ⟨hv, hu, Ne.symm (hN.2.1 e)⟩
  have hnum (p : V G × V G) : (fiber p).card ≤ 2 := by
    have hm : (↑(fiber p) : Set (Arc G)).MapsTo Prod.fst (↑(G.bank p.1 p.2) : Set (E G)) := by
      intro a ha
      have heq := (mem_filter.mp ha).2
      rw [← heq]
      obtain ⟨e,b⟩ := a
      cases b <;> simp [bank, arcEnds]
    have hi : (↑(fiber p) : Set (Arc G)).InjOn Prod.fst := by
      rintro ⟨e,b⟩ ha ⟨f,c⟩ hb heq
      change e = f at heq
      subst f
      have h₁ := (mem_filter.mp ha).2
      have h₂ := (mem_filter.mp hb).2
      have hs := h₁.trans h₂.symm
      cases b <;> cases c
      · rfl
      · exact (hN.2.1 e (congrArg Prod.fst hs)).elim
      · exact (hN.2.1 e (congrArg Prod.snd hs)).elim
      · rfl
    exact (card_le_card_of_injOn Prod.fst hm hi).trans (hN.2.2.1 _ _)
  have hc := (card_le_card hsub).trans (card_biUnion_le_card_mul S.offDiag fiber 2 fun p _ => hnum p)
  have hcard : arcs.card = A.card * 2 := by simp [arcs, card_product]
  rw [hcard, offDiag_card, ← Nat.mul_sub_one] at hc
  omega

private lemma sum_chain_degrees {C : Finset (Edges G)} {P : Edges G} {t : ℕ}
    (hC : G.chainCover P C t) (v : V G) : ∑ D ∈ C, G.degree D v = G.degree P v := by
  classical
  have hcut : C.biUnion (fun D => G.cut D {v}) = G.cut P {v} := by
    ext e
    rw [← hC.1]
    simp only [mem_biUnion, mem_cut_iff]
    constructor
    · rintro ⟨D, hD, he, hc⟩
      exact ⟨⟨D, hD, he⟩, hc⟩
    · rintro ⟨⟨D, hD, he⟩, hc⟩
      exact ⟨D, hD, he, hc⟩
  have hdisj : (↑C : Set (Edges G)).PairwiseDisjoint (fun D => G.cut D {v}) := by
    intro B hB D hD hn
    exact (hC.2.2.1 B hB D hD hn).mono
      (fun e he => ((mem_cut_iff G _ _ _).mp he).1) (fun e he => ((mem_cut_iff G _ _ _).mp he).1)
  unfold degree
  rw [← hcut, card_biUnion hdisj]

private lemma activeTerminals_card {P : Edges G} {C : Finset (Edges G)} {t : ℕ}
    (hC : G.chainCover P C t) {D : Edges G} (hD : D ∈ C) : (activeTerminals G D).card ≤ t+1 := by
  classical
  obtain ⟨u, v, _, _, _, hpath, ht⟩ := hC.2.1 D hD
  apply le_trans _ ht
  apply card_le_card
  intro w hw
  obtain ⟨ht, hpos⟩ := (mem_activeTerminals G).mp hw
  obtain ⟨f, hf⟩ := card_pos.mp hpos
  obtain ⟨hfD, hcross⟩ := (mem_cut_iff G _ _ _).mp hf
  have hj : (G.ends f).1 = w ∨ (G.ends f).2 = w := by
    by_contra h
    push Not at h
    exact hcross (by simp [h.1, h.2])
  exact mem_filter.mpr ⟨mem_univ _, ht, ⟨f, hfD⟩, u, v, hpath,
    Or.inr (Or.inr ⟨f, hfD, hj⟩)⟩

private lemma activeTerminals_gap_le_degree {P D : Edges G} (hp : G.paths P)
    {u v : V G} (hpath : D = G.path P u v) :
    2 * ((activeTerminals G D).card - 1) ≤ ∑ w ∈ activeTerminals G D, G.degree D w := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hne
  · have he : activeTerminals G (∅ : Edges G) = ∅ := by
      ext w
      simp [mem_activeTerminals, degree, cut]
    simp [he]
  · let S := activeTerminals G D
    have hd : ((univ : Shore G).filter fun w => G.degree D w = 1).card = 2 := by
      rw [hpath] at hne ⊢
      exact path_card_degree_one G hp hne
    have hcount : (S.filter fun w => G.degree D w = 1).card ≤ 2 := by
      rw [← hd]
      exact card_le_card (fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩)
    have hsum : (∑ w ∈ S, G.degree D w) + (S.filter fun w => G.degree D w = 1).card = 2 * S.card := by
      rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
      calc
        _ = ∑ _ ∈ S, (2 : ℕ) := by
          apply sum_congr rfl
          intro w hw
          have hlo := ((mem_activeTerminals G).mp hw).2
          have hhi : G.degree D w ≤ 2 := by rw [hpath]; exact
            (degree_mono G (path_subset G P u v) w).trans (hp.2 w)
          split_ifs <;> omega
        _ = _ := by simp [mul_comm]
    change 2 * (S.card - 1) ≤ ∑ w ∈ S, G.degree D w
    omega

/-- The total number of candidate links with two terminals on one of the chains. -/
theorem card_local_terminal_links {K : ℚ} {x : Point G} (hx : G.pathContext K x)
    {P : Edges G} (hp : G.pathOutcome P) {C : Finset (Edges G)} {t : ℕ} (hC : G.chainCover P C t)
    (A : Edges G) (hA : ∀ e ∈ A, G.terminal (G.ends e).1 ∧ G.terminal (G.ends e).2 ∧ G.localLink C e) :
    A.card ≤ 2*G.k*(t+1) := by
  classical
  let terminals := (univ : Shore G).filter G.terminal
  let gap (D : Edges G) := (activeTerminals G D).card - 1
  have hloop := hx.1.2.2.1.2.1
  have hterms : terminals.card ≤ 2*G.k := card_all_terminals G hx.2.1 hloop
  have hgap : (∑ D ∈ C, gap D) ≤ 2*G.k := by
    have hb : (∑ D ∈ C, 2 * gap D) ≤ ∑ D ∈ C, ∑ w ∈ terminals, G.degree D w := by
      apply sum_le_sum
      intro D hD
      obtain ⟨u,v,_,_,_,hpath,_⟩ := hC.2.1 D hD
      have hsub : activeTerminals G D ⊆ terminals := fun v hv =>
        mem_filter.mpr ⟨mem_univ _, ((mem_activeTerminals G).mp hv).1⟩
      exact (activeTerminals_gap_le_degree G hp.2.2 hpath).trans
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
    rw [← mul_sum, sum_comm] at hb
    simp only [sum_chain_degrees G hC] at hb
    have hbound : (∑ w ∈ terminals, G.degree P w) ≤ terminals.card * 2 := by
      simpa [Nat.mul_comm] using sum_le_sum (s := terminals) (g := fun _ => 2) (fun w _ => hp.2.2.2 w)
    omega
  let family (D : Edges G) := A.filter fun e => (G.ends e).1 ∈ activeTerminals G D ∧
    (G.ends e).2 ∈ activeTerminals G D
  have hsub : A ⊆ C.biUnion family := by
    intro e he
    obtain ⟨ht, ht', D, hD, hdeg, hdeg'⟩ := hA e he
    exact mem_biUnion.mpr ⟨D,hD, mem_filter.mpr ⟨he, (mem_activeTerminals G).mpr ⟨ht,hdeg⟩,
      (mem_activeTerminals G).mpr ⟨ht',hdeg'⟩⟩⟩
  calc
    A.card ≤ (C.biUnion family).card := card_le_card hsub
    _ ≤ ∑ D ∈ C, (family D).card := card_biUnion_le
    _ ≤ ∑ D ∈ C, gap D * (t+1) := by
      apply sum_le_sum
      intro D hD
      have hbank := card_edges_with_ends G hx.1.2.2.1 (activeTerminals G D) (family D)
        (fun e he => (mem_filter.mp he).2)
      rw [mul_comm] at hbank
      exact hbank.trans (Nat.mul_le_mul_left (gap D) (activeTerminals_card G hC hD))
    _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ hgap

end BoundedWeights
