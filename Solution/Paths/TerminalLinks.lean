module

public import Model
import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting

/-! Terminal demands and link mass in a free path forest. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

lemma terminalLinks_spec {e : E G} : e ∈ G.terminalLinks ↔
    e ∈ G.lo ∧ G.terminal (G.ends e).1 ∧ G.terminal (G.ends e).2 := by
  classical
  exact mem_filter

lemma terminalLinks_subset : G.terminalLinks ⊆ G.lo := fun _ he => (terminalLinks_spec G).mp he |>.1

lemma terminals_spec {C : Shore G} {v : V G} : v ∈ G.terminals C ↔ v ∈ C ∧ G.terminal v := by
  classical
  exact mem_filter

/-- The two endpoints of a nontrivial free path have one unit each, and an isolate has two. -/
lemma component_demand {C : Shore G} (hC : C ∈ G.components G.free) (hp : G.paths G.free)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) : ∑ v ∈ C, G.demand v = 2 := by
  classical
  let B := G.componentEdges G.free C
  have hcard : B.card + 1 = C.card := card_componentEdges_add_one G hp.1 hC
  have hdouble : (∑ v : V G, (G.degree B v : ℝ)) = 2 * B.card := by
    simpa [degree] using sum_singleton_cut G B (fun _ => 1) (fun e _ => hloop e)
  have hdouble' : (∑ v : V G, G.degree B v) = 2 * B.card := by exact_mod_cast hdouble
  have hdegrees : ∑ v ∈ C, G.degree G.free v = 2 * B.card := by
    calc
      _ = ∑ v : V G, if v ∈ C then G.degree G.free v else 0 := by rw [← sum_filter]; simp
      _ = ∑ v : V G, G.degree B v := by simp only [B, degree_componentEdges G hC]
      _ = _ := hdouble'
  have hsum : (∑ v ∈ C, G.demand v) + (∑ v ∈ C, G.degree G.free v) = 2 * C.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ C, (2 : ℕ) := by
        apply sum_congr rfl
        intro v _
        unfold demand
        have := hp.2 v
        omega
      _ = _ := by simp [mul_comm]
  omega

lemma card_terminals {C : Shore G} (hC : C ∈ G.components G.free) (hp : G.paths G.free)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) : (G.terminals C).card ≤ 2 := by
  have h₁ : (G.terminals C).card ≤ ∑ v ∈ G.terminals C, G.demand v := by
    simpa using sum_le_sum (s := G.terminals C) (f := fun _ => 1) (g := G.demand)
      (fun v hv => (terminals_spec G).mp hv |>.2)
  have h₂ : (∑ v ∈ G.terminals C, G.demand v) ≤ ∑ v ∈ C, G.demand v :=
    sum_le_sum_of_subset_of_nonneg (fun _ hv => (terminals_spec G).mp hv |>.1)
      (fun _ _ _ => Nat.zero_le _)
  exact h₁.trans (h₂.trans_eq (component_demand G hC hp hloop))

lemma sum_component_terminal_cards (P : Edges G) :
    (∑ C ∈ G.components P, (G.terminals C).card) = (G.terminals univ).card := by
  classical
  have hd : (↑(G.components P) : Set (Shore G)).PairwiseDisjoint G.terminals := by
    intro A hA B hB hn
    refine disjoint_left.mpr fun v hv₁ hv₂ => hn ?_
    exact (component_eq_of_mem G hA ((terminals_spec G).mp hv₁).1).symm.trans
      (component_eq_of_mem G hB ((terminals_spec G).mp hv₂).1)
  rw [← card_biUnion hd]
  congr 1
  ext v
  constructor
  · intro hv
    obtain ⟨D,_,hvD⟩ := mem_biUnion.mp hv
    exact (terminals_spec G).mpr ⟨mem_univ _,((terminals_spec G).mp hvD).2⟩
  · intro hv
    exact mem_biUnion.mpr ⟨G.component P v,(mem_components_iff G _ _).mpr ⟨_,rfl⟩,
      (terminals_spec G).mpr ⟨(mem_component_iff G _ _ _).mpr (joined_refl G _ _),((terminals_spec G).mp hv).2⟩⟩

lemma card_all_terminals (hp : G.paths G.free) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) :
    (G.terminals univ).card ≤ 2*G.k := by
  rw [← sum_component_terminal_cards G G.free]
  calc
    _ ≤ ∑ _ ∈ G.components G.free, (2 : ℕ) := sum_le_sum fun _ h => card_terminals G h hp hloop
    _ = _ := by simp [Graph.k,mul_comm]

lemma path_excess (K : ℚ) (x : Point G) (hx : G.pathContext K x) :
    let excess := fun v => (∑ e ∈ G.cut G.links {v}, x e) - G.demand v
    (∑ v, excess v) = 2*G.slack x ∧ (∀ v, 0 ≤ excess v) := by
  dsimp only
  obtain ⟨hlink, _, hdemand, _, _, _, _, _, _, _, _⟩ := degree_accounting G K x hx.1
  have hbranch : (∑ v : V G, ((G.degree G.free v - 2 : ℕ) : ℝ)) = 0 := by
    apply sum_eq_zero
    intro v _
    simp [Nat.sub_eq_zero_of_le (hx.2.1.2 v)]
  rw [hbranch, add_zero] at hdemand
  constructor
  · rw [sum_sub_distrib, hlink, hdemand, slack]
    ring
  · intro v
    exact sub_nonneg.mpr (demand_lower G hx.1.2.2.2.2 hx.1.2.1 v)

lemma nonterminal_mass_le (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    (A : Edges G) (hA : A ⊆ G.links)
    (hbad : ∀ e ∈ A, ¬ G.terminal (G.ends e).1 ∨ ¬ G.terminal (G.ends e).2) :
    ∑ e ∈ A, x e ≤ 2*G.slack x := by
  classical
  let select (e : E G) := if G.terminal (G.ends e).1 then (G.ends e).2 else (G.ends e).1
  have hsel (e : E G) (he : e ∈ A) : ¬ G.terminal (select e) := by
    by_cases h : G.terminal (G.ends e).1
    · simpa only [select, ite_eq_left h] using (hbad e he).resolve_left (not_not.mpr h)
    · simpa only [select, ite_eq_right h] using h
  have hmem (v : V G) : A.filter (fun e => select e = v) ⊆ G.cut G.links {v} := by
    intro e he
    obtain ⟨he, hv⟩ := mem_filter.mp he
    apply (mem_cut_iff G _ _ _).mpr
    refine ⟨hA he, ?_⟩
    simp only [mem_singleton]
    have hloop := hx.1.2.2.1.2.1 e
    change (if G.terminal (G.ends e).1 then (G.ends e).2 else (G.ends e).1) = v at hv
    by_cases h : G.terminal (G.ends e).1
    · rw [ite_eq_left h] at hv
      rw [← hv]
      simpa using hloop
    · rw [ite_eq_right h] at hv
      rw [← hv]
      simpa using hloop.symm
  obtain ⟨htotal, hpos⟩ := path_excess G K x hx
  have hsum (v : V G) : (∑ e ∈ A.filter (fun e => select e = v), x e) ≤
      (∑ e ∈ G.cut G.links {v}, x e) - G.demand v := by
    by_cases h : G.terminal v
    · have hempty : A.filter (fun e => select e = v) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he, hEq⟩ := mem_filter.mp he
        exact hsel e he (hEq.symm ▸ h)
      simpa [hempty] using hpos v
    · have hzero : G.demand v = 0 := Nat.eq_zero_of_not_pos h
      simpa [hzero] using sum_le_sum_of_subset_of_nonneg (hmem v) (f := x)
        (fun e he _ => (cut_box G hx.1.2.2.2.2 ((mem_cut_iff G _ _ _).mp he).1).1)
  calc
    _ = ∑ v : V G, ∑ e ∈ A.filter (fun e => select e = v), x e := (sum_fiberwise A select x).symm
    _ ≤ _ := (sum_le_sum fun v _ => hsum v).trans_eq htotal

private lemma terminal_bank_card (K : ℚ) (hN : G.normal K) (hp : G.paths G.free)
    (C D : Shore G) (hC : C ∈ G.components G.free) (hD : D ∈ G.components G.free) :
    (G.terminalLinks.filter (fun e => ((G.ends e).1 ∈ C ∧ (G.ends e).2 ∈ D) ∨
        ((G.ends e).2 ∈ C ∧ (G.ends e).1 ∈ D))).card ≤ 8 := by
  classical
  let pairs := (G.terminals C) ×ˢ (G.terminals D)
  have hsubset : (G.terminalLinks.filter (fun e => ((G.ends e).1 ∈ C ∧ (G.ends e).2 ∈ D) ∨
        ((G.ends e).2 ∈ C ∧ (G.ends e).1 ∈ D))) ⊆ pairs.biUnion (fun p => G.bank p.1 p.2) := by
    intro e he
    obtain ⟨he, hm⟩ := mem_filter.mp he
    obtain ⟨_, h₁, h₂⟩ := (terminalLinks_spec G).mp he
    rcases hm with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · refine mem_biUnion.mpr ⟨((G.ends e).1, (G.ends e).2), ?_, ?_⟩
      · exact mem_product.mpr ⟨(terminals_spec G).mpr ⟨hc, h₁⟩, (terminals_spec G).mpr ⟨hd, h₂⟩⟩
      · simp [bank]
    · refine mem_biUnion.mpr ⟨((G.ends e).2, (G.ends e).1), ?_, ?_⟩
      · exact mem_product.mpr ⟨(terminals_spec G).mpr ⟨hc, h₂⟩, (terminals_spec G).mpr ⟨hd, h₁⟩⟩
      · simp [bank]
  have hpairs : pairs.card ≤ 4 := by
    change ((G.terminals C) ×ˢ (G.terminals D)).card ≤ 4
    rw [card_product]
    exact (Nat.mul_le_mul (card_terminals G hC hp hN.2.1) (card_terminals G hD hp hN.2.1))
  have hcount := card_biUnion_le_card_mul pairs (fun p => G.bank p.1 p.2) 2 (fun p _ => hN.2.2.1 _ _)
  exact (card_le_card hsubset).trans (hcount.trans (Nat.mul_le_mul_right _ hpairs))

/-- lem:terminal-links -/
theorem terminal_links (G : Graph) (K : ℚ) (x : Point G) (hx : G.pathContext K x) :
    let excess := fun v => (∑ e ∈ G.cut G.links {v}, x e) - G.demand v
    (∑ v, excess v) = 2*G.slack x ∧ (∀ v, 0 ≤ excess v) ∧
    G.k - G.slack x - G.internalPrice x ≤ ∑ e ∈ G.terminalLinks, x e ∧
    ∀ C ∈ G.components G.free, ∀ D ∈ G.components G.free, C ≠ D →
      (G.terminalLinks.filter (fun e => ((G.ends e).1 ∈ C ∧ (G.ends e).2 ∈ D) ∨
        ((G.ends e).2 ∈ C ∧ (G.ends e).1 ∈ D))).card ≤ 8 := by
  classical
  obtain ⟨htotal, hpos⟩ := path_excess G K x hx
  refine ⟨htotal, hpos, ?_, fun C hC D hD _ => terminal_bank_card G K hx.1.2.2.1 hx.2.1 C D hC hD⟩
  have hbad : ∑ e ∈ G.lo \ G.terminalLinks, x e ≤ 2*G.slack x := by
    apply nonterminal_mass_le G K x hx _ (sdiff_subset.trans (lo_subset_links G))
    intro e he
    obtain ⟨hlo, hn⟩ := mem_sdiff.mp he
    by_contra h
    push Not at h
    exact hn ((terminalLinks_spec G).mpr ⟨hlo, h⟩)
  have hsplit₁ : (∑ e ∈ G.links \ G.lo, x e) + (∑ e ∈ G.lo, x e) = ∑ e ∈ G.links, x e :=
    sum_sdiff (lo_subset_links G)
  have hsplit₂ : (∑ e ∈ G.lo \ G.terminalLinks, x e) + (∑ e ∈ G.terminalLinks, x e) = ∑ e ∈ G.lo, x e :=
    sum_sdiff (terminalLinks_subset G)
  obtain ⟨_, _, _, _, _, _, _, _, hi, _, _⟩ := degree_accounting G K x hx.1
  unfold slack at hbad ⊢
  linarith only [hbad, hi, hsplit₁, hsplit₂]

end BoundedWeights
