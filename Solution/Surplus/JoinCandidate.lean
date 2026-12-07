module

public import Model
import Solution.Graph.Parity
import Solution.Graph.Connectivity
import Solution.Surplus.TreeBackups

/-! Replace tree edges of a join by their backups, preserving feasibility and the temporary cost bound. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

theorem join_candidate_feasible {B T J : Edges G} {a : E G → E G}
    (ht : G.backups B T a) (hO : G.odd J = G.odd T) :
    G.feasible (T ∪ (J \ T) ∪ (J ∩ T).image a) := by
  classical
  let H := T ∪ (J \ T) ∪ (J ∩ T).image a
  have hTH : T ⊆ H := subset_union_left.trans subset_union_left
  intro S hS
  obtain ⟨p,hp⟩ := hS.1
  obtain ⟨q,hq⟩ : ∃ q : V G, q ∉ S := by
    by_contra hh
    push Not at hh
    exact hS.2 (eq_univ_of_forall hh)
  have hpos : 0 < (G.cut T S).card := card_pos.mpr (ht.1.2 p q S ⟨hp,hq⟩)
  by_cases htwo : 2 ≤ (G.cut T S).card
  · exact htwo.trans (card_le_card (cut_mono G hTH S))
  obtain ⟨f,hf⟩ := card_eq_one.mp (show (G.cut T S).card = 1 by omega)
  have hfS : f ∈ G.cut T S := hf ▸ mem_singleton_self f
  have hJpos : 0 < (G.cut J S).card := by
    have hpar := equal_odd_vertices_cut_parity G hO S
    rw [hf,card_singleton] at hpar
    change (G.cut J S).card % 2 = 1 at hpar
    omega
  obtain ⟨e,he⟩ := card_pos.mp hJpos
  obtain ⟨heJ,heS⟩ := (mem_cut_iff G _ _ _).mp he
  have two_edges (b : E G) (hb : b ∈ H) (hbT : b ∉ T)
      (hbs : ¬ ((G.ends b).1 ∈ S ↔ (G.ends b).2 ∈ S)) : 2 ≤ (G.cut H S).card := by
    have hF := cut_mono G hTH S hfS
    have hB := (mem_cut_iff G _ _ _).mpr ⟨hb,hbs⟩
    have hne : f ≠ b := fun h => hbT (h ▸ ((mem_cut_iff G _ _ _).mp hfS).1)
    simpa only [card_pair hne] using card_le_card (insert_subset hF (singleton_subset_iff.mpr hB))
  by_cases heT : e ∈ T
  · have hef : e = f := mem_singleton.mp (hf ▸ (mem_cut_iff G _ _ _).mpr ⟨heT,heS⟩)
    subst e
    obtain ⟨ha,hr⟩ := ht.2.2.2 f heT
    have hroute := (mem_filter.mp hr).2
    have hab : ¬ ((G.ends (a f)).1 ∈ S ↔ (G.ends (a f)).2 ∈ S) :=
      fun h => hroute.2 ((joined_erase_iff_of_singleton_cut G hf hroute.1).mpr h)
    exact two_edges (a f) (mem_union_right _ (mem_image_of_mem a (mem_inter.mpr ⟨heJ,heT⟩)))
      (mem_sdiff.mp ha).2 hab
  · exact two_edges e (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨heJ,heT⟩))) heT heS

lemma temporary_cost_one {B : Edges G} (hm : G.minCost = 1) {e : E G}
    (he : e ∈ G.surplus.free ∪ B) : (if e ∈ B then 1 else G.c e) = 1 := by
  by_cases h : e ∈ B
  · simp [h]
  · have hf := (mem_union.mp he).resolve_right h
    have hz := (mem_free_iff G.surplus (show E G.surplus from e)).mp hf
    simp only [ite_eq_right h,cost_eq_one_add_surplus G hm e,hz,add_zero]

private lemma temporary_union_le (B A C : Edges G) :
    G.temporary B (A ∪ C) ≤ G.temporary B A + G.temporary B C := by
  classical
  rw [temporary,temporary,temporary,← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun e _ => by
    split
    · exact zero_le_one
    · exact G.nonneg e)

theorem join_candidate_price (hn : 2 ≤ G.n) (hm : G.minCost = 1)
    {B T J : Edges G} {a : E G → E G} (ht : G.backups B T a) :
    let H := T ∪ (J \ T) ∪ (J ∩ T).image a
    (G.price H : ℝ) ≤ (G.n:ℝ)-1 + G.temporary B J + G.surplus.price B := by
  classical
  let H := T ∪ (J \ T) ∪ (J ∩ T).image a
  let f (e : E G) : ℚ := if e ∈ B then 1 else G.c e
  have hnonneg (e : E G) : 0 ≤ f e := by
    unfold f
    split
    · exact zero_le_one
    · exact G.nonneg e
  have hT : G.temporary B T = ((G.n-1 : ℕ) : ℚ) := by
    unfold temporary
    calc
      _ = ∑ _ ∈ T, (1 : ℚ) := sum_congr rfl fun _ h => temporary_cost_one G hm (ht.2.1 h)
      _ = _ := by simp [tree_card G ht.1 (by omega)]
  have ha : G.temporary B ((J ∩ T).image a) ≤ G.temporary B (J ∩ T) := by
    unfold temporary
    refine (sum_image_le_of_nonneg (fun e _ => hnonneg e)).trans_eq ?_
    apply sum_congr rfl
    intro e he
    change f (a e) = f e
    unfold f
    rw [temporary_cost_one G hm (mem_sdiff.mp (ht.2.2.2 e (mem_inter.mp he).2).1).1,
      temporary_cost_one G hm (ht.2.1 (mem_inter.mp he).2)]
  have hJ : G.temporary B (J \ T) + G.temporary B (J ∩ T) = G.temporary B J := by
    change (∑ e ∈ J \ T, f e) + (∑ e ∈ J ∩ T, f e) = ∑ e ∈ J, f e
    have heq : J \ (J ∩ T) = J \ T := by
      ext e
      simp only [mem_sdiff,mem_inter]
      tauto
    simpa only [heq] using (sum_sdiff (f := f) (inter_subset_left : J ∩ T ⊆ J))
  have hTemp : G.temporary B H ≤ ((G.n-1 : ℕ) : ℚ) + G.temporary B J := by
    have h := temporary_union_le G B (T ∪ (J \ T)) ((J ∩ T).image a)
    have h' := temporary_union_le G B T (J \ T)
    change G.temporary B H ≤ _ at h
    rw [hT] at h'
    linarith only [h,h',ha,hJ]
  have hprices : G.price H = G.temporary B H + G.surplus.price (H ∩ B) := by
    unfold price temporary
    calc
      _ = ∑ e ∈ H, (f e + if e ∈ B then G.surplus.c e else 0) := by
        apply sum_congr rfl
        intro e _
        by_cases h : e ∈ B
        · simpa [f,h] using cost_eq_one_add_surplus G hm e
        · simp [f,h]
      _ = _ := by
        let g (e : E G) : ℚ := G.surplus.c e
        have hg : (∑ e ∈ H, if e ∈ B then g e else 0) = ∑ e ∈ H ∩ B, g e := by
          rw [← sum_filter]
          congr 1
        change _ = (∑ e ∈ H, f e) + ∑ e ∈ H ∩ B, g e
        rw [sum_add_distrib]
        exact congrArg ((∑ e ∈ H, f e) + ·) hg
  have hSc : G.surplus.price (H ∩ B) ≤ G.surplus.price B :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ => G.surplus.nonneg e
  have hTreal : (G.temporary B H : ℝ) ≤ (G.n : ℝ)-1 + G.temporary B J := by
    have h : (G.temporary B H : ℝ) ≤ ((G.n-1 : ℕ) : ℝ) + G.temporary B J := by exact_mod_cast hTemp
    simpa only [Nat.cast_sub (by omega : 1 ≤ G.n),Nat.cast_one] using h
  have hPriceReal : (G.price H : ℝ) ≤ (G.temporary B H : ℝ) + G.surplus.price B := by
    have h : G.price H ≤ G.temporary B H + G.surplus.price B := by
      rw [hprices]
      exact add_le_add_right hSc _
    exact_mod_cast h
  linarith only [hPriceReal,hTreal]

theorem join_candidate_price_of_temporary_bound (hn : 2 ≤ G.n) (hm : G.minCost = 1) (x : Point G)
    {B T J : Edges G} {a : E G → E G} (ht : G.backups B T a) (hj : (G.temporary B J : ℝ) ≤ G.z x/2) :
    let H := T ∪ (J \ T) ∪ (J ∩ T).image a
    (G.price H : ℝ) ≤ (G.n:ℝ)-1 + G.z x/2 + G.surplus.price B :=
  (join_candidate_price G hn hm ht).trans (by linarith only [hj])

end BoundedWeights
