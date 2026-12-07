module

public import Solution.Surplus.JoinContraction
import Solution.Surplus.JoinDiscount
import Solution.Graph.Connectivity
import Solution.Graph.EvenPieces

/-! The minimum parity-join price is bounded by any point satisfying its odd cuts.

The weighted induction contracts zero-cost edges and otherwise discounts a
terminal cut. This follows Sebő's proof of the T-join dominant theorem.
-/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

private lemma fractional_discount_add {A : Edges G} {c : E G → ℕ} (hc : ∀ e ∈ A, 0 < c e)
    (a : V G) (x : Point G) :
    (∑ e ∈ A, (G.discountAt c a e : ℝ) * x e) + (∑ e ∈ G.cut A {a}, x e) =
      ∑ e ∈ A, (c e : ℝ)*x e := by
  classical
  have hcut : G.cut A {a} = A.filter (· ∈ G.cut univ {a}) := by
    ext e
    simp [mem_cut_iff]
  rw [hcut,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  by_cases h : e ∈ G.cut univ {a}
  · have hsum : ((c e-1 : ℕ) : ℝ) + 1 = c e := by
      exact_mod_cast (Nat.sub_add_cancel (hc e he))
    rw [discountAt,ite_eq_left h,ite_eq_left h]
    calc
      _ = (((c e-1 : ℕ) : ℝ)+1)*x e := by rw [add_mul,one_mul]
      _ = _ := by rw [hsum]
  · simp [discountAt,h]

set_option maxHeartbeats 800000 in
/-- The weighted odd-cut bound for costs having even weight on every even edge set. -/
theorem minJoin_cost_le_fractional {A J : Edges G} (c : E G → ℕ) (x : Point G)
    (hJ : G.minJoin A (G.odd J) c J)
    (hEven : ∀ C ⊆ A, G.odd C = ∅ → Even (G.joinWeight c C))
    (hcap : ∀ S : Shore G, Odd (G.cut J S).card → 1 ≤ ∑ e ∈ G.cut A S, x e)
    (hx : ∀ e ∈ A, 0 ≤ x e) :
    (G.joinWeight c J : ℝ) ≤ ∑ e ∈ A, (c e : ℝ) * x e := by
  classical
  generalize hsize : A.card + G.joinWeight c A = n
  induction n using Nat.strongRecOn generalizing G A J c x with
  | ind n ih =>
    by_cases hO : G.odd J = ∅
    · have hJw := hJ.2.2 ∅ (empty_subset _) (by rw [odd_empty,hO])
      have hzero : G.joinWeight c J = 0 := Nat.eq_zero_of_le_zero (by simpa [joinWeight] using hJw)
      rw [hzero,Nat.cast_zero]
      exact sum_nonneg fun e he => mul_nonneg (Nat.cast_nonneg _) (hx e he)
    by_cases hzero : ∃ e ∈ A, c e = 0
    · obtain ⟨e,he,hc⟩ := hzero
      let N := G.mergeEnds e
      let B : Edges N := A.erase e
      let J₀ : Edges N := J.erase e
      have hJ₀ : J₀ ⊆ B := erase_subset_erase _ hJ.1
      obtain ⟨K,hK⟩ := exists_minJoin N c hJ₀ rfl
      have hKN : N.minJoin B (N.odd K) c K := by rw [hK.2.1]; exact hK
      have hcapN : ∀ S : Shore N, Odd (N.cut K S).card → 1 ≤ ∑ f ∈ N.cut B S, x f := by
        intro S hS
        have hp := equal_odd_vertices_cut_parity N hK.2.1 S
        have ho : Odd (N.cut J₀ S).card := by
          simp only [Nat.odd_iff,Nat.ModEq] at hp hS ⊢
          exact hp.symm.trans hS
        have hJcut : N.cut J₀ S = G.cut J (G.mergeShore e S) := cut_mergeEnds_erase G e J S
        have hAcut : N.cut B S = G.cut A (G.mergeShore e S) := cut_mergeEnds_erase G e A S
        rw [hJcut] at ho
        rw [hAcut]
        exact hcap _ ho
      have hEN : ∀ C ⊆ B, N.odd C = ∅ → Even (N.joinWeight c C) := by
        intro C hC hCodd
        have hC₀ : N.odd C = N.odd ((∅ : Edges G).erase e) := by simp [hCodd,odd_empty]
        obtain ⟨D,hDA,hD,hDcost⟩ := lift_merge_join G e he c hc hC hC₀
        rw [← hDcost]
        exact hEven D hDA (hD.trans (odd_empty G))
      have hNB : N.joinWeight c B = G.joinWeight c A := by
        have h := joinWeight_erase_add G c he
        rw [hc,add_zero] at h
        exact h
      have hcard : B.card + 1 = A.card := card_erase_add_one he
      have hlt : B.card + N.joinWeight c B < n := by omega
      have hcost := ih _ hlt N c x hKN hEN hcapN (fun f hf => hx f (mem_of_mem_erase hf)) rfl
      obtain ⟨L,hLA,hLo,hLw⟩ := lift_merge_join G e he c hc hK.1 hK.2.1
      have hJL := hJ.2.2 L hLA hLo
      have hsum : (∑ f ∈ B, (c f:ℝ)*x f) = ∑ f ∈ A, (c f:ℝ)*x f := by
        have h := sum_erase_add A (fun f => (c f:ℝ)*x f) he
        simpa only [hc,Nat.cast_zero,zero_mul,add_zero] using h
      rw [hsum] at hcost
      exact (show (G.joinWeight c J : ℝ) ≤ (G.joinWeight c L : ℝ) from by exact_mod_cast hJL).trans
        ((congrArg Nat.cast hLw).trans_le hcost)
    · have hc (e : E G) (he : e ∈ A) : 0 < c e := Nat.pos_of_ne_zero fun h => hzero ⟨e,he,h⟩
      obtain ⟨a,ha,hleaf⟩ := exists_common_join_leaf G c hc (nonempty_iff_ne_empty.mpr hO) hJ
      let d := G.discountAt c a
      have hJ' := discount_minJoin G hJ hc hEven hleaf
      have hEven' := discount_even G hc a hEven
      have hOne := hleaf J hJ
      have hA : 1 ≤ G.degree A a := hOne ▸ card_le_card (cut_mono G hJ.1 {a})
      have hdrop := joinWeight_discount_add G hc a (Subset.rfl : A ⊆ A)
      have hlt : A.card + G.joinWeight d A < n := by
        change G.joinWeight d A + G.degree A a = _ at hdrop
        omega
      have hcost := ih _ hlt G d x hJ' hEven' hcap hx rfl
      have htotal := fractional_discount_add G hc a x
      have hcut := hcap {a} (by change Odd (G.degree J a); rw [hOne]; decide)
      have hJdrop := joinWeight_discount_add G hc a hJ.1
      rw [hOne] at hJdrop
      have hdJ : (G.joinWeight d J : ℝ) + 1 = G.joinWeight c J := by exact_mod_cast hJdrop
      change (G.joinWeight d J : ℝ) ≤ _ at hcost
      change (∑ e ∈ A, (d e:ℝ)*x e) + _ = _ at htotal
      linarith

end BoundedWeights.Graph
