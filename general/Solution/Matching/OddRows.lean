module

public import Model
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Uncross tight odd-set constraints of the matching relaxation. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def matchingPoint (p : Point G) : Prop :=
  (∀ e, 0 ≤ p e) ∧ (∀ v, G.mass p (G.cut univ {v}) ≤ 1) ∧
    ∀ S : Shore G, Odd S.card → 2*G.mass p (G.internal univ S) ≤ (S.card : ℝ)-1

@[expose] def tightOdd (p : Point G) (S : Shore G) : Prop :=
  Odd S.card ∧ 2*G.mass p (G.internal univ S) = (S.card : ℝ)-1

theorem edge_degree_coeff (p : Point G) (I : Shore G) (e : E G)
    (hn : (G.ends e).1 ≠ (G.ends e).2) :
    (∑ v ∈ I, if e ∈ G.cut univ {v} then p e else 0) =
      (if (G.ends e).1 ∈ I then p e else 0)+(if (G.ends e).2 ∈ I then p e else 0) := by
  let u := (G.ends e).1
  let v := (G.ends e).2
  have he (k : V G) : e ∈ G.cut univ {k} ↔ k = u ∨ k = v := by
    simp only [G.mem_cut_iff,mem_univ,true_and,mem_singleton,u,v]
    by_cases h : k = (G.ends e).1
    · subst k
      simp [hn.symm]
    · by_cases h' : k = (G.ends e).2
      · subst k
        simp [hn]
      · simp [Ne.symm h,Ne.symm h',h,h']
  have hs : (I.filter fun k => e ∈ G.cut univ {k}) = I ∩ {u,v} := by
    ext k
    simp only [mem_filter,mem_inter,mem_insert,mem_singleton,he]
  rw [← sum_filter,hs,inter_comm,← filter_mem_eq_inter,sum_filter]
  rw [sum_pair hn]

theorem internal_uncross_union (p : Point G) (hp : ∀ e, 0 ≤ p e) (A B : Shore G) :
    G.mass p (G.internal univ A)+G.mass p (G.internal univ B) ≤
      G.mass p (G.internal univ (A ∪ B))+G.mass p (G.internal univ (A ∩ B)) := by
  simp only [mass,internal,sum_filter,← sum_add_distrib,mem_union,mem_inter]
  apply sum_le_sum
  intro e _
  by_cases ha : (G.ends e).1 ∈ A <;> by_cases hb : (G.ends e).2 ∈ A <;>
    by_cases hc : (G.ends e).1 ∈ B <;> by_cases hd : (G.ends e).2 ∈ B <;>
    simp [ha,hb,hc,hd,hp e]

theorem internal_uncross_diff (p : Point G) (hp : ∀ e, 0 ≤ p e) (A B : Shore G)
    (hn : ∀ e, (G.ends e).1 ≠ (G.ends e).2) :
    G.mass p (G.internal univ A)+G.mass p (G.internal univ B) ≤
      G.mass p (G.internal univ (A \ B))+G.mass p (G.internal univ (B \ A)) +
        ∑ v ∈ A ∩ B, G.mass p (G.cut univ {v}) := by
  have hDegree :
      (∑ v ∈ A ∩ B, G.mass p (G.cut univ {v})) =
        ∑ e, ((if (G.ends e).1 ∈ A ∩ B then p e else 0)+(if (G.ends e).2 ∈ A ∩ B then p e else 0)) := by
    simp only [mass,cut,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    have h := G.edge_degree_coeff p (A ∩ B) e (hn e)
    simpa only [G.mem_cut_iff,mem_univ,true_and] using h
  rw [hDegree]
  simp only [mass,internal,sum_filter,← sum_add_distrib,mem_sdiff,mem_inter]
  apply sum_le_sum
  intro e _
  by_cases ha : (G.ends e).1 ∈ A <;> by_cases hb : (G.ends e).2 ∈ A <;>
    by_cases hc : (G.ends e).1 ∈ B <;> by_cases hd : (G.ends e).2 ∈ B <;>
    simp [ha,hb,hc,hd,hp e]

private theorem odd_union_of_odd_inter {A B : Shore G} (ha : Odd A.card) (hb : Odd B.card)
    (hi : Odd (A ∩ B).card) : Odd (A ∪ B).card := by
  have h := card_union_add_card_inter A B
  rw [Nat.odd_iff] at ha hb hi ⊢
  omega

private theorem odd_diff_of_even_inter {A B : Shore G} (ha : Odd A.card) (hi : ¬ Odd (A ∩ B).card) :
    Odd (A \ B).card := by
  have he := card_sdiff_add_card_inter A B
  rw [Nat.odd_iff] at ha hi ⊢
  omega

theorem tightOdd_union (p : Point G) (hp : G.matchingPoint p) {A B : Shore G}
    (hA : G.tightOdd p A) (hB : G.tightOdd p B) (hi : Odd (A ∩ B).card) :
    G.tightOdd p (A ∪ B) := by
  have hu := G.odd_union_of_odd_inter hA.1 hB.1 hi
  have hU := hp.2.2 _ hu
  have hI := hp.2.2 _ hi
  have hUncross := G.internal_uncross_union p hp.1 A B
  have hCard := congrArg (fun n : ℕ => (n : ℝ)) (card_union_add_card_inter A B)
  push_cast at hCard
  exact ⟨hu,le_antisymm hU (by linarith only [hA.2,hB.2,hI,hCard,hUncross])⟩

theorem tightOdd_diff (p : Point G) (hp : G.matchingPoint p) (hn : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    {A B : Shore G} (hA : G.tightOdd p A) (hB : G.tightOdd p B) (hi : ¬ Odd (A ∩ B).card) :
    G.tightOdd p (A \ B) ∧ G.tightOdd p (B \ A) ∧
      ∀ v ∈ A ∩ B, G.mass p (G.cut univ {v}) = 1 := by
  have ha := G.odd_diff_of_even_inter hA.1 hi
  have hb := G.odd_diff_of_even_inter hB.1 (by rwa [inter_comm])
  have hLeft := hp.2.2 _ ha
  have hRight := hp.2.2 _ hb
  have hDeg : (∑ v ∈ A ∩ B, G.mass p (G.cut univ {v})) ≤ ((A ∩ B).card : ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s := A ∩ B) (fun v _ => hp.2.1 v)
  have hc (X Y : Shore G) : ((X \ Y).card : ℝ)+((X ∩ Y).card : ℝ) = (X.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_inter X Y
  have hc' := hc B A
  rw [inter_comm B A] at hc'
  have hu := G.internal_uncross_diff p hp.1 A B hn
  refine ⟨⟨ha,le_antisymm hLeft (by linarith only [hDeg,hu,hA.2,hB.2,hc A B,hc',hRight])⟩,
    ⟨hb,le_antisymm hRight (by linarith only [hDeg,hu,hA.2,hB.2,hc A B,hc',hLeft])⟩,?_⟩
  have he : (∑ v ∈ A ∩ B, G.mass p (G.cut univ {v})) = ((A ∩ B).card : ℝ) :=
    le_antisymm hDeg (by linarith only [hu,hA.2,hB.2,hc A B,hc',hLeft,hRight])
  intro v hv
  apply le_antisymm (hp.2.1 v)
  by_contra! h
  have H := sum_lt_sum (s := A ∩ B) (fun k _ => hp.2.1 k) ⟨v,hv,h⟩
  simp only [sum_const,nsmul_eq_mul,mul_one,he,lt_self_iff_false] at H

end WeightedECSS.Graph
