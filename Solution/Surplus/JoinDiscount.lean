module

public import Solution.Surplus.JoinExchange
import Solution.Graph.Connectivity
import Solution.Graph.EvenPieces

/-! Discount a terminal cut while preserving minimum joins and even circuit weights. -/

public section
noncomputable section
open Finset
open scoped symmDiff
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

lemma joinWeight_union {A B : Edges G} (c : E G → ℕ) (h : Disjoint A B) :
    G.joinWeight c (A ∪ B) = G.joinWeight c A + G.joinWeight c B := sum_union h

lemma minJoin_piece_cost {A J : Edges G} {T : Shore G} {c : E G → ℕ}
    (hJ : G.minJoin A T c J) {C : Edges G} (hC : C ⊆ A) (hEven : G.odd C = ∅) :
    G.joinWeight c (J ∩ C) ≤ G.joinWeight c (C \ J) := by
  classical
  have ho : G.odd (J ∆ C) = T := by simp [odd_symmDiff,hJ.2.1,hEven]
  have hle := hJ.2.2 (J ∆ C) (symmDiff_subset_union.trans (union_subset hJ.1 hC)) ho
  have h := joinWeight_toggle G c J C
  omega

private lemma minJoin_of_piece_cost {A J : Edges G} {T : Shore G} {c : E G → ℕ}
    (hJA : J ⊆ A) (hJT : G.odd J = T)
    (hlocal : ∀ C ⊆ A, G.odd C = ∅ → (∀ v, G.degree C v ≤ 2) →
      G.joinWeight c (J ∩ C) ≤ G.joinWeight c (C \ J)) : G.minJoin A T c J := by
  classical
  have heven (D : Edges G) (hDA : D ⊆ A) (hD : G.odd D = ∅) :
      G.joinWeight c (J ∩ D) ≤ G.joinWeight c (D \ J) := by
    induction D using Finset.strongInduction with
    | H D ih =>
      rcases D.eq_empty_or_nonempty with rfl | ⟨e,he⟩
      · simp [joinWeight]
      · obtain ⟨C,hCD,heC,hC,hdeg⟩ := exists_even_piece_of_mem G hD he
        let R := D \ C
        have hRD : R ⊂ D := (ssubset_iff_of_subset sdiff_subset).mpr ⟨e,he,fun h => (mem_sdiff.mp h).2 heC⟩
        have hR : G.odd R = ∅ := by
          rw [show R = D \ C from rfl, odd_sdiff_of_subset G hCD,hD,hC]
          simp
        have hsplit : C ∪ R = D := union_sdiff_of_subset hCD
        have hsep : Disjoint C R := sdiff_disjoint.symm
        have hi : J ∩ D = (J ∩ C) ∪ (J ∩ R) := by rw [← hsplit,inter_union_distrib_left]
        have hj : D \ J = (C \ J) ∪ (R \ J) := by rw [← hsplit,union_sdiff_distrib]
        rw [hi,hj,joinWeight_union G c (hsep.mono inter_subset_right inter_subset_right),
          joinWeight_union G c (hsep.mono sdiff_subset sdiff_subset)]
        exact add_le_add (hlocal C (hCD.trans hDA) hC hdeg) (ih R hRD (hRD.subset.trans hDA) hR)
  refine ⟨hJA,hJT,fun K hKA ho => ?_⟩
  have hD : G.odd (J ∆ K) = ∅ := by simp [odd_symmDiff,hJT,ho]
  have hle := heven (J ∆ K) (symmDiff_subset_union.trans (union_subset hJA hKA)) hD
  have h := joinWeight_toggle G c J (J ∆ K)
  rw [← symmDiff_assoc,symmDiff_self,bot_symmDiff] at h
  omega

@[expose] def discountAt (c : E G → ℕ) (a : V G) (e : E G) : ℕ :=
  if e ∈ G.cut univ {a} then c e - 1 else c e

lemma joinWeight_discount_add {A : Edges G} {c : E G → ℕ} (hc : ∀ e ∈ A, 0 < c e)
    (a : V G) {C : Edges G} (hC : C ⊆ A) :
    G.joinWeight (G.discountAt c a) C + G.degree C a = G.joinWeight c C := by
  classical
  unfold joinWeight degree
  rw [card_eq_sum_ones]
  have hcut : G.cut C {a} = C.filter (· ∈ G.cut univ {a}) := by
    ext e
    simp [mem_cut_iff]
  rw [hcut,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  by_cases h : e ∈ G.cut univ {a}
  · simp [discountAt,h, Nat.sub_add_cancel (hc e (hC he))]
  · simp [discountAt,h]

lemma discount_even {A : Edges G} {c : E G → ℕ} (hc : ∀ e ∈ A, 0 < c e) (a : V G)
    (hEven : ∀ C ⊆ A, G.odd C = ∅ → Even (G.joinWeight c C)) :
    ∀ C ⊆ A, G.odd C = ∅ → Even (G.joinWeight (G.discountAt c a) C) := by
  intro C hC ho
  have h := joinWeight_discount_add G hc a hC
  have hd : Even (G.degree C a) :=
    Nat.not_odd_iff_even.mp fun h => by
      have hh := (mem_odd_iff G C a).mpr h
      rw [ho] at hh
      exact notMem_empty _ hh
  have htot := hEven C hC ho
  rw [← h] at htot
  exact (Nat.even_add.mp htot).mpr hd

lemma discount_minJoin {A J : Edges G} {T : Shore G} {c : E G → ℕ}
    (hJ : G.minJoin A T c J) (hc : ∀ e ∈ A, 0 < c e)
    (hEven : ∀ C ⊆ A, G.odd C = ∅ → Even (G.joinWeight c C))
    {a : V G} (hleaf : ∀ K, G.minJoin A T c K → G.degree K a = 1) :
    G.minJoin A T (G.discountAt c a) J := by
  classical
  let d := G.discountAt c a
  apply minJoin_of_piece_cost G hJ.1 hJ.2.1
  intro C hCA hC hdeg
  by_contra! hn
  let P := J ∩ C
  let Q := C \ J
  have hQC : Q ⊆ C := sdiff_subset
  have hPC : P ⊆ C := inter_subset_right
  have hdP := joinWeight_discount_add G hc a (hPC.trans hCA)
  have hdQ := joinWeight_discount_add G hc a (hQC.trans hCA)
  have hle := minJoin_piece_cost G hJ hCA hC
  change G.joinWeight c P ≤ G.joinWeight c Q at hle
  change G.joinWeight d Q < G.joinWeight d P at hn
  have hsplit : C = P ∪ Q := by
    ext e
    simp only [P,Q,mem_inter,mem_sdiff,mem_union]
    tauto
  have hdisj : Disjoint P Q := disjoint_left.mpr fun e he hf => (mem_sdiff.mp hf).2 (mem_inter.mp he).1
  have hp := discount_even G hc a hEven C hCA hC
  rw [hsplit,joinWeight_union G _ hdisj] at hp
  have hpar := Nat.even_iff.mp hp
  change (G.joinWeight d P + G.joinWeight d Q) % 2 = 0 at hpar
  have hQdeg : G.degree Q a ≤ 2 := (card_le_card (cut_mono G hQC {a})).trans (hdeg a)
  have hcases : G.joinWeight c P = G.joinWeight c Q ∧ G.degree Q a = 2 ∧ G.degree P a = 0 := by
    change G.joinWeight d P + G.degree P a = G.joinWeight c P at hdP
    change G.joinWeight d Q + G.degree Q a = G.joinWeight c Q at hdQ
    omega
  let K := J ∆ C
  have hKA : K ⊆ A := symmDiff_subset_union.trans (union_subset hJ.1 hCA)
  have hKT : G.odd K = T := by simp [K,odd_symmDiff,hJ.2.1,hC]
  have hKcost : G.joinWeight c K = G.joinWeight c J := by
    have h := joinWeight_toggle G c J C
    change G.joinWeight c K + G.joinWeight c P = G.joinWeight c J + G.joinWeight c Q at h
    omega
  have hK : G.minJoin A T c K := ⟨hKA,hKT,fun L hL ho => hKcost.trans_le (hJ.2.2 L hL ho)⟩
  have hdegree : G.degree K a = 3 := by
    have hcut : G.cut P {a} = G.cut J {a} ∩ G.cut C {a} := by
      ext e
      simp only [P,mem_cut_iff,mem_inter]
      tauto
    have hdisj' : Disjoint (G.cut J {a}) (G.cut C {a}) := by
      rw [disjoint_iff_inter_eq_empty,← hcut]
      exact card_eq_zero.mp hcases.2.2
    have hCdeg : 2 ≤ G.degree C a := hcases.2.1.symm ▸ card_le_card (cut_mono G hQC {a})
    change (G.cut (J ∆ C) {a}).card = 3
    rw [cut_symmDiff,Finset.symmDiff_eq_union hdisj',card_union_of_disjoint hdisj']
    change G.degree J a + G.degree C a = 3
    have := hleaf J hJ
    have := hdeg a
    omega
  have := hleaf K hK
  omega

end BoundedWeights.Graph
