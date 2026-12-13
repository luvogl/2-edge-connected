module

public import Solution.Matching.OddRows
import Solution.Graph.Connectivity
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! Complete a fractional matching to a perfect one by adding a second copy and slack links. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

abbrev MirrorVertex (G : Graph) := V G × Bool
abbrev MirrorLabel (G : Graph) := (E G × Bool) ⊕ V G

@[expose] def mirrorEnds (G : Graph) : MirrorLabel G → MirrorVertex G × MirrorVertex G
  | .inl (e,b) => (((G.ends e).1,b),((G.ends e).2,b))
  | .inr v => ((v,false),(v,true))

theorem mirrorEnds_ne (G : Graph) (hn : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (e : MirrorLabel G) :
    (mirrorEnds G e).1 ≠ (mirrorEnds G e).2 := by
  rcases e with ⟨e,b⟩ | v
  · intro h
    exact hn e (congrArg Prod.fst h)
  · simp [mirrorEnds]

@[expose] def mirrorLayer (G : Graph) (S : Finset (MirrorVertex G)) (b : Bool) : Shore G :=
  univ.filter (fun v => (v,b) ∈ S)

@[expose] def mirrorDiff (G : Graph) (S : Finset (MirrorVertex G)) : Shore G :=
  (mirrorLayer G S false \ mirrorLayer G S true) ∪ (mirrorLayer G S true \ mirrorLayer G S false)

private theorem mirrorDiff_card (G : Graph) (S : Finset (MirrorVertex G)) :
    (mirrorDiff G S).card + 2*(mirrorLayer G S false ∩ mirrorLayer G S true).card = S.card := by
  let L := mirrorLayer G S false
  let R := mirrorLayer G S true
  have he : S.card = L.card+R.card := by
    have h : S.card = ∑ v : MirrorVertex G, if v ∈ S then 1 else 0 := by rw [← sum_filter]; simp
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib] at h
    simp only [← sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at h
    rw [Nat.add_comm]
    simpa [L,R,mirrorLayer] using h
  have hdis : Disjoint (L \ R) (R \ L) := by
    apply disjoint_left.mpr
    intro v hv hw
    exact (mem_sdiff.mp hv).2 (mem_sdiff.mp hw).1
  change ((L \ R) ∪ (R \ L)).card + 2*(L ∩ R).card = S.card
  rw [card_union_of_disjoint hdis,he]
  have hl := card_sdiff_add_card_inter L R
  have hr := card_sdiff_add_card_inter R L
  rw [inter_comm R L] at hr
  omega

theorem mirrorDiff_odd (G : Graph) (S : Finset (MirrorVertex G)) (h : Odd S.card) : Odd (mirrorDiff G S).card := by
  have e := mirrorDiff_card G S
  rw [Nat.odd_iff] at h ⊢
  omega

@[expose] def mirrorSlack (G : Graph) (x : Point G) (v : V G) : ℝ := 1-G.mass x (G.cut univ {v})

@[expose] def mirrorWeight (G : Graph) (x : Point G) : MirrorLabel G → ℝ
  | .inl (e,_) => x e
  | .inr v => mirrorSlack G x v

@[expose] def mirrorCut (G : Graph) (S : Finset (MirrorVertex G)) : Finset (MirrorLabel G) :=
  univ.filter fun e => ¬ ((mirrorEnds G e).1 ∈ S ↔ (mirrorEnds G e).2 ∈ S)

private theorem mirrorCut_inl (G : Graph) (S : Finset (MirrorVertex G)) (e : E G) (b : Bool) :
    Sum.inl (e,b) ∈ mirrorCut G S ↔ e ∈ G.cut univ (mirrorLayer G S b) := by
  rw [mirrorCut,mem_filter,Graph.mem_cut_iff]
  simp only [mem_univ,true_and,mirrorEnds,mirrorLayer,mem_filter]

private theorem mirrorCut_inr (G : Graph) (S : Finset (MirrorVertex G)) (v : V G) :
    Sum.inr v ∈ mirrorCut G S ↔ v ∈ mirrorDiff G S := by
  rw [mirrorCut,mem_filter]
  simp only [mem_univ,true_and,mirrorEnds,mirrorDiff,mirrorLayer,mem_union,mem_sdiff,mem_filter]
  tauto

theorem mirrorCut_spend (G : Graph) (x : Point G) (S : Finset (MirrorVertex G)) :
    ∑ e ∈ mirrorCut G S, mirrorWeight G x e =
      G.mass x (G.cut univ (mirrorLayer G S false)) + G.mass x (G.cut univ (mirrorLayer G S true)) +
        ∑ v ∈ mirrorDiff G S, mirrorSlack G x v := by
  conv_lhs => rw [show mirrorCut G S = univ.filter (fun e => e ∈ mirrorCut G S) by simp,sum_filter]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,mirrorCut_inl,mirrorCut_inr,mirrorWeight,
    sum_add_distrib,Graph.mass]
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
  ac_rfl

private theorem mirror_singleton_layer (G : Graph) (v : V G) (b k : Bool) :
    mirrorLayer G {(v,b)} k = if b = k then {v} else ∅ := by
  ext u
  by_cases h : b = k
  · simp [mirrorLayer,h]
  · simp [mirrorLayer,h,Ne.symm h]

private theorem mirror_singleton_diff (G : Graph) (v : V G) (b : Bool) :
    mirrorDiff G {(v,b)} = {v} := by
  cases b <;> simp [mirrorDiff,mirror_singleton_layer]

theorem mirrorDegree (G : Graph) (x : Point G) (v : MirrorVertex G) :
    ∑ e ∈ mirrorCut G {v}, mirrorWeight G x e = 1 := by
  rcases v with ⟨v,b⟩
  rw [mirrorCut_spend,mirror_singleton_diff G v b,mirror_singleton_layer,mirror_singleton_layer]
  cases b <;> simp [mirrorSlack,Graph.mass,Graph.cut]

private theorem degree_slack_identity (G : Graph) (x : Point G) (S : Shore G)
    (hn : ∀ e, (G.ends e).1 ≠ (G.ends e).2) :
    G.mass x (G.cut univ S) + (∑ v ∈ S, mirrorSlack G x v) =
      (S.card : ℝ)-2*G.mass x (G.internal univ S) := by
  have h : (∑ v ∈ S, G.mass x (G.cut univ {v})) =
      G.mass x (G.cut univ S) + 2*G.mass x (G.internal univ S) := by
    simp only [Graph.mass,Graph.cut,Graph.internal,sum_filter,← sum_add_distrib,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    have he := G.edge_degree_coeff x S e (hn e)
    simp only [G.mem_cut_iff,mem_univ,true_and] at he
    rw [he]
    by_cases hL : (G.ends e).1 ∈ S <;> by_cases hR : (G.ends e).2 ∈ S <;> simp [hL,hR,two_mul]
  simp only [mirrorSlack,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,h]
  ring

private theorem mirror_diff_cut_le (G : Graph) (x : Point G) (hx : ∀ e, 0 ≤ x e) (S : Finset (MirrorVertex G)) :
    G.mass x (G.cut univ (mirrorDiff G S)) ≤
      G.mass x (G.cut univ (mirrorLayer G S false)) + G.mass x (G.cut univ (mirrorLayer G S true)) := by
  simp only [Graph.mass,Graph.cut,sum_filter,← sum_add_distrib,mirrorDiff,mem_union,mem_sdiff]
  apply sum_le_sum
  intro e _
  by_cases h1 : (G.ends e).1 ∈ mirrorLayer G S false <;> by_cases h2 : (G.ends e).1 ∈ mirrorLayer G S true <;>
    by_cases h3 : (G.ends e).2 ∈ mirrorLayer G S false <;> by_cases h4 : (G.ends e).2 ∈ mirrorLayer G S true <;>
    simp [h1,h2,h3,h4,hx e]

private theorem mirrorLayer_copy (G : Graph) (S : Shore G) (b : Bool) :
    mirrorLayer G (S ×ˢ ({false} : Finset Bool)) b = if b then ∅ else S := by
  cases b <;> ext v <;> simp [mirrorLayer]

theorem mirrorOdd_iff (G : Graph) (x : Point G) (hx : ∀ e, 0 ≤ x e)
    (hn : ∀ e, (G.ends e).1 ≠ (G.ends e).2) :
    (∀ S : Shore G, Odd S.card → 2*G.mass x (G.internal univ S) ≤ (S.card : ℝ)-1) ↔
      (∀ U : Finset (MirrorVertex G), Odd U.card → 1 ≤ ∑ e ∈ mirrorCut G U, mirrorWeight G x e) := by
  constructor
  · intro h U hU
    have hm := mirrorDiff_odd G U hU
    have hOdd := h _ hm
    have hS := degree_slack_identity G x (mirrorDiff G U) hn
    rw [mirrorCut_spend]
    have hc := mirror_diff_cut_le G x hx U
    linarith only [hOdd,hS,hc]
  · intro h S hs
    let U : Finset (MirrorVertex G) := S ×ˢ {false}
    have hU : Odd U.card := by simpa only [U,card_product,card_singleton,mul_one] using hs
    have hOdd := h U hU
    rw [mirrorCut_spend] at hOdd
    have he : mirrorDiff G U = S := by
      simp only [U,mirrorDiff,mirrorLayer_copy,Bool.false_eq_true,ite_true,ite_false,sdiff_empty,empty_sdiff,union_empty]
    simp only [U,mirrorLayer_copy,Bool.false_eq_true,ite_false,ite_true] at hOdd
    rw [show mirrorDiff G (S ×ˢ {false}) = S from he] at hOdd
    have hEmpty : G.mass x (G.cut univ ∅) = 0 := by simp [Graph.mass,Graph.cut]
    rw [hEmpty,add_zero] at hOdd
    linarith only [hOdd,degree_slack_identity G x S hn]

end WeightedECSS
