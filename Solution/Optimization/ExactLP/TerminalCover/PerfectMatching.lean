module

public import Solution.Optimization.ExactLP.Foundation
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Foundation

/-! # The fractional perfect matching hull -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

/-! ### Perfect matchings in the support of fractional odd-cut solutions -/

noncomputable section
open Classical

private def matchingCut {V E : Type*} [Fintype E] (ends : E → V × V) (U : Finset V) : Finset E :=
  univ.filter (fun e => separatesEndpoints U (ends e))

private theorem mem_matchingCut {V E : Type*} [Fintype E]
    (ends : E → V × V) (U : Finset V) (e : E) :
    e ∈ matchingCut ends U ↔ separatesEndpoints U (ends e) := by
  simp [matchingCut]

private def FractionalPerfectMatching {V E K : Type*} [Fintype E]
    [AddCommMonoidWithOne K] [LE K] (ends : E → V × V) (x : E → K) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ v, (∑ e ∈ matchingCut ends {v}, x e) = 1) ∧
    ∀ U : Finset V, Odd U.card → 1 ≤ ∑ e ∈ matchingCut ends U, x e

private def LabelPerfectMatching {V E : Type*} [Fintype E]
    (ends : E → V × V) (J : Finset E) : Prop :=
  ∀ v, (J ∩ matchingCut ends {v}).card = 1

private theorem matchingCut_singleton_mem {V E : Type*} [Fintype E]
    (ends : E → V × V) (hn : ∀ e, (ends e).1 ≠ (ends e).2) (v : V) (e : E) :
    e ∈ matchingCut ends {v} ↔ (ends e).1 = v ∨ (ends e).2 = v := by
  rw [mem_matchingCut]
  have hh := hn e
  simp only [separatesEndpoints,mem_singleton]
  grind

private theorem matchingCut_mass_le_vertex_sum {V E K : Type*} [Fintype E] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (x : E → K) (hx : ∀ e, 0 ≤ x e) (U : Finset V) :
    (∑ e ∈ matchingCut ends U, x e) ≤ ∑ v ∈ U, ∑ e ∈ matchingCut ends {v}, x e := by
  classical
  have hterm (W : Finset V) : (∑ e ∈ matchingCut ends W, x e) =
      ∑ e, if e ∈ matchingCut ends W then x e else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [hterm]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  by_cases he : e ∈ matchingCut ends U
  · have hp : ∃ v ∈ U, e ∈ matchingCut ends {v} := by
      rcases (mem_matchingCut ends U e).mp he with h | h
      · exact ⟨(ends e).1,h.1,(mem_matchingCut ends _ e).mpr (Or.inl
          ⟨mem_singleton_self _,fun hh => h.2 (mem_singleton.mp hh ▸ h.1)⟩)⟩
      · exact ⟨(ends e).2,h.1,(mem_matchingCut ends _ e).mpr (Or.inr
          ⟨mem_singleton_self _,fun hh => h.2 (mem_singleton.mp hh ▸ h.1)⟩)⟩
    obtain ⟨v,hv,hve⟩ := hp
    rw [ite_eq_left he]
    calc
      x e = ∑ z ∈ {v}, if e ∈ matchingCut ends {z} then x e else 0 := by simp [hve]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hv)
        (fun _ _ _ => by split <;> simp [hx e])
  · rw [ite_eq_right he]
    exact sum_nonneg (fun _ _ => by split <;> simp [hx e])

private def matchingSupport {V E K : Type*} [Zero K] [LT K] (ends : E → V × V)
    (x : E → K) (hn : ∀ e, (ends e).1 ≠ (ends e).2) : SimpleGraph V where
  Adj u v := ∃ e, 0 < x e ∧ (ends e = (u,v) ∨ ends e = (v,u))
  symm := ⟨fun _ _ ⟨e,he,h⟩ => ⟨e,he,h.symm⟩⟩
  loopless := ⟨fun u ⟨e,_,h⟩ => hn e (by simp [h.elim id id])⟩

/-- Odd-component cuts give Tutte's condition for the support graph. -/
private theorem matchingSupport_tutte {V E K : Type*} [Fintype V] [Fintype E] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (x : E → K) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (hx : FractionalPerfectMatching ends x) (S : Set V) :
    ¬ (matchingSupport ends x hn).IsTutteViolator S := by
  classical
  let G := matchingSupport ends x hn
  let D := (⊤ : G.Subgraph).deleteVerts S
  let O := D.coe.oddComponents
  let toV : D.verts ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let U (C : O) : Finset V := C.1.supp.toFinset.map toV
  have hU (C : O) (v : V) : v ∈ U C ↔ ∃ a : D.verts, a ∈ C.1.supp ∧ (a : V) = v := by
    simp only [U,mem_map,Set.mem_toFinset]
    rfl
  have hD (a : D.verts) : (a : V) ∉ S := a.2.2
  have hmem (v : V) (hv : v ∉ S) : v ∈ D.verts := ⟨Set.mem_univ _,hv⟩
  have hS (C : O) (v : V) (hv : v ∈ U C) : v ∉ S := by
    obtain ⟨a,_,rfl⟩ := (hU C v).mp hv
    exact hD a
  have hodd (C : O) : Odd (U C).card := by
    rw [show (U C).card = C.1.supp.ncard by
      unfold U
      rw [card_map,← Set.ncard_eq_toFinset_card']]
    exact C.2
  have hne (C C' : O) (v : V) (hv : v ∈ U C) (hv' : v ∈ U C') : C = C' := by
    obtain ⟨a,ha,rfl⟩ := (hU C v).mp hv
    obtain ⟨b,hb,hba⟩ := (hU C' a.1).mp hv'
    have he : b = a := Subtype.ext hba
    have ha' := (SimpleGraph.ConnectedComponent.mem_supp_iff C.1 a).mp ha
    have hb' := (SimpleGraph.ConnectedComponent.mem_supp_iff C'.1 b).mp hb
    exact Subtype.ext (ha'.symm.trans (he ▸ hb'))
  have hclosed (C : O) (u v : V) (hu : u ∈ U C) (hS' : v ∉ S) (hadj : G.Adj u v) :
      v ∈ U C := by
    obtain ⟨a,ha,rfl⟩ := (hU C u).mp hu
    let b : D.verts := ⟨v,hmem v hS'⟩
    have hab : D.coe.Adj a b := by
      change D.Adj a.1 b.1
      apply SimpleGraph.Subgraph.deleteVerts_adj.mpr
      exact ⟨Set.mem_univ _,hD a,Set.mem_univ _,hS',hadj⟩
    exact (hU C v).mpr ⟨b,C.1.mem_supp_of_adj_mem_supp ha hab,rfl⟩
  let A (C : O) := (matchingCut ends (U C)).filter (fun e => 0 < x e)
  have hcross (C : O) (e : E) (he : e ∈ A C) :
      ((ends e).1 ∈ U C ∧ (ends e).2 ∈ S) ∨ ((ends e).2 ∈ U C ∧ (ends e).1 ∈ S) := by
    obtain ⟨hcut,hp⟩ := mem_filter.mp he
    have adj : G.Adj (ends e).1 (ends e).2 := ⟨e,hp,Or.inl (Prod.eta _)⟩
    rcases (mem_matchingCut ends (U C) e).mp hcut with h | h
    · exact Or.inl ⟨h.1,not_not.mp (fun hs => h.2 (hclosed C _ _ h.1 hs adj))⟩
    · exact Or.inr ⟨h.1,not_not.mp (fun hs => h.2 (hclosed C _ _ h.1 hs adj.symm))⟩
  have hDis : (↑(univ : Finset O) : Set O).PairwiseDisjoint A := by
    intro C _ C' _ hc
    apply disjoint_left.mpr
    intro e he he'
    rcases hcross C e he with h | h <;> rcases hcross C' e he' with h' | h'
    · exact hc (hne C C' _ h.1 h'.1)
    · exact hS C' _ h'.1 h.2
    · exact hS C _ h.1 h'.2
    · exact hc (hne C C' _ h.1 h'.1)
  have hsub : (univ.biUnion A) ⊆ matchingCut ends S.toFinset := by
    intro e he
    obtain ⟨C,_,hc⟩ := mem_biUnion.mp he
    apply (mem_matchingCut ends _ e).mpr
    rcases hcross C e hc with h | h
    · exact Or.inr ⟨Set.mem_toFinset.mpr h.2,fun hh => hS C _ h.1 (Set.mem_toFinset.mp hh)⟩
    · exact Or.inl ⟨Set.mem_toFinset.mpr h.2,fun hh => hS C _ h.1 (Set.mem_toFinset.mp hh)⟩
  have hmass (C : O) : (∑ e ∈ A C, x e) = ∑ e ∈ matchingCut ends (U C), x e := by
    apply sum_subset (filter_subset _ _)
    intro e he hn
    exact le_antisymm (not_lt.mp (fun hp => hn (mem_filter.mpr ⟨he,hp⟩))) (hx.1 e)
  have hin : (Fintype.card O : K) ≤ (S.toFinset.card : K) := by
    calc
      (Fintype.card O : K) = ∑ _ : O, (1 : K) := by simp
      _ ≤ ∑ C : O, ∑ e ∈ A C, x e := sum_le_sum (fun C _ =>
        (hx.2.2 (U C) (hodd C)).trans_eq (hmass C).symm)
      _ = ∑ e ∈ univ.biUnion A, x e := (sum_biUnion hDis).symm
      _ ≤ ∑ e ∈ matchingCut ends S.toFinset, x e :=
        sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx.1 e)
      _ ≤ ∑ v ∈ S.toFinset, ∑ e ∈ matchingCut ends {v}, x e :=
        matchingCut_mass_le_vertex_sum ends x hx.1 _
      _ = (S.toFinset.card : K) := by simp [hx.2.1]
  have hnat : Fintype.card O ≤ S.toFinset.card := by exact_mod_cast hin
  change ¬ S.ncard < O.ncard
  have hncard : O.ncard = Fintype.card O := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  rw [← hncard,← Set.ncard_eq_toFinset_card'] at hnat
  exact not_lt.mpr hnat

private theorem labelled_perfect_matching_of_support {V E K : Type*} [Fintype V] [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (x : E → K) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (hx : FractionalPerfectMatching ends x) :
    ∃ J : Finset E, LabelPerfectMatching ends J ∧ ∀ e ∈ J, 0 < x e := by
  classical
  let G := matchingSupport ends x hn
  obtain ⟨M,hM⟩ := SimpleGraph.tutte.mpr (matchingSupport_tutte ends x hn hx)
  have hm (a : V) : ∃ b, M.Adj a b := (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM a).exists
  let mate (a : V) := Classical.choose (hm a)
  have hmAdj (a : V) : M.Adj a (mate a) := Classical.choose_spec (hm a)
  have hmate (a : V) : mate (mate a) = a := by
    obtain ⟨b,_,hb⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM (mate a)
    exact (hb _ (hmAdj (mate a))).trans (hb _ (hmAdj a).symm).symm
  let choices (a b : V) := univ.filter (fun e =>
    0 < x e ∧ (ends e = (a,b) ∨ ends e = (b,a)))
  have hchoices (a : V) : (choices a (mate a)).Nonempty := by
    obtain ⟨e,hp,he⟩ := M.adj_sub (hmAdj a)
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,hp,he⟩⟩
  let pick (a : V) : E := Classical.choose (hchoices a)
  have hpick (a : V) : pick a ∈ choices a (mate a) := Classical.choose_spec (hchoices a)
  have hpEq (a : V) : pick (mate a) = pick a := by
    have he : choices (mate a) (mate (mate a)) = choices a (mate a) := by
      rw [hmate]
      ext e
      simp [choices,or_comm]
    let A : {F : Finset E // F.Nonempty} := ⟨choices (mate a) (mate (mate a)),hchoices (mate a)⟩
    let B : {F : Finset E // F.Nonempty} := ⟨choices a (mate a),hchoices a⟩
    have hAB : A = B := Subtype.ext he
    exact congrArg (fun s : {F : Finset E // F.Nonempty} => Classical.choose s.2) hAB
  let J := univ.image pick
  refine ⟨J,?_,?_⟩
  · intro a
    have haJ : pick a ∈ J := mem_image_of_mem _ (mem_univ _)
    have haCut : pick a ∈ matchingCut ends {a} := (matchingCut_singleton_mem ends hn a _).mpr (by
      rcases (mem_filter.mp (hpick a)).2.2 with h | h
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr (congrArg Prod.snd h))
    apply card_eq_one.mpr
    refine ⟨pick a,Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr ⟨haJ,haCut⟩))⟩
    intro e he
    obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_inter.mp he).1
    have hl := (matchingCut_singleton_mem ends hn a _).mp (mem_inter.mp he).2
    have hL := (mem_filter.mp (hpick v)).2.2
    have h : v = a ∨ mate v = a := by
      rcases hL with hL | hL <;> rw [hL] at hl
      · exact hl
      · exact hl.symm
    apply mem_singleton.mpr
    rcases h with rfl | h
    · rfl
    · exact (hpEq v).symm.trans (congrArg pick h)
  · intro e he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp (hpick a)).2.1

end


/-! ### Removing a supported matching while preserving tight odd cuts -/

noncomputable section
open Classical

private theorem matchingCut_compl {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → V × V) (U : Finset V) :
    matchingCut ends (univ \ U) = matchingCut ends U := by
  ext e
  simp only [mem_matchingCut,separatesEndpoints,mem_sdiff,mem_univ,true_and,not_not]
  tauto

private theorem matchingCut_univ {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) : matchingCut ends univ = ∅ := by
  ext e
  simp [mem_matchingCut,separatesEndpoints]

private def matchingIncidence {E K : Type*} [Zero K] [One K] (J : Finset E) (e : E) : K :=
  if e ∈ J then 1 else 0

private theorem matchingIncidence_sum_cut {V E K : Type*} [Fintype E] [AddCommMonoidWithOne K]
    (ends : E → V × V) (J : Finset E) (U : Finset V) :
    (∑ e ∈ matchingCut ends U, (matchingIncidence J e : K)) =
      ((J ∩ matchingCut ends U).card : K) := by
  change (∑ e ∈ matchingCut ends U, if e ∈ J then (1 : K) else 0) = _
  rw [sum_boole,filter_mem_eq_inter,inter_comm]

private def matchingSupportLabels {E K : Type*} [Fintype E] [Zero K] [LT K] [DecidableLT K] (x : E → K) :
    Finset E := univ.filter (fun e => 0 < x e)

private def looseOddMatchingCuts {V E K : Type*} [Fintype V] [Fintype E]
    [AddCommMonoidWithOne K] [LT K] [DecidableLT K] (ends : E → V × V) (x : E → K) : Finset (Finset V) :=
  univ.filter (fun U => Odd U.card ∧ 1 < ∑ e ∈ matchingCut ends U, x e)

private def matchingProgressMeasure {V E K : Type*} [Fintype V] [Fintype E]
    [AddCommMonoidWithOne K] [LT K] [DecidableLT K] (ends : E → V × V) (x : E → K) : ℕ :=
  (matchingSupportLabels x).card + (looseOddMatchingCuts ends x).card

/-- Subtract the largest feasible multiple of a supported perfect matching
that meets every tight odd cut once. A nonintegral step either removes a
positive label or makes a formerly loose odd cut tight. -/
private theorem peel_fractional_perfect_matching {V E K : Type*} [Fintype V] [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (x : E → K) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (hx : FractionalPerfectMatching ends x) (J : Finset E) (hJ : LabelPerfectMatching ends J)
    (hsupp : ∀ e ∈ J, 0 < x e)
    (htight : ∀ U : Finset V, Odd U.card → (∑ e ∈ matchingCut ends U, x e) = 1 →
      (J ∩ matchingCut ends U).card = 1) :
    x = matchingIncidence J ∨
      ∃ (θ : K) (y : E → K), 0 < θ ∧ θ < 1 ∧ FractionalPerfectMatching ends y ∧
        matchingProgressMeasure ends y < matchingProgressMeasure ends x ∧
        ∀ e, x e = θ * matchingIncidence J e + (1 - θ) * y e := by
  classical
  let s (U : Finset V) := ∑ e ∈ matchingCut ends U, x e
  let c (U : Finset V) : K := (J ∩ matchingCut ends U).card
  let T := univ.filter (fun U : Finset V => Odd U.card ∧ 1 < c U)
  let limit (U : Finset V) := (s U - 1) / (c U - 1)
  let P := insert (1 : K) (J.image x ∪ T.image limit)
  let θ := P.min' ⟨1,mem_insert_self _ _⟩
  have hθP : θ ∈ P := min'_mem _ _
  have hmin (z : K) (hz : z ∈ P) : θ ≤ z := min'_le _ _ hz
  have ht (U : Finset V) (hU : Odd U.card) (h : s U = 1) : c U = 1 := by
    unfold c
    rw [htight U hU h,Nat.cast_one]
  have hlimit_pos (U : Finset V) (hU : U ∈ T) : 0 < limit U := by
    obtain ⟨hodd,hc⟩ := (mem_filter.mp hU).2
    have hl : 1 < s U := (hx.2.2 U hodd).lt_of_ne (fun h => (not_lt_of_ge (ht U hodd h.symm).le) hc)
    exact div_pos (sub_pos.mpr hl) (sub_pos.mpr hc)
  have hθpos : 0 < θ := by
    rcases mem_insert.mp hθP with h | h
    · rw [h]
      exact zero_lt_one
    · rcases mem_union.mp h with h | h
      · obtain ⟨e,he,h⟩ := mem_image.mp h
        exact h ▸ hsupp e he
      · obtain ⟨U,hU,h⟩ := mem_image.mp h
        exact h ▸ hlimit_pos U hU
  have hθle : θ ≤ 1 := hmin _ (mem_insert_self _ _)
  have hθedge (e : E) (he : e ∈ J) : θ ≤ x e :=
    hmin _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ he)))
  have hweight (e : E) : 0 ≤ x e - θ * matchingIncidence J e := by
    by_cases he : e ∈ J
    · simpa [matchingIncidence,he,sub_nonneg] using hθedge e he
    · simp [matchingIncidence,he,hx.1 e]
  have hinc (U : Finset V) : (∑ e ∈ matchingCut ends U, (matchingIncidence J e : K)) = c U :=
    matchingIncidence_sum_cut ends J U
  have hsingle (v : V) : c {v} = 1 := by
    unfold c
    rw [hJ v,Nat.cast_one]
  by_cases hθeq : θ = 1
  · left
    funext e
    let U : Finset V := {(ends e).1}
    have he : e ∈ matchingCut ends U := (matchingCut_singleton_mem ends hn _ _).mpr (Or.inl rfl)
    have hz : (∑ i ∈ matchingCut ends U, (x i - θ * matchingIncidence J i)) = 0 := by
      rw [sum_sub_distrib,← mul_sum,hinc,hsingle,hθeq,hx.2.1,mul_one,sub_self]
    have h := (sum_eq_zero_iff_of_nonneg (fun i _ => hweight i)).mp hz e he
    rw [hθeq,one_mul] at h
    exact sub_eq_zero.mp h
  · right
    have hθlt : θ < 1 := hθle.lt_of_ne hθeq
    have hden : 0 < 1 - θ := sub_pos.mpr hθlt
    let y (e : E) := (x e - θ * matchingIncidence J e) / (1 - θ)
    have hy0 (e : E) : 0 ≤ y e := div_nonneg (hweight e) hden.le
    have hySum (U : Finset V) : (∑ e ∈ matchingCut ends U, y e) =
        (s U - θ * c U) / (1 - θ) := by
      simp only [y,div_eq_mul_inv,← sum_mul,sum_sub_distrib,← mul_sum,hinc,s]
    have hyTight (U : Finset V) (hU : Odd U.card) (hs : s U = 1) :
        (∑ e ∈ matchingCut ends U, y e) = 1 := by
      rw [hySum,hs,ht U hU hs,mul_one,div_self hden.ne']
    have hyOdd (U : Finset V) (hU : Odd U.card) : 1 ≤ ∑ e ∈ matchingCut ends U, y e := by
      have hs : 1 ≤ s U := hx.2.2 U hU
      rw [hySum,le_div_iff₀ hden,one_mul]
      by_cases hc : 1 < c U
      · have hθU := hmin (limit U) (mem_insert_of_mem
          (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hU,hc⟩))))
        unfold limit at hθU
        have h := (le_div_iff₀ (sub_pos.mpr hc)).mp hθU
        rw [mul_sub,mul_one] at h
        linarith only [h]
      · have h := mul_le_mul_of_nonneg_left (not_lt.mp hc) hθpos.le
        rw [mul_one] at h
        linarith only [h,hs]
    have hy : FractionalPerfectMatching ends y := by
      refine ⟨hy0,?_,hyOdd⟩
      intro v
      rw [hySum,hsingle,mul_one,show s {v} = 1 from hx.2.1 v,div_self hden.ne']
    have hSupp : matchingSupportLabels y ⊆ matchingSupportLabels x := by
      intro e he
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra hh
      have hx0 : x e = 0 := le_antisymm (not_lt.mp hh) (hx.1 e)
      have hJn : e ∉ J := fun h => hh (hsupp e h)
      exact (lt_irrefl (0 : K)) (by simpa [y,hx0,matchingIncidence,hJn] using (mem_filter.mp he).2)
    have hLoose : looseOddMatchingCuts ends y ⊆ looseOddMatchingCuts ends x := by
      intro U hU
      obtain ⟨hodd,hloose⟩ := (mem_filter.mp hU).2
      refine mem_filter.mpr ⟨mem_univ _,hodd,?_⟩
      by_contra he
      have h := hyTight U hodd (le_antisymm (not_lt.mp he) (hx.2.2 U hodd))
      exact (lt_irrefl (1 : K)) (h ▸ hloose)
    have hmeasure : matchingProgressMeasure ends y < matchingProgressMeasure ends x := by
      unfold matchingProgressMeasure
      rcases mem_insert.mp hθP with he | he
      · exact (hθeq he).elim
      · rcases mem_union.mp he with he | he
        · obtain ⟨e,he,h⟩ := mem_image.mp he
          have hePos : e ∈ matchingSupportLabels x := mem_filter.mpr ⟨mem_univ _,hsupp e he⟩
          have heZero : y e = 0 := by simp [y,matchingIncidence,he,h]
          have heN : e ∉ matchingSupportLabels y := fun hh => (lt_irrefl (0 : K)) (heZero ▸ (mem_filter.mp hh).2)
          apply Nat.add_lt_add_of_lt_of_le _ (card_le_card hLoose)
          apply card_lt_card
          exact Finset.ssubset_iff_subset_ne.mpr ⟨hSupp,fun hh => heN (hh.symm ▸ hePos)⟩
        · obtain ⟨U,hU,h⟩ := mem_image.mp he
          obtain ⟨hUodd,hUc⟩ := (mem_filter.mp hU).2
          have hs : 1 < s U := (hx.2.2 U hUodd).lt_of_ne
            (fun heq => (not_lt_of_ge (ht U hUodd heq.symm).le) hUc)
          have hn : θ * (c U - 1) = s U - 1 := by
            rw [← h]
            exact div_mul_cancel₀ _ (sub_pos.mpr hUc).ne'
          have hyEq : (∑ e ∈ matchingCut ends U, y e) = 1 := by
            rw [hySum,div_eq_iff hden.ne',one_mul]
            rw [mul_sub,mul_one] at hn
            linarith only [hn]
          have hOld : U ∈ looseOddMatchingCuts ends x := mem_filter.mpr ⟨mem_univ _,hUodd,hs⟩
          have hNew : U ∉ looseOddMatchingCuts ends y :=
            fun hh => (lt_irrefl (1 : K)) (hyEq ▸ (mem_filter.mp hh).2.2)
          apply Nat.add_lt_add_of_le_of_lt (card_le_card hSupp)
          apply card_lt_card
          exact Finset.ssubset_iff_subset_ne.mpr ⟨hLoose,fun hh => hNew (hh.symm ▸ hOld)⟩
    refine ⟨θ,y,hθpos,hθlt,hy,hmeasure,?_⟩
    intro e
    change x e = θ * matchingIncidence J e + (1 - θ) *
      ((x e - θ * matchingIncidence J e) / (1 - θ))
    rw [mul_comm (1 - θ),div_mul_cancel₀ _ hden.ne']
    ring

/-- If there is no tight odd cut with more than one vertex on each side,
any supported perfect matching can be used for the next decomposition step. -/
private theorem peel_without_nontrivial_tight_cut {V E K : Type*} [Fintype V] [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (x : E → K) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (hx : FractionalPerfectMatching ends x)
    (ht : ∀ U : Finset V, Odd U.card → (∑ e ∈ matchingCut ends U, x e) = 1 →
      ¬ (1 < U.card ∧ 1 < (univ \ U).card)) :
    ∃ J : Finset E, LabelPerfectMatching ends J ∧
      (x = matchingIncidence J ∨
      ∃ (θ : K) (y : E → K), 0 < θ ∧ θ < 1 ∧ FractionalPerfectMatching ends y ∧
        matchingProgressMeasure ends y < matchingProgressMeasure ends x ∧
        ∀ e, x e = θ * matchingIncidence J e + (1 - θ) * y e) := by
  classical
  obtain ⟨J,hJ,hJs⟩ := labelled_perfect_matching_of_support ends x hn hx
  refine ⟨J,hJ,peel_fractional_perfect_matching ends x hn hx J hJ hJs ?_⟩
  intro U hodd hm
  have ht' := ht U hodd hm
  have hneg : U.card = 1 ∨ (univ \ U).card = 1 := by
    have hpos : 0 < U.card := hodd.pos
    have hpos' : 0 < (univ \ U).card := by
      by_contra! h
      have he : univ \ U = ∅ := card_eq_zero.mp (by omega)
      have hU : U = univ := by
        have hs : (univ : Finset V) ⊆ U := sdiff_eq_empty_iff_subset.mp he
        exact Subset.antisymm (subset_univ _) hs
      rw [hU,matchingCut_univ,sum_empty] at hm
      exact zero_ne_one hm
    omega
  rcases hneg with h | h
  · obtain ⟨v,rfl⟩ := card_eq_one.mp h
    exact hJ v
  · obtain ⟨v,hv⟩ := card_eq_one.mp h
    simpa only [← hv,matchingCut_compl] using hJ v

end


/-! ### Contracting one side of a tight odd cut -/

noncomputable section
open Classical

private theorem matching_odd_complement {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (hV : Even (Fintype.card V)) (hS : Odd S.card) : Odd (univ \ S).card := by
  have h := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at h
  obtain ⟨a,ha⟩ := hV
  obtain ⟨b,hb⟩ := hS
  refine ⟨a - b - 1,?_⟩
  omega

private theorem fractional_matching_even_vertices {V E K : Type*} [Fintype V] [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (ends : E → V × V) (x : E → K)
    (hx : FractionalPerfectMatching ends x) : Even (Fintype.card V) := by
  apply Nat.not_odd_iff_even.mp
  intro h
  have hm := hx.2.2 (univ : Finset V) (by simpa using h)
  rw [matchingCut_univ,sum_empty] at hm
  exact (not_le_of_gt zero_lt_one) hm

private abbrev MatchingSideLabel {V E : Type*} (ends : E → V × V) (S : Finset V) :=
  {e : E // (ends e).1 ∈ S ∨ (ends e).2 ∈ S}

private def matchingSideVertex {V : Type*} (S : Finset V) (v : V) : Option S :=
  if h : v ∈ S then some ⟨v,h⟩ else none

private def matchingSideEnds {V E : Type*} (ends : E → V × V) (S : Finset V)
    (e : MatchingSideLabel ends S) : Option S × Option S :=
  Prod.map (matchingSideVertex S) (matchingSideVertex S) (ends e.1)

private def matchingSidePreimage {V : Type*} [Fintype V] (S : Finset V)
    (W : Finset (Option S)) : Finset V :=
  univ.filter (fun v => matchingSideVertex S v ∈ W)

private theorem matchingSideEnds_loopless {V E : Type*} (ends : E → V × V)
    (hn : ∀ e, (ends e).1 ≠ (ends e).2) (S : Finset V) (e : MatchingSideLabel ends S) :
    (matchingSideEnds ends S e).1 ≠ (matchingSideEnds ends S e).2 := by
  intro h
  change matchingSideVertex S (ends e.1).1 = matchingSideVertex S (ends e.1).2 at h
  by_cases h₁ : (ends e.1).1 ∈ S <;> by_cases h₂ : (ends e.1).2 ∈ S
  · have he : (⟨(ends e.1).1,h₁⟩ : S) = ⟨(ends e.1).2,h₂⟩ := by
      simpa [matchingSideVertex,h₁,h₂] using h
    exact hn e.1 (congrArg Subtype.val he)
  · simp [matchingSideVertex,h₁,h₂] at h
  · simp [matchingSideVertex,h₁,h₂] at h
  · exact e.2.elim h₁ h₂

private def matchingSideLabelMap {V E : Type*} (ends : E → V × V) (S : Finset V) :
    MatchingSideLabel ends S ↪ E := ⟨Subtype.val,Subtype.val_injective⟩

private theorem matchingSideCut_eq_map {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (S : Finset V) (W : Finset (Option S)) :
    (matchingCut (matchingSideEnds ends S) W).map (matchingSideLabelMap ends S) =
      matchingCut ends (matchingSidePreimage S W) := by
  ext e
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    have hcut := (mem_matchingCut _ W i).mp hi
    rw [mem_matchingCut]
    simpa [separatesEndpoints,matchingSideEnds,matchingSidePreimage,matchingSideLabelMap] using hcut
  · intro h
    have hc := (mem_matchingCut ends _ e).mp h
    have he : (ends e).1 ∈ S ∨ (ends e).2 ∈ S := by
      by_contra! hn
      have hm (v : V) : v ∈ matchingSidePreimage S W ↔ matchingSideVertex S v ∈ W := by
        simp [matchingSidePreimage]
      simp only [separatesEndpoints,hm,matchingSideVertex,dite_eq_right hn.1,dite_eq_right hn.2] at hc
      tauto
    refine mem_map.mpr ⟨⟨e,he⟩, (mem_matchingCut _ W _).mpr ?_,rfl⟩
    simpa [separatesEndpoints,matchingSideEnds,matchingSidePreimage] using hc

private theorem matchingSideCut_sum {V E K : Type*} [Fintype V] [Fintype E] [AddCommMonoid K]
    (ends : E → V × V) (x : E → K) (S : Finset V) (W : Finset (Option S)) :
    (∑ e ∈ matchingCut (matchingSideEnds ends S) W, x e.1) =
      ∑ e ∈ matchingCut ends (matchingSidePreimage S W), x e := by
  rw [← matchingSideCut_eq_map ends S W,sum_map]
  rfl

private theorem matchingSidePreimage_singleton {V : Type*} [Fintype V] (S : Finset V) (v : S) :
    matchingSidePreimage S {some v} = {v.1} := by
  ext a
  by_cases h : a ∈ S
  · simp [matchingSidePreimage,matchingSideVertex,h,Subtype.ext_iff]
  · have hn : a ≠ v.1 := fun he => h (he.symm ▸ v.2)
    simp [matchingSidePreimage,matchingSideVertex,hn]

private theorem matchingSidePreimage_none {V : Type*} [Fintype V] (S : Finset V) :
    matchingSidePreimage S {none} = univ \ S := by
  ext a
  by_cases h : a ∈ S <;> simp [matchingSidePreimage,matchingSideVertex,h]

private theorem matchingSidePreimage_card_without_none {V : Type*} [Fintype V] (S : Finset V)
    (W : Finset (Option S)) (hW : none ∉ W) : (matchingSidePreimage S W).card = W.card := by
  classical
  have hmem (v : V) : v ∈ matchingSidePreimage S W ↔ matchingSideVertex S v ∈ W := by
    simp [matchingSidePreimage]
  refine card_nbij (matchingSideVertex S) (fun v hv => (hmem v).mp hv) ?_ ?_
  · intro a ha b hb hab
    have hS (v : V) (h : v ∈ matchingSidePreimage S W) : v ∈ S := by
      by_contra hn
      exact hW (by simpa [matchingSideVertex,hn] using (hmem v).mp h)
    have h₁ := hS a ha
    have h₂ := hS b hb
    have he : (⟨a,h₁⟩ : S) = ⟨b,h₂⟩ := by simpa [matchingSideVertex,h₁,h₂] using hab
    exact congrArg Subtype.val he
  · intro v hv
    cases v with
    | none => exact (hW hv).elim
    | some a =>
      have hs : matchingSideVertex S a.1 = some a := by simp [matchingSideVertex,a.2]
      exact ⟨a.1,(hmem a.1).mpr (hs.symm ▸ hv),hs⟩

private theorem matchingSide_feasible {V E K : Type*} [Fintype V] [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (x : E → K) (hx : FractionalPerfectMatching ends x)
    (S : Finset V) (hS : Odd S.card) (ht : (∑ e ∈ matchingCut ends S, x e) = 1) :
    FractionalPerfectMatching (matchingSideEnds ends S)
      (fun e : MatchingSideLabel ends S => x e.1) := by
  classical
  refine ⟨fun e => hx.1 e.1,?_,?_⟩
  · intro v
    rw [matchingSideCut_sum]
    cases v with
    | none => rw [matchingSidePreimage_none,matchingCut_compl,ht]
    | some a => rw [matchingSidePreimage_singleton,hx.2.1]
  · intro W hW
    have htail (U : Finset (Option S)) (hU : Odd U.card) (hnone : none ∉ U) :
        1 ≤ ∑ e ∈ matchingCut (matchingSideEnds ends S) U, x e.1 := by
      rw [matchingSideCut_sum]
      exact hx.2.2 _ ((matchingSidePreimage_card_without_none S U hnone).symm ▸ hU)
    by_cases hn : none ∈ W
    · have hV : Even (Fintype.card (Option S)) := by
        obtain ⟨k,hk⟩ := hS
        refine ⟨k+1,?_⟩
        simp only [Fintype.card_option,Fintype.card_coe,hk]
        omega
      have h := htail (univ \ W) (matching_odd_complement W hV hW) (by simp [hn])
      simpa only [matchingCut_compl] using h
    · exact htail W hW hn

private theorem matchingSide_project_cut {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (S : Finset V) (J : Finset (MatchingSideLabel ends S))
    (W : Finset (Option S)) :
    (J.map (matchingSideLabelMap ends S) ∩ matchingCut ends (matchingSidePreimage S W)) =
      (J ∩ matchingCut (matchingSideEnds ends S) W).map (matchingSideLabelMap ends S) := by
  classical
  rw [← matchingSideCut_eq_map ends S W,Finset.map_inter]

private theorem matchingSide_project_degree {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (S : Finset V) (J : Finset (MatchingSideLabel ends S))
    (hJ : LabelPerfectMatching (matchingSideEnds ends S) J) (v : V) (hv : v ∈ S) :
    (J.map (matchingSideLabelMap ends S) ∩ matchingCut ends {v}).card = 1 := by
  have h := congrArg Finset.card (matchingSide_project_cut ends S J {some ⟨v,hv⟩})
  rw [matchingSidePreimage_singleton,card_map] at h
  refine h.trans ?_
  convert hJ (some ⟨v,hv⟩) using 1
  congr 1
  ext e
  simp only [mem_inter]

private theorem matchingSide_project_boundary {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (S : Finset V) (J : Finset (MatchingSideLabel ends S))
    (hJ : LabelPerfectMatching (matchingSideEnds ends S) J) :
    ∃ e, J.map (matchingSideLabelMap ends S) ∩ matchingCut ends S = {e} := by
  classical
  have h := congrArg Finset.card (matchingSide_project_cut ends S J {none})
  rw [matchingSidePreimage_none,matchingCut_compl,card_map] at h
  apply card_eq_one.mp (h.trans ?_)
  convert hJ none using 1
  congr 1
  ext e
  simp only [mem_inter]

private theorem matchingSide_mem_of_project {V E : Type*}
    (ends : E → V × V) (S : Finset V) (J : Finset (MatchingSideLabel ends S))
    (e : E) (he : e ∈ J.map (matchingSideLabelMap ends S)) :
    (ends e).1 ∈ S ∨ (ends e).2 ∈ S := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp he
  exact i.2

private theorem matchingSide_boundary_mem_of_both {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (S : Finset V) (e : E)
    (h₁ : (ends e).1 ∈ S ∨ (ends e).2 ∈ S)
    (h₂ : (ends e).1 ∈ univ \ S ∨ (ends e).2 ∈ univ \ S) :
    e ∈ matchingCut ends S := by
  rw [mem_matchingCut]
  simp only [separatesEndpoints,mem_sdiff,mem_univ,true_and] at h₂ ⊢
  tauto

private theorem glue_matchingSides {V E : Type*} [Fintype V] [Fintype E]
    (ends : E → V × V) (hn : ∀ e, (ends e).1 ≠ (ends e).2) (S : Finset V)
    (L : Finset (MatchingSideLabel ends S)) (R : Finset (MatchingSideLabel ends (univ \ S)))
    (hL : LabelPerfectMatching (matchingSideEnds ends S) L)
    (hR : LabelPerfectMatching (matchingSideEnds ends (univ \ S)) R)
    (hBoundary : L.map (matchingSideLabelMap ends S) ∩ matchingCut ends S =
        R.map (matchingSideLabelMap ends (univ \ S)) ∩ matchingCut ends S) :
    LabelPerfectMatching ends (L.map (matchingSideLabelMap ends S) ∪
      R.map (matchingSideLabelMap ends (univ \ S))) := by
  classical
  let A := L.map (matchingSideLabelMap ends S)
  let B := R.map (matchingSideLabelMap ends (univ \ S))
  have hA (e : E) (he : e ∈ A) := matchingSide_mem_of_project ends S L e he
  have hB (e : E) (he : e ∈ B) := matchingSide_mem_of_project ends (univ \ S) R e he
  intro v
  change ((A ∪ B) ∩ matchingCut ends {v}).card = 1
  by_cases hv : v ∈ S
  · have heq : (A ∪ B) ∩ matchingCut ends {v} = A ∩ matchingCut ends {v} := by
      ext e
      constructor
      · intro he
        obtain ⟨he,hi⟩ := mem_inter.mp he
        refine mem_inter.mpr ⟨(mem_union.mp he).elim id (fun hb => ?_),hi⟩
        have hc := (matchingCut_singleton_mem ends hn v e).mp hi
        have h1 : (ends e).1 ∈ S ∨ (ends e).2 ∈ S := by
          rcases hc with h | h
          · exact Or.inl (h.symm ▸ hv)
          · exact Or.inr (h.symm ▸ hv)
        have h2 := matchingSide_boundary_mem_of_both ends S e h1 (hB e hb)
        have h3 : e ∈ B ∩ matchingCut ends S := mem_inter.mpr ⟨hb,h2⟩
        exact (mem_inter.mp (hBoundary.symm ▸ h3)).1
      · intro he
        obtain ⟨ha,hc⟩ := mem_inter.mp he
        exact mem_inter.mpr ⟨mem_union_left _ ha,hc⟩
    rw [heq]
    exact matchingSide_project_degree ends S L hL v hv
  · have hcv : v ∈ univ \ S := by simp [hv]
    have heq : (A ∪ B) ∩ matchingCut ends {v} = B ∩ matchingCut ends {v} := by
      ext e
      constructor
      · intro he
        obtain ⟨he,hi⟩ := mem_inter.mp he
        refine mem_inter.mpr ⟨(mem_union.mp he).elim (fun ha => ?_) id,hi⟩
        have hc := (matchingCut_singleton_mem ends hn v e).mp hi
        have h2 : (ends e).1 ∈ univ \ S ∨ (ends e).2 ∈ univ \ S :=
          by
            rcases hc with h | h
            · exact Or.inl (h.symm ▸ hcv)
            · exact Or.inr (h.symm ▸ hcv)
        have h1 := matchingSide_boundary_mem_of_both ends S e (hA e ha) h2
        have h3 : e ∈ A ∩ matchingCut ends S := mem_inter.mpr ⟨ha,h1⟩
        exact (mem_inter.mp (hBoundary ▸ h3)).1
      · intro he
        obtain ⟨hb,hc⟩ := mem_inter.mp he
        exact mem_inter.mpr ⟨mem_union_right _ hb,hc⟩
    rw [heq]
    exact matchingSide_project_degree ends (univ \ S) R hR v hcv

end


noncomputable section
open Classical

private def perfectMatchingIncidences {V E K : Type*} [Fintype E] [Zero K] [One K]
    (ends : E → V × V) : Set (E → K) :=
  {z | ∃ J, LabelPerfectMatching ends J ∧ matchingIncidence J = z}

private theorem matching_eval_sum {E K ι : Type*} [AddCommMonoid K] [Fintype ι]
    (f : ι → E → K) (e : E) : (∑ i, f i) e = ∑ i, f i e :=
  map_sum (Pi.evalAddMonoidHom (fun _ : E => K) e) f univ

private theorem side_law_of_matching_hull {V E K : Type*} [Fintype V] [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (x : E → K) (S : Finset V)
    (h : (fun e : MatchingSideLabel ends S => x e.1) ∈
      convexHull K (perfectMatchingIncidences (matchingSideEnds ends S))) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → K) (M : ι → Finset (MatchingSideLabel ends S)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, LabelPerfectMatching (matchingSideEnds ends S) (M i)) ∧
      ∀ e : MatchingSideLabel ends S,
        (∑ i, if e.1 ∈ (M i).map (matchingSideLabelMap ends S) then w i else 0) = x e.1 := by
  obtain ⟨ι,inst,w,z,hw,ht,hz,hm⟩ := mem_convexHull_iff_exists_fintype.mp h
  let M (i : ι) := Classical.choose (hz i)
  have hM (i : ι) := Classical.choose_spec (hz i)
  refine ⟨ι,inst,w,M,hw,ht,fun i => (hM i).1,?_⟩
  intro e
  have hh := congrArg (fun f : MatchingSideLabel ends S → K => f e) hm
  change (∑ i, w i • z i) e = x e.1 at hh
  rw [matching_eval_sum] at hh
  have he (i : ι) : e.1 ∈ (M i).map (matchingSideLabelMap ends S) ↔ e ∈ M i := by
    change (matchingSideLabelMap ends S) e ∈ _ ↔ _
    constructor
    · intro hh
      obtain ⟨e',hm',he'⟩ := mem_map.mp hh
      exact ((matchingSideLabelMap ends S).injective he') ▸ hm'
    · exact fun h => mem_map_of_mem _ h
  refine Eq.trans (sum_congr rfl (fun i _ => ?_)) hh
  have hz' : (matchingIncidence (M i) : MatchingSideLabel ends S → K) = z i := (hM i).2
  rw [← hz',Pi.smul_apply,smul_eq_mul]
  unfold matchingIncidence
  by_cases hmem : e ∈ M i
  · rw [ite_eq_left ((he i).mpr hmem),ite_eq_left hmem,mul_one]
  · rw [ite_eq_right (fun h => hmem ((he i).mp h)),ite_eq_right hmem,mul_zero]

private theorem coupling_matching_laws {E I J K : Type*} [Fintype I] [Fintype J]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (C : Finset E) (x : E → K)
    (a : I → K) (b : J → K) (f : I → E) (g : J → E)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hf : ∀ i, f i ∈ C) (hg : ∀ j, g j ∈ C)
    (hL : ∀ e ∈ C, (∑ i, if f i = e then a i else 0) = x e)
    (hR : ∀ e ∈ C, (∑ j, if g j = e then b j else 0) = x e) :
    ∃ w : I × J → K, (∀ q, 0 ≤ w q) ∧ (∀ q, f q.1 ≠ g q.2 → w q = 0) ∧
      (∀ i, (∑ j, w (i,j)) = a i) ∧ ∀ j, (∑ i, w (i,j)) = b j := by
  let w (q : I × J) : K := if f q.1 = g q.2 then a q.1 * b q.2 / x (f q.1) else 0
  have hfa (i : I) : a i ≤ x (f i) := by
    rw [← hL _ (hf i)]
    exact single_le_sum (fun i _ => by split <;> simp [ha i]) (mem_univ i) |>.trans' (by simp)
  have hgb (j : J) : b j ≤ x (g j) := by
    rw [← hR _ (hg j)]
    exact single_le_sum (fun j _ => by split <;> simp [hb j]) (mem_univ j) |>.trans' (by simp)
  refine ⟨w,?_,fun q hq => by simp [w,hq],?_,?_⟩
  · intro q
    by_cases h : f q.1 = g q.2
    · rw [show w q = _ from ite_eq_left h]
      exact div_nonneg (mul_nonneg (ha _) (hb _)) ((ha _).trans (hfa _))
    · simp [w,h]
  · intro i
    have hsum : (∑ j, w (i,j)) = a i * (∑ j, if g j = f i then b j else 0) / x (f i) := by
      simp only [w,div_eq_mul_inv,mul_sum,sum_mul]
      apply sum_congr rfl
      intro j _
      by_cases h : g j = f i
      · simp [h]
      · simp [h,Ne.symm h]
    rw [hsum,hR _ (hf i)]
    by_cases hn : x (f i) = 0
    · have hz := le_antisymm ((hfa i).trans_eq hn) (ha i)
      simp [hz]
    · exact mul_div_cancel_right₀ _ hn
  · intro j
    have hsum : (∑ i, w (i,j)) = (∑ i, if f i = g j then a i else 0) * b j / x (g j) := by
      simp only [w,div_eq_mul_inv,sum_mul]
      apply sum_congr rfl
      intro i _
      by_cases h : f i = g j <;> simp [h]
    rw [hsum,hL _ (hg j)]
    by_cases hn : x (g j) = 0
    · have hz := le_antisymm ((hgb j).trans_eq hn) (hb j)
      simp [hz]
    · rw [mul_comm, mul_div_cancel_right₀ _ hn]

private theorem join_matching_hulls {V E K : Type*} [Fintype V] [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (x : E → K) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (S : Finset V)
    (hL : (fun e : MatchingSideLabel ends S => x e.1) ∈
      convexHull K (perfectMatchingIncidences (matchingSideEnds ends S)))
    (hR : (fun e : MatchingSideLabel ends (univ \ S) => x e.1) ∈
      convexHull K (perfectMatchingIncidences (matchingSideEnds ends (univ \ S)))) :
    x ∈ convexHull K (perfectMatchingIncidences ends) := by
  classical
  let T := univ \ S
  let C := matchingCut ends S
  obtain ⟨I,ifin,a,L,ha,haSum,hLgood,hLsum⟩ := side_law_of_matching_hull ends x S hL
  obtain ⟨J,jfin,b,R,hb,_,hRgood,hRsum⟩ := side_law_of_matching_hull ends x T hR
  let A (i : I) := (L i).map (matchingSideLabelMap ends S)
  let B (j : J) := (R j).map (matchingSideLabelMap ends T)
  have hF (i : I) : ∃ e, A i ∩ C = {e} := matchingSide_project_boundary ends S (L i) (hLgood i)
  have hG (j : J) : ∃ e, B j ∩ C = {e} := by
    have h := matchingSide_project_boundary ends T (R j) (hRgood j)
    simpa only [T,matchingCut_compl] using h
  let f (i : I) := Classical.choose (hF i)
  let g (j : J) := Classical.choose (hG j)
  have hf (i : I) : A i ∩ C = {f i} := Classical.choose_spec (hF i)
  have hg (j : J) : B j ∩ C = {g j} := Classical.choose_spec (hG j)
  have hfC (i : I) : f i ∈ C := (mem_inter.mp ((hf i).symm ▸ mem_singleton_self _)).2
  have hgC (j : J) : g j ∈ C := (mem_inter.mp ((hg j).symm ▸ mem_singleton_self _)).2
  have hLM (e : E) (he : e ∈ C) : (∑ i, if f i = e then a i else 0) = x e := by
    have hc := (mem_matchingCut ends S e).mp he
    have heS : (ends e).1 ∈ S ∨ (ends e).2 ∈ S := hc.imp And.left And.left
    have hA (i : I) : e ∈ A i ↔ f i = e := by
      rw [← show e ∈ A i ∩ C ↔ e ∈ A i from by simp [he],hf,mem_singleton]
      exact eq_comm
    have hs := hLsum ⟨e,heS⟩
    change (∑ i, if e ∈ A i then a i else 0) = x e at hs
    refine Eq.trans (sum_congr rfl (fun i _ => ?_)) hs
    by_cases hm : e ∈ A i
    · rw [ite_eq_left ((hA i).mp hm),ite_eq_left hm]
    · rw [ite_eq_right (fun h => hm ((hA i).mpr h)),ite_eq_right hm]
  have hRM (e : E) (he : e ∈ C) : (∑ j, if g j = e then b j else 0) = x e := by
    have hc := (mem_matchingCut ends S e).mp he
    have heT : (ends e).1 ∈ T ∨ (ends e).2 ∈ T := by
      simp only [T,mem_sdiff,mem_univ,true_and]
      exact hc.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
    have hB (j : J) : e ∈ B j ↔ g j = e := by
      rw [← show e ∈ B j ∩ C ↔ e ∈ B j from by simp [he],hg,mem_singleton]
      exact eq_comm
    have hs := hRsum ⟨e,heT⟩
    change (∑ j, if e ∈ B j then b j else 0) = x e at hs
    refine Eq.trans (sum_congr rfl (fun j _ => ?_)) hs
    by_cases hm : e ∈ B j
    · rw [ite_eq_left ((hB j).mp hm),ite_eq_left hm]
    · rw [ite_eq_right (fun h => hm ((hB j).mpr h)),ite_eq_right hm]
  obtain ⟨w,hw,hzero,hrow,hcol⟩ := coupling_matching_laws C x a b f g ha hb hfC hgC hLM hRM
  let good : Finset (I × J) := univ.filter (fun q => f q.1 = g q.2)
  let z (q : I × J) : E → K := matchingIncidence (A q.1 ∪ B q.2)
  have hz (q : I × J) (hq : q ∈ good) : z q ∈ perfectMatchingIncidences ends := by
    have h := (mem_filter.mp hq).2
    exact ⟨_,glue_matchingSides ends hn S _ _ (hLgood q.1) (hRgood q.2)
      (by change A q.1 ∩ C = B q.2 ∩ C; rw [hf,hg,h]),rfl⟩
  have hwSum : (∑ q ∈ good, w q) = 1 := by
    rw [sum_filter]
    have h (q : I × J) : (if f q.1 = g q.2 then w q else 0) = w q := by
      split
      · rfl
      · exact (hzero q (by assumption)).symm
    simp only [h,Fintype.sum_prod_type,hrow,haSum]
  have hSame (e : E) (heS : (ends e).1 ∈ S ∨ (ends e).2 ∈ S) (q : I × J)
      (hq : f q.1 = g q.2) : e ∈ A q.1 ∪ B q.2 ↔ e ∈ A q.1 := by
    constructor
    · intro h
      refine (mem_union.mp h).elim id (fun hB => ?_)
      have hc := matchingSide_boundary_mem_of_both ends S e heS
        (matchingSide_mem_of_project ends T (R q.2) e hB)
      have hh : e ∈ B q.2 ∩ C := mem_inter.mpr ⟨hB,hc⟩
      rw [hg,← hq,← hf] at hh
      exact (mem_inter.mp hh).1
    · exact mem_union_left _
  have hOther (e : E) (heT : (ends e).1 ∈ T ∨ (ends e).2 ∈ T) (q : I × J)
      (hq : f q.1 = g q.2) : e ∈ A q.1 ∪ B q.2 ↔ e ∈ B q.2 := by
    constructor
    · intro h
      refine (mem_union.mp h).elim (fun hA => ?_) id
      have hc := matchingSide_boundary_mem_of_both ends S e
        (matchingSide_mem_of_project ends S (L q.1) e hA) heT
      have hh : e ∈ A q.1 ∩ C := mem_inter.mpr ⟨hA,hc⟩
      rw [hf,hq,← hg] at hh
      exact (mem_inter.mp hh).1
    · exact mem_union_right _
  have hzSum : (∑ q ∈ good, w q • z q) = x := by
    have hUniv : (∑ q ∈ good, w q • z q) = ∑ q, w q • z q := by
      apply sum_subset (filter_subset _ _)
      intro q _ hq
      rw [hzero q (fun h => hq (mem_filter.mpr ⟨mem_univ _,h⟩)),zero_smul]
    rw [hUniv]
    ext e
    rw [matching_eval_sum]
    change (∑ q : I × J, w q * (if e ∈ A q.1 ∪ B q.2 then 1 else 0)) = x e
    by_cases heS : (ends e).1 ∈ S ∨ (ends e).2 ∈ S
    · have he (q : I × J) : w q * (if e ∈ A q.1 ∪ B q.2 then 1 else 0) =
          w q * (if e ∈ A q.1 then 1 else 0) := by
        by_cases hq : f q.1 = g q.2
        · simp only [hSame e heS q hq]
        · rw [hzero q hq,zero_mul,zero_mul]
      simp only [he,Fintype.sum_prod_type]
      refine (sum_congr rfl (fun i _ => ?_)).trans (hLsum ⟨e,heS⟩)
      change (∑ j, w (i,j) * (if e ∈ A i then 1 else 0)) = if e ∈ A i then a i else 0
      by_cases h : e ∈ A i
      · rw [ite_eq_left h,ite_eq_left h]
        simp only [mul_one,hrow]
      · rw [ite_eq_right h,ite_eq_right h]
        simp
    · have heT : (ends e).1 ∈ T ∨ (ends e).2 ∈ T := by
        simp only [T,mem_sdiff,mem_univ,true_and]
        tauto
      have he (q : I × J) : w q * (if e ∈ A q.1 ∪ B q.2 then 1 else 0) =
          w q * (if e ∈ B q.2 then 1 else 0) := by
        by_cases hq : f q.1 = g q.2
        · simp only [hOther e heT q hq]
        · rw [hzero q hq,zero_mul,zero_mul]
      simp only [he,Fintype.sum_prod_type]
      rw [sum_comm]
      refine (sum_congr rfl (fun j _ => ?_)).trans (hRsum ⟨e,heT⟩)
      change (∑ i, w (i,j) * (if e ∈ B j then 1 else 0)) = if e ∈ B j then b j else 0
      by_cases h : e ∈ B j
      · rw [ite_eq_left h,ite_eq_left h]
        simp only [mul_one,hcol]
      · rw [ite_eq_right h,ite_eq_right h]
        simp
  rw [← hzSum,← centerMass_eq_of_sum_1 _ _ hwSum]
  exact good.centerMass_mem_convexHull (fun q _ => hw q) (hwSum.symm ▸ zero_lt_one) hz

universe u v

/-- Edmonds' perfect-matching polytope for finite graphs with labelled parallel
edges. Tight odd cuts are split into smaller graphs and the two distributions
are joined along their common crossing label. -/
private theorem fractional_perfect_matching_hull
    {V : Type u} {E : Type v} {K : Type*} [Fintype V] [Fintype E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ends : E → V × V) (x : E → K) (hn : ∀ e, (ends e).1 ≠ (ends e).2)
    (hx : FractionalPerfectMatching ends x) :
    x ∈ convexHull K (perfectMatchingIncidences ends) := by
  classical
  have prove (n : ℕ) :
      ∀ (V' : Type u) [Fintype V'] (E' : Type v) [Fintype E'] (f : E' → V' × V')
        (z : E' → K), (∀ e, (f e).1 ≠ (f e).2) → FractionalPerfectMatching f z →
          Fintype.card V' = n → z ∈ convexHull K (perfectMatchingIncidences f) := by
    induction n using Nat.strong_induction_on with
    | ind n smaller =>
      intro V' instV E' instE f z₀ hf hz₀ hn'
      have peel (m : ℕ) : ∀ z : E' → K, FractionalPerfectMatching f z →
          matchingProgressMeasure f z = m → z ∈ convexHull K (perfectMatchingIncidences f) := by
        induction m using Nat.strong_induction_on with
        | ind m smallerMeasure =>
          intro z hz hm
          by_cases ht : ∃ S : Finset V', Odd S.card ∧ 1 < S.card ∧ 1 < (univ \ S).card ∧
              (∑ e ∈ matchingCut f S, z e) = 1
          · obtain ⟨S,hS,hSsize,hTsize,hSval⟩ := ht
            let T := univ \ S
            have hT : Odd T.card := matching_odd_complement S (fractional_matching_even_vertices f z hz) hS
            have hTval : (∑ e ∈ matchingCut f T, z e) = 1 := by
              rw [show matchingCut f T = matchingCut f S from matchingCut_compl f S]
              exact hSval
            have hST : T.card + S.card = n := by
              simpa only [T,card_univ,hn'] using card_sdiff_add_card_eq_card (subset_univ S)
            have hs : Fintype.card (Option S) < n := by
              rw [Fintype.card_option,Fintype.card_coe]
              change 1 < T.card at hTsize
              omega
            have ht : Fintype.card (Option T) < n := by
              rw [Fintype.card_option,Fintype.card_coe]
              omega
            have hL := smaller _ hs (Option S) (MatchingSideLabel f S) (matchingSideEnds f S) _
              (matchingSideEnds_loopless f hf S) (matchingSide_feasible f z hz S hS hSval) rfl
            have hR := smaller _ ht (Option T) (MatchingSideLabel f T) (matchingSideEnds f T) _
              (matchingSideEnds_loopless f hf T) (matchingSide_feasible f z hz T hT hTval) rfl
            exact join_matching_hulls f z hf S hL hR
          · have ht' (S : Finset V') (hS : Odd S.card) (hval : (∑ e ∈ matchingCut f S, z e) = 1) :
                ¬ (1 < S.card ∧ 1 < (univ \ S).card) := fun h =>
              ht ⟨S,hS,h.1,h.2,hval⟩
            obtain ⟨M,hM,h⟩ := peel_without_nontrivial_tight_cut f z hf hz ht'
            have hmem : (matchingIncidence M : E' → K) ∈ convexHull K (perfectMatchingIncidences f) :=
              subset_convexHull K _ ⟨M,hM,rfl⟩
            rcases h with h | ⟨θ,y,hθ,hθ',hy,hmeasure,hvalue⟩
            · exact h.symm ▸ hmem
            · have hyHull := smallerMeasure _ (hmeasure.trans_eq hm) y hy rfl
              have hrew : z = θ • matchingIncidence M + (1 - θ) • y := by
                ext e
                exact hvalue e
              rw [hrew]
              exact convex_convexHull K _ hmem hyHull hθ.le (sub_nonneg.mpr hθ'.le) (by ring)
      exact peel _ z₀ hz₀ rfl
  exact prove _ V E ends x hn hx rfl

end

end BoundedWeights.ExactLP
