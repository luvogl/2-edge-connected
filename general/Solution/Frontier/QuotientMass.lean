module

public import Solution.Frontier.QuotientCuts
import Mathlib.Tactic

/-! Transfer fractional prices and crossing masses between the frontier
quotient and the physical labels. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.QuotientData
open Graph

variable (q : QuotientData) (d : Guide q.G) (I : Edges q.G) (hd : ∀ e, 0 ≤ d e)

lemma bought_univ : q.bought univ = q.inter := by ext e; simp [bought]

lemma bought_erase (e : E q.G) : q.bought (univ.erase (q.physical e)) = q.inter.erase e := by
  ext f
  simp only [bought, mem_filter,mem_erase,mem_univ,and_true,q.phys_inj.ne_iff]
  tauto

lemma guide_physical (g : Guide q.G) (e : E q.G) : q.guide g (q.physical e) = if e ∈ q.inter then g e else 0 := by
  rw [guide,physical,Fin.addCases_left]

lemma guide_virtual (g : Guide q.G) : q.guide g q.virtual = 0 := by
  rw [guide,virtual,show Fin.last q.G.m = (0 : Fin 1).natAdd q.G.m from rfl,Fin.addCases_right]

lemma price_physical (e : E q.G) : (q.graph d I hd).c (q.physical e) = if e ∈ q.inter \ I then d e else 0 := by
  change q.price d I (q.physical e) = _
  rw [price,physical,Fin.addCases_left]

lemma price_virtual : (q.graph d I hd).c q.virtual = 0 := by
  change q.price d I q.virtual = _
  rw [price,virtual,show Fin.last q.G.m = (0 : Fin 1).natAdd q.G.m from rfl,Fin.addCases_right]

lemma installed_free : q.installed I ⊆ (q.graph d I hd).free := by
  intro i hi
  apply ((q.graph d I hd).mem_free_iff i).mpr
  rcases mem_insert.mp hi with rfl | hi
  · exact q.price_virtual d I hd
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    rw [q.price_physical d I hd e,ite_eq_right (fun h => (mem_sdiff.mp h).2 (mem_inter.mp he).1)]

lemma bought_label {H : Finset q.Label} {e : E q.G} (h : e ∈ q.bought H) : e ∈ q.inter ∧ q.physical e ∈ H :=
  mem_filter.mp h

lemma installed_physical {e : E q.G} (he : e ∈ q.inter) : q.physical e ∈ q.installed I ↔ e ∈ I := by
  constructor
  · intro hm
    rcases mem_insert.mp hm with hm | hm
    · exact (q.phys_ne_virt _ hm).elim
    · obtain ⟨f,hf,hEq⟩ := mem_image.mp hm
      exact q.phys_inj hEq ▸ (mem_inter.mp hf).1
  · intro h
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_inter.mpr ⟨h,he⟩))

lemma spend_le (g : Guide q.G) (hg : ∀ e, 0 ≤ g e) :
    (q.graph d I hd).z (realPoint (q.guide g)) ≤ ∑ e ∈ q.inter, (d e : ℝ) * (g e : ℝ) := by
  unfold z spend realPoint
  rw [Fin.sum_univ_add]
  have he : (∑ e : Fin 1, ((q.graph d I hd).c (e.natAdd q.G.m) : ℝ) * (q.guide g (e.natAdd q.G.m) : ℝ)) = 0 := by
    apply sum_eq_zero
    intro j _
    have hj : j.natAdd q.G.m = q.virtual := by rw [show j = (0 : Fin 1) from Subsingleton.elim _ _]; rfl
    rw [hj,q.price_virtual d I hd,Rat.cast_zero,zero_mul]
  rw [he,add_zero]
  have hQ : q.inter = (univ : Edges q.G).filter (· ∈ q.inter) := by ext e; simp
  conv_rhs => rw [hQ,sum_filter]
  apply sum_le_sum
  intro e _
  change ((q.graph d I hd).c (q.physical e) : ℝ) * (q.guide g (q.physical e) : ℝ) ≤ _
  rw [q.price_physical d I hd,q.guide_physical]
  by_cases he : e ∈ q.inter <;> by_cases hi : e ∈ I <;>
    simp [he,hi,mul_nonneg (Rat.cast_nonneg.mpr (hd e)) (Rat.cast_nonneg.mpr (hg e))]

lemma price_bought (H : Finset q.Label) :
    (q.graph d I hd).price H = q.G.cost d ((q.bought H) \ I) := by
  unfold Graph.price cost
  have hL : H = (univ : Finset q.Label).filter (· ∈ H) := by ext i; simp
  nth_rw 1 [hL]
  rw [sum_filter,Fin.sum_univ_add]
  have he : (∑ i : Fin 1, if i.natAdd q.G.m ∈ H then (q.graph d I hd).c (i.natAdd q.G.m) else 0) = 0 := by
    apply sum_eq_zero
    intro j _
    have hj : j.natAdd q.G.m = q.virtual := by rw [show j = (0 : Fin 1) from Subsingleton.elim _ _]; rfl
    rw [hj,q.price_virtual d I hd]
    simp
  rw [he,add_zero]
  have hr : q.bought H \ I = (univ : Edges q.G).filter (fun e => e ∈ q.bought H \ I) := by ext i; simp
  conv_rhs => rw [hr,sum_filter]
  apply sum_congr rfl
  intro e _
  change (if q.physical e ∈ H then (q.graph d I hd).c (q.physical e) else 0) = _
  rw [q.price_physical d I hd]
  simp only [mem_sdiff,bought,mem_filter]
  by_cases he : e ∈ q.inter <;> by_cases hi : e ∈ I <;> by_cases hh : q.physical e ∈ H <;> simp [he,hi,hh]

lemma price_bought_add_installed (H : Finset q.Label) (hI : I ⊆ q.inter) (hH : q.installed I ⊆ H) :
    q.G.cost d (q.bought H) = (q.graph d I hd).price H + q.G.cost d I := by
  have hb : I ⊆ q.bought H := fun e he => mem_filter.mpr ⟨hI he,hH ((q.installed_physical I (hI he)).mpr he)⟩
  rw [q.price_bought d I hd H]
  have he := sum_sdiff (s₁ := I) (s₂ := q.bought H) (f := d) hb
  exact he.symm

lemma mass_cut (g : Guide q.G) (H : Finset q.Label) (S : Finset q.Id) :
    (∑ e ∈ (q.graph d I hd).cut H S,q.guide g e) = ∑ e ∈ q.G.cut (q.bought H) (q.foldShore S),g e := by
  rw [q.cut_as_physical_or_virtual d I hd H S]
  have hDis : Disjoint ((q.G.cut (q.bought H) (q.foldShore S)).image q.physical)
      (if q.virtual ∈ (q.graph d I hd).cut H S then {q.virtual} else ∅) := by
    split
    · apply disjoint_left.mpr
      intro i hi hv
      obtain ⟨e,_,rfl⟩ := mem_image.mp hi
      exact q.phys_ne_virt e (mem_singleton.mp hv)
    · exact disjoint_empty_right _
  rw [sum_union hDis,sum_image q.phys_inj.injOn]
  have hZero : (∑ i ∈ (if q.virtual ∈ (q.graph d I hd).cut H S then {q.virtual} else ∅),q.guide g i) = 0 := by
    split <;> simp [q.guide_virtual]
  rw [hZero,add_zero]
  apply sum_congr rfl
  intro e he
  have hi := (q.bought_label ((q.G.mem_cut_iff _ _ _).mp he).1).1
  rw [q.guide_physical,ite_eq_left hi]

lemma internal_cut_between {A S R : Shore q.G} {B : Edges q.G} (hS : S ⊆ A) (hR : R = A \ S) :
    q.G.cut (q.G.internal B A) S = B ∩ linksBetween q.G S R := by
  ext e
  rw [q.G.mem_cut_iff,mem_inter,mem_linksBetween,hR]
  simp only [internal,mem_filter,mem_sdiff]
  have hL (h : (q.G.ends e).1 ∈ S) := hS h
  have hR (h : (q.G.ends e).2 ∈ S) := hS h
  tauto

lemma between_is_inter (S T : Finset q.Id) (hST : Disjoint S T) :
    linksBetween q.G (q.foldShore S) (q.foldShore T) ⊆ q.inter := by
  intro e he
  rcases mem_linksBetween.mp he with ⟨hS,hT⟩ | ⟨hS,hT⟩
  · have h₁ := q.foldShore_subset _ hS
    have h₂ := q.foldShore_subset _ hT
    let i := q.route (q.G.ends e).1
    have hFirst := q.route_mem _ h₁
    have hSecond : (q.G.ends e).2 ∉ q.member i := by
      intro hFin
      have hI : i ∈ S := (q.route_in h₁ S).mp hS
      have hJ : i ∈ T := by
        have hv : (q.G.ends e).2 ∈ q.foldShore T := hT
        exact (q.part.cut_owner (q.member_mem i) (fun _ h => by
          obtain ⟨j,_,rfl⟩ := mem_image.mp h
          exact q.member_mem j) hFin).mp hv |> fun hh => by
          obtain ⟨j,hj,he⟩ := mem_image.mp hh
          exact q.member_injective he ▸ hj
      exact disjoint_left.mp hST hI hJ
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁,h₂⟩,q.member i,q.member_mem i,
      (q.G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,fun h => hSecond (h.mp hFirst)⟩⟩
  · have h₁ := q.foldShore_subset _ hT
    have h₂ := q.foldShore_subset _ hS
    let i := q.route (q.G.ends e).2
    have hFirst := q.route_mem _ h₂
    have hSecond : (q.G.ends e).1 ∉ q.member i := by
      intro hFin
      have hI : i ∈ S := (q.route_in h₂ S).mp hS
      have hJ : i ∈ T := by
        exact (q.part.cut_owner (q.member_mem i) (fun _ h => by
          obtain ⟨j,_,rfl⟩ := mem_image.mp h
          exact q.member_mem j) hFin).mp hT |> fun hh => by
          obtain ⟨j,hj,he⟩ := mem_image.mp hh
          exact q.member_injective he ▸ hj
      exact disjoint_left.mp hST hI hJ
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁,h₂⟩,q.member i,q.member_mem i,
      (q.G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,fun h => hSecond (h.mpr hFirst)⟩⟩

lemma physical_cut_between (S : Finset q.Id) : q.G.cut q.inter (q.foldShore S) =
    linksBetween q.G (q.foldShore S) (q.C \ q.foldShore S) := by
  have he : q.G.internal q.inter q.C = q.inter := by
    ext e
    simp only [internal,mem_filter]
    refine and_iff_left_of_imp ?_
    intro h
    exact (mem_filter.mp (mem_filter.mp h).1).2
  have hS := q.foldShore_subset S
  rw [← he, q.internal_cut_between hS rfl]
  have h := q.between_is_inter S ((univ : Finset q.Id) \ S) disjoint_sdiff
  rw [q.foldShore_opposite] at h
  exact inter_eq_right.mpr h

lemma ordinary_mass_lower (g : Guide q.G) (hBox : q.G.boxed (realPoint g))
    (hC : borderMass q.G (realPoint g) q.C ≤ 201/100) (S : Finset q.Id) (hS : (q.graph d I hd).proper S) :
    (995 : ℚ)/1000 ≤ ∑ e ∈ (q.graph d I hd).cut univ S,q.guide g e := by
  rw [q.mass_cut d I hd g univ S,q.bought_univ,q.physical_cut_between]
  let U := q.foldShore S
  let W := q.C \ U
  have hU : U.Nonempty := q.foldShore_nonempty hS.1
  have hW : W.Nonempty := by
    change (q.C \ q.foldShore S).Nonempty
    rw [← q.foldShore_opposite]
    apply q.foldShore_nonempty
    exact nonempty_iff_ne_empty.mpr fun h => hS.2 (sdiff_eq_empty_iff_subset.mp h |> univ_subset_iff.mp)
  have hd' : Disjoint U W := disjoint_sdiff
  have hU' : q.G.proper U := ⟨hU,fun h => by obtain ⟨v,hv⟩ := hW; exact disjoint_left.mp hd' (h.symm ▸ mem_univ v) hv⟩
  have hW' : q.G.proper W := ⟨hW,fun h => by obtain ⟨v,hv⟩ := hU; exact disjoint_left.mp hd' hv (h.symm ▸ mem_univ v)⟩
  have hTotal : U ∪ W = q.C := by
    rw [union_comm,sdiff_union_of_subset (q.foldShore_subset S)]
  have hEq := borderMass_union q.G (realPoint g) hd'
  rw [hTotal] at hEq
  have h := hBox.2 _ hU'
  have h' := hBox.2 _ hW'
  have hR : (995 : ℝ)/1000 ≤ crossingMass q.G (realPoint g) U W := by linarith only [h,h',hC,hEq]
  change (995 : ℝ)/1000 ≤ ∑ e ∈ linksBetween q.G U W, (g e : ℝ) at hR
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact hR

end WeightedECSS.Frontier.QuotientData
