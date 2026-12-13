module

public import Solution.Frontier.SplitMass
public import Solution.Graph.BidirectedIndex
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Temporarily subdivide selected labels. The second slot of a label that
is left intact is a zero-capacity loop and preserves label indexing. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

variable (G : Graph) (J : Edges G)

abbrev LiftVertex (G : Graph) (J : Edges G) := Fin (G.n + J.card)

@[expose] def originalVertex (v : V G) : LiftVertex G J := v.castAdd J.card

@[expose] def middleVertex (e : E G) (he : e ∈ J) : LiftVertex G J :=
  ((J.orderIsoOfFin rfl).symm ⟨e,he⟩).natAdd G.n

lemma originalVertex_injective : Function.Injective (originalVertex G J) :=
  fun _ _ h => Fin.ext (congrArg (fun v : LiftVertex G J => v.val) h)

lemma middleVertex_not_original (e : E G) (he : e ∈ J) (v : V G) :
    middleVertex G J e he ≠ originalVertex G J v := by
  have hv := v.isLt
  intro h
  have hd := congrArg Fin.val h
  change G.n + _ = v.val at hd
  omega

lemma middleVertex_injective {e f : E G} (he : e ∈ J) (hf : f ∈ J)
    (h : middleVertex G J e he = middleVertex G J f hf) : e = f := by
  have hVal := congrArg Fin.val h
  change G.n + (((J.orderIsoOfFin rfl).symm ⟨e,he⟩) : Fin J.card).val =
    G.n + (((J.orderIsoOfFin rfl).symm ⟨f,hf⟩) : Fin J.card).val at hVal
  have heq : (J.orderIsoOfFin rfl).symm ⟨e,he⟩ = (J.orderIsoOfFin rfl).symm ⟨f,hf⟩ :=
    Fin.ext (Nat.add_left_cancel hVal)
  exact congrArg Subtype.val ((J.orderIsoOfFin rfl).symm.injective heq)

lemma expanded_vertex_cases (v : LiftVertex G J) :
    (∃ a : V G, originalVertex G J a = v) ∨ ∃ e : E G, ∃ he : e ∈ J, middleVertex G J e he = v := by
  refine Fin.addCases (fun a => Or.inl ⟨a,rfl⟩) (fun j => ?_) v
  let e := J.orderIsoOfFin rfl j
  refine Or.inr ⟨e.val,e.property,?_⟩
  change (((J.orderIsoOfFin rfl).symm e) : Fin J.card).natAdd G.n = _
  rw [OrderIso.symm_apply_apply]

@[expose] def subdividedEnds (a : Arc G) : LiftVertex G J × LiftVertex G J :=
  let (v,w) := G.ends a.1
  if h : a.1 ∈ J then
    if a.2 then (middleVertex G J a.1 h,originalVertex G J w)
    else (originalVertex G J v,middleVertex G J a.1 h)
  else if a.2 then (originalVertex G J v,originalVertex G J v)
    else (originalVertex G J v,originalVertex G J w)

@[reducible, expose] def subdivided : Graph where
  n := G.n + J.card
  m := G.m + G.m
  ends := subdividedEnds G J ∘ G.bidirectedArc
  c := fun _ => 0
  nonneg := fun _ => le_rfl

@[expose] def subdividedPoint (u : Point G) : Point (subdivided G J) := fun i =>
  let a := G.bidirectedArc i
  if a.1 ∈ J ∨ a.2 = false then u a.1 else 0

@[expose] def originalPart (S : Shore (subdivided G J)) : Shore G :=
  univ.filter fun v => originalVertex G J v ∈ S

@[expose] def extendedShore (C : Shore G) : Shore (subdivided G J) :=
  C.image (originalVertex G J) ∪
    (J.attach.filter fun e => e.val ∈ G.internal univ C).image fun e => middleVertex G J e.val e.property

@[simp] lemma mem_originalPart (S : Shore (subdivided G J)) (v : V G) :
    v ∈ originalPart G J S ↔ originalVertex G J v ∈ S := by simp [originalPart]

@[simp] lemma original_mem_extended (C : Shore G) (v : V G) :
    originalVertex G J v ∈ extendedShore G J C ↔ v ∈ C := by
  refine ⟨?_,fun h => mem_union_left _ (mem_image_of_mem _ h)⟩
  intro h
  rcases mem_union.mp h with h | h
  · obtain ⟨w,hw,hv⟩ := mem_image.mp h
    exact originalVertex_injective G J hv ▸ hw
  · obtain ⟨e,_,he⟩ := mem_image.mp h
    exact (middleVertex_not_original G J e.val e.property v he).elim

@[simp] lemma middle_mem_extended (C : Shore G) (e : E G) (he : e ∈ J) :
    middleVertex G J e he ∈ extendedShore G J C ↔ e ∈ G.internal univ C := by
  refine ⟨?_,fun h => mem_union_right _ (mem_image.mpr ⟨⟨e,he⟩,mem_filter.mpr ⟨mem_attach _ _,h⟩,rfl⟩)⟩
  intro h
  rcases mem_union.mp h with h | h
  · obtain ⟨v,_,hv⟩ := mem_image.mp h
    exact (middleVertex_not_original G J e he v hv.symm).elim
  · obtain ⟨f,hf,hEq⟩ := mem_image.mp h
    exact middleVertex_injective G J f.property he hEq ▸ (mem_filter.mp hf).2

lemma extendedShore_mono : Monotone (extendedShore G J) := by
  intro A B hAB v hv
  rcases expanded_vertex_cases G J v with ⟨a,rfl⟩ | ⟨e,he,rfl⟩
  · exact (original_mem_extended G J B a).mpr (hAB ((original_mem_extended G J A a).mp hv))
  · have h := (middle_mem_extended G J A e he).mp hv
    exact (middle_mem_extended G J B e he).mpr (mem_filter.mpr ⟨mem_univ _,hAB (mem_filter.mp h).2.1,hAB (mem_filter.mp h).2.2⟩)

lemma extendedShore_disjoint {A B : Shore G} (hd : Disjoint A B) :
    Disjoint (extendedShore G J A) (extendedShore G J B) := by
  apply disjoint_left.mpr
  intro v hv hw
  rcases expanded_vertex_cases G J v with ⟨a,rfl⟩ | ⟨e,he,rfl⟩
  · exact disjoint_left.mp hd ((original_mem_extended G J A a).mp hv) ((original_mem_extended G J B a).mp hw)
  · exact disjoint_left.mp hd ((mem_filter.mp ((middle_mem_extended G J A e he).mp hv)).2.1)
      ((mem_filter.mp ((middle_mem_extended G J B e he).mp hw)).2.1)

@[expose] def labelContribution (u : Point G) (S : Shore (subdivided G J)) (a : Arc G) : ℝ :=
  if ¬ ((subdividedEnds G J a).1 ∈ S ↔ (subdividedEnds G J a).2 ∈ S) then
    if a.1 ∈ J ∨ a.2 = false then u a.1 else 0 else 0

lemma borderMass_by_label (u : Point G) (S : Shore (subdivided G J)) :
    borderMass (subdivided G J) (subdividedPoint G J u) S =
      ∑ e, (labelContribution G J u S (e,false) + labelContribution G J u S (e,true)) := by
  change (subdivided G J).mass (subdividedPoint G J u) ((subdivided G J).cut univ S) = _
  unfold mass cut
  rw [sum_filter]
  calc
    _ = ∑ a : Arc G, labelContribution G J u S a := by
      apply Fintype.sum_equiv G.bidirectedArc
      intro i
      have h (h₁ : ¬ (((subdivided G J).ends i).1 ∈ S ↔ ((subdivided G J).ends i).2 ∈ S)) :
          ¬ ((subdividedEnds G J (G.bidirectedArc i)).1 ∈ S ↔ (subdividedEnds G J (G.bidirectedArc i)).2 ∈ S) := h₁
      by_cases h₁ : ¬ (((subdivided G J).ends i).1 ∈ S ↔ ((subdivided G J).ends i).2 ∈ S)
      · rw [ite_eq_left h₁,labelContribution,ite_eq_left (h h₁)]
        rfl
      · have hk : ¬ (¬ ((subdividedEnds G J (G.bidirectedArc i)).1 ∈ S ↔
            (subdividedEnds G J (G.bidirectedArc i)).2 ∈ S)) := fun he => h₁ he
        rw [ite_eq_right h₁,labelContribution,ite_eq_right hk]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool,add_comm]

private lemma label_case (u : Point G) (S : Shore (subdivided G J)) (e : E G) :
    let p : Prop := originalVertex G J (G.ends e).1 ∈ S
    let q : Prop := originalVertex G J (G.ends e).2 ∈ S
    labelContribution G J u S (e,false) + labelContribution G J u S (e,true) =
      if h : e ∈ J then
        let t : Prop := middleVertex G J e h ∈ S
        (if ¬ (p ↔ t) then u e else 0) + (if ¬ (t ↔ q) then u e else 0)
      else if ¬ (p ↔ q) then u e else 0 := by
  by_cases h : e ∈ J <;> simp [labelContribution,subdividedEnds,h]

theorem extended_border (u : Point G) (C : Shore G) :
    borderMass (subdivided G J) (subdividedPoint G J u) (extendedShore G J C) = borderMass G u C := by
  rw [borderMass_by_label]
  change _ = ∑ e ∈ G.cut univ C, u e
  rw [cut,sum_filter]
  apply sum_congr rfl
  intro e _
  rw [label_case]
  by_cases h : e ∈ J
  · simp only [dite_eq_left h,original_mem_extended,middle_mem_extended,internal,mem_filter,mem_univ,true_and]
    by_cases h₁ : (G.ends e).1 ∈ C <;> by_cases h₂ : (G.ends e).2 ∈ C <;> simp [h₁,h₂]
  · simp [h]

theorem original_border_le (u : Point G) (hu : ∀ e, 0 ≤ u e) (S : Shore (subdivided G J)) :
    borderMass G u (originalPart G J S) ≤ borderMass (subdivided G J) (subdividedPoint G J u) S := by
  rw [borderMass_by_label]
  change (∑ e ∈ G.cut univ (originalPart G J S),u e) ≤ _
  rw [cut,sum_filter]
  apply sum_le_sum
  intro e _
  rw [label_case]
  by_cases h : e ∈ J
  · simp only [dite_eq_left h,mem_originalPart]
    by_cases h₁ : originalVertex G J (G.ends e).1 ∈ S <;> by_cases h₂ : originalVertex G J (G.ends e).2 ∈ S <;>
      by_cases h₃ : middleVertex G J e h ∈ S <;> simp [h₁,h₂,h₃,hu e,add_nonneg (hu e) (hu e)]
  · simp [h]

theorem expanded_cut_lower (u : Point G) (hu : ∀ e, 0 ≤ u e)
    (hU : ∀ C, G.proper C → 2 ≤ borderMass G u C) (hJ : ∀ e ∈ J, 98/100 ≤ u e)
    (S : Shore (subdivided G J)) (hS : (subdivided G J).proper S) :
    196/100 ≤ borderMass (subdivided G J) (subdividedPoint G J u) S := by
  by_cases hO : G.proper (originalPart G J S)
  · exact (by norm_num : (196/100:ℝ) ≤ 2).trans ((hU _ hO).trans (original_border_le G J u hu S))
  · have hz : originalPart G J S = ∅ ∨ originalPart G J S = univ := by
      by_contra! h
      exact hO ⟨h.1,h.2⟩
    have hOne {e : E G} (he : e ∈ J) (hx : ¬ (originalVertex G J (G.ends e).1 ∈ S ↔ middleVertex G J e he ∈ S))
        (hy : ¬ (middleVertex G J e he ∈ S ↔ originalVertex G J (G.ends e).2 ∈ S)) :
        196/100 ≤ borderMass (subdivided G J) (subdividedPoint G J u) S := by
      rw [borderMass_by_label]
      have hn (j : E G) : 0 ≤ labelContribution G J u S (j,false) + labelContribution G J u S (j,true) := by
        apply add_nonneg <;> unfold labelContribution <;> split <;>
          first | exact le_refl _ | (split <;> first | exact hu j | exact le_refl _)
      have hl := single_le_sum (s := (univ : Edges G)) (fun j _ => hn j) (mem_univ e)
      have heq : labelContribution G J u S (e,false) + labelContribution G J u S (e,true) = u e + u e := by
        rw [label_case,dite_eq_left he]
        dsimp only
        rw [ite_eq_left hx,ite_eq_left hy]
      rw [heq] at hl
      exact (by linarith only [hJ e he] : (196/100:ℝ) ≤ u e + u e).trans hl
    rcases hz with h | h
    · have hOriginal (v : V G) : originalVertex G J v ∉ S := fun hv => notMem_empty v
        (h ▸ (mem_originalPart G J S v).mpr hv)
      obtain ⟨v,hv⟩ := hS.1
      rcases expanded_vertex_cases G J v with ⟨w,rfl⟩ | ⟨e,he,rfl⟩
      · exact (hOriginal w hv).elim
      · exact hOne he (fun h => hOriginal _ (h.mpr hv)) (fun h => hOriginal _ (h.mp hv))
    · have hOriginal (v : V G) : originalVertex G J v ∈ S := (mem_originalPart G J S v).mp (h.symm ▸ mem_univ v)
      obtain ⟨v,hv⟩ : ∃ v, v ∉ S := by
        by_contra! h
        exact hS.2 (eq_univ_of_forall h)
      rcases expanded_vertex_cases G J v with ⟨w,rfl⟩ | ⟨e,he,rfl⟩
      · exact (hv (hOriginal w)).elim
      · exact hOne he (fun h => hv (h.mp (hOriginal _))) (fun h => hv (h.mpr (hOriginal _)))

end WeightedECSS.Frontier
