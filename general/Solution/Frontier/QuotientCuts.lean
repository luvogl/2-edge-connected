module

public import Solution.Frontier.Quotient
public import Solution.Frontier.SplitMass
import Mathlib.Tactic

/-! Project edge and vertex deletion cut certificates from the frontier quotient. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.QuotientData
open Graph

variable (q : QuotientData) (d : Guide q.G) (I : Edges q.G) (hd : ∀ e, 0 ≤ d e)

lemma member_image_univ : (univ : Finset q.Id).image q.member = q.members := by
  ext F
  refine ⟨?_,?_⟩
  · rintro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact q.member_mem i
  · intro h
    obtain ⟨i,rfl⟩ := q.member_exists F h
    exact mem_image_of_mem _ (mem_univ i)

lemma member_image_erase (v : q.Id) : ((univ : Finset q.Id).erase v).image q.member = q.members.erase (q.member v) := by
  rw [image_erase q.member_injective]
  exact congrArg (fun F : Finset (Shore q.G) => F.erase (q.member v)) q.member_image_univ

lemma foldShore_opposite (S : Finset q.Id) : q.foldShore (univ \ S) = q.C \ q.foldShore S := by
  ext v
  by_cases hv : v ∈ q.C
  · rw [q.route_in hv]
    simp only [mem_sdiff,mem_univ,true_and,hv,q.route_in hv]
  · have hs : v ∉ q.foldShore (univ \ S) := fun h => hv (q.foldShore_subset _ h)
    simp [hv,hs]

lemma foldShore_nonempty {S : Finset q.Id} (hS : S.Nonempty) : (q.foldShore S).Nonempty := by
  obtain ⟨i,hi⟩ := hS
  obtain ⟨v,hv⟩ := q.part.nonempty _ (q.member_mem i)
  exact ⟨v,mem_biUnion.mpr ⟨q.member i,mem_image_of_mem _ hi,hv⟩⟩

lemma foldShore_route_single (i : q.Id) : q.foldShore {i} = q.member i := by
  simp [foldShore]

lemma mem_physical_cut {H : Finset q.Label} (S : Finset q.Id) (e : E q.G) :
    q.physical e ∈ (q.graph d I hd).cut H S ↔ e ∈ q.G.cut (q.bought H) (q.foldShore S) := by
  have h₀ := q.physical_crossing (d := d) (I := I) (hd := hd) S e
  rw [(q.graph d I hd).mem_cut_iff,q.G.mem_cut_iff] at h₀ ⊢
  simp only [mem_univ,true_and] at h₀
  simp only [bought,mem_filter]
  tauto

lemma cut_as_physical_or_virtual (H : Finset q.Label) (S : Finset q.Id) :
    (q.graph d I hd).cut H S = (q.G.cut (q.bought H) (q.foldShore S)).image q.physical ∪
      if q.virtual ∈ (q.graph d I hd).cut H S then {q.virtual} else ∅ := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro e
    change q.physical e ∈ (q.graph d I hd).cut H S ↔ q.physical e ∈ _
    have hp : q.physical e ∈ (q.G.cut (q.bought H) (q.foldShore S)).image q.physical ↔
        e ∈ q.G.cut (q.bought H) (q.foldShore S) := by
      refine ⟨?_,mem_image_of_mem q.physical⟩
      rintro h
      obtain ⟨f,hf,he⟩ := mem_image.mp h
      exact q.phys_inj he ▸ hf
    rw [q.mem_physical_cut d I hd S e,mem_union,hp]
    split <;> simp [q.phys_ne_virt e]
  · intro i
    have he : i.natAdd q.G.m = q.virtual := by
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      rw [hi]
      rfl
    rw [he,mem_union]
    have hNot : q.virtual ∉ (q.G.cut (q.bought H) (q.foldShore S)).image q.physical := by
      rintro h
      obtain ⟨e,_,hEq⟩ := mem_image.mp h
      exact q.phys_ne_virt e hEq
    by_cases h : q.virtual ∈ (q.graph d I hd).cut H S <;> simp [hNot,h]

lemma cut_card (H : Finset q.Label) (S : Finset q.Id) (hv : q.virtual ∈ H) :
    ((q.graph d I hd).cut H S).card =
      (q.G.cut (q.bought H) (q.foldShore S)).card + q.G.virtualCross q.X (q.foldShore S) := by
  rw [q.cut_as_physical_or_virtual d I hd H S]
  have he : q.virtual ∈ (q.graph d I hd).cut H S ↔ q.virtual ∈ (q.graph d I hd).cut univ S := by
    rw [(q.graph d I hd).mem_cut_iff,(q.graph d I hd).mem_cut_iff]
    simp only [hv,mem_univ,true_and]
  have hDis : Disjoint ((q.G.cut (q.bought H) (q.foldShore S)).image q.physical)
      (if q.virtual ∈ (q.graph d I hd).cut H S then {q.virtual} else ∅) := by
    split
    · apply disjoint_left.mpr
      intro i hi hv
      obtain ⟨e,_,rfl⟩ := mem_image.mp hi
      exact q.phys_ne_virt e (mem_singleton.mp hv)
    · exact disjoint_empty_right _
  rw [card_union_of_disjoint hDis,card_image_of_injective _ q.phys_inj,← q.virtual_crossing (d := d) (I := I) (hd := hd) S]
  by_cases h : q.virtual ∈ (q.graph d I hd).cut univ S <;> simp [he,h]

lemma physical_delete (H : Finset q.Label) (v : q.Id) (S : Finset q.Id) (e : E q.G) :
    q.physical e ∈ deleteCut (q.graph d I hd) H v S ↔
      e ∈ q.G.cut (q.G.internal (q.bought H) (q.C \ q.member v)) (q.foldShore S) := by
  have he := q.mem_physical_cut d I hd (H := H) S e
  rw [(q.graph d I hd).mem_cut_iff,q.G.mem_cut_iff] at he
  rw [mem_deleteCut_iff,q.G.mem_cut_iff]
  simp only [internal,mem_filter,mem_sdiff]
  have hor (w : V q.G) (hw : w ∈ q.C) : q.route w ≠ v ↔ w ∉ q.member v := by
    have hx := q.route_in hw ({v} : Finset q.Id)
    rw [q.foldShore_route_single v,mem_singleton] at hx
    exact (not_congr hx).symm
  by_cases h : e ∈ q.inter
  · have hEnds : q.ends (q.physical e) = (q.route (q.G.ends e).1,q.route (q.G.ends e).2) := by
      change q.ends (q.physical e) = _
      rw [ends,physical,Fin.addCases_left,ite_eq_left h]
    have hc : e ∈ q.G.internal univ q.C := (mem_filter.mp h).1
    have h₁ := (mem_filter.mp hc).2.1
    have h₂ := (mem_filter.mp hc).2.2
    have hEnds' : (q.graph d I hd).ends (q.physical e) = _ := hEnds
    rw [hEnds] at ⊢
    rw [hEnds'] at he
    simp only [Prod.fst,Prod.snd,hor _ h₁,hor _ h₂,h₁,h₂,true_and]
    tauto
  · have hLoop : q.ends (q.physical e) = (q.zero,q.zero) := by
      change q.ends (q.physical e) = _
      rw [ends,physical,Fin.addCases_left,ite_eq_right h]
    rw [hLoop]
    simp [bought,h]

lemma virtual_delete_imp (H : Finset q.Label) (v : q.Id) (S : Finset q.Id)
    (h : q.virtual ∈ deleteCut (q.graph d I hd) H v S) :
    q.G.cut q.X (q.member v) = ∅ ∧ q.G.virtualCross q.X (q.foldShore S) = 1 := by
  obtain ⟨hH,h₁,h₂,hCut⟩ := mem_deleteCut_iff.mp h
  have hCV : q.virtual ∈ (q.graph d I hd).cut univ S := ((q.graph d I hd).mem_cut_iff _ _ _).mpr ⟨mem_univ _,hCut⟩
  have hCross := q.virtual_crossing (d := d) (I := I) (hd := hd) S
  rw [ite_eq_left hCV] at hCross
  refine ⟨?_,hCross.symm⟩
  cases hChoice : q.exits with
  | pair e f hne hXF he hf =>
    have hEnds : (q.graph d I hd).ends q.virtual = (q.route (insideEnd q.G q.C e),q.route (insideEnd q.G q.C f)) := by
      change q.ends q.virtual = _
      rw [ends,virtual,show Fin.last q.G.m = (0 : Fin 1).natAdd q.G.m from rfl,Fin.addCases_right,virtEnds,hChoice]
    rw [hEnds] at h₁ h₂
    have hr (g : E q.G) (hg : g ∈ q.G.cut univ q.C) (hV : q.route (insideEnd q.G q.C g) ≠ v) :
        insideEnd q.G q.C g ∉ q.member v := by
      have he := q.route_in (exit_ends hg).1 ({v} : Finset q.Id)
      rw [foldShore_route_single,mem_singleton] at he
      exact fun hv => hV (he.mp hv)
    have hE := hr e he h₁
    have hF := hr f hf h₂
    have hSub : q.X ⊆ q.G.cut univ q.C := by
      rw [hXF]
      exact insert_subset_iff.mpr ⟨he,singleton_subset_iff.mpr hf⟩
    rw [exit_cut_filter hSub (q.part.inside (q.member_mem v))]
    have hEq : q.X = {e,f} := hXF
    rw [hEq]
    simp [filter_insert,filter_singleton,hE,hF]
  | empty hEmpty => simp [hEmpty,cut]

theorem joins_of_quotient {H : Finset q.Label} (hH : (q.graph d I hd).feasible H) (hVirtual : q.virtual ∈ H)
    (hDelete : ∀ v ∈ q.terminalMask, ∀ S : Finset q.Id, S.Nonempty → v ∉ S →
      (∃ w, w ≠ v ∧ w ∉ S) → (deleteCut (q.graph d I hd) H v S).Nonempty) :
    q.G.joinsFrontier q.C q.X q.members (q.bought H) := by
  refine ⟨filter_subset _ _,?_,?_⟩
  · intro 𝓢 h hS
    obtain ⟨S,hSv⟩ := q.foldShore_of_image h.le
    have hN : S.Nonempty := by
      by_contra hn
      have hEmpty := not_nonempty_iff_eq_empty.mp hn
      rw [hEmpty,image_empty] at hSv
      exact not_nonempty_empty (hSv.symm ▸ hS)
    have hProper : S ≠ (univ : Finset q.Id) := fun he => h.ne (hSv.symm.trans (he ▸ q.member_image_univ))
    have hC := hH S ⟨hN,hProper⟩
    rw [q.cut_card d I hd H S hVirtual] at hC
    simpa only [foldShore,hSv] using hC
  · intro F hF hBig 𝓢 hProper hS
    obtain ⟨v,hv⟩ := q.member_exists F hF
    obtain ⟨S,hSv⟩ := q.foldShore_of_image (hProper.le.trans (erase_subset _ _))
    have hN : S.Nonempty := by
      by_contra hn
      have hEmpty := not_nonempty_iff_eq_empty.mp hn
      rw [hEmpty,image_empty] at hSv
      exact not_nonempty_empty (hSv.symm ▸ hS)
    have hNot : v ∉ S := fun h => (mem_erase.mp (hProper.le (hSv ▸ mem_image.mpr ⟨v,h,hv⟩))).1 rfl
    have hW : ∃ w, w ≠ v ∧ w ∉ S := by
      obtain ⟨W,hW,hWS⟩ := not_subset.mp hProper.not_ge
      obtain ⟨w,hw⟩ := q.member_exists W (mem_erase.mp hW).2
      exact ⟨w,fun he => (mem_erase.mp hW).1 (hw.symm.trans (he ▸ hv)),
        fun he => hWS (hSv ▸ mem_image.mpr ⟨w,he,hw⟩)⟩
    obtain ⟨i,hi⟩ := hDelete v (mem_filter.mpr ⟨mem_univ _,hv.symm ▸ hBig⟩) S hN hNot hW
    have hFold : q.foldShore S = 𝓢.biUnion id := congrArg (·.biUnion id) hSv
    refine Fin.addCases ?_ ?_ i hi
    · intro e he
      have hh := (q.physical_delete d I hd H v S e).mp he
      rw [hv,hFold] at hh
      exact Or.inl ⟨e,hh⟩
    · intro j he
      have hJ : j.natAdd q.G.m = q.virtual := by rw [show j = (0 : Fin 1) from Subsingleton.elim _ _]; rfl
      rw [hJ] at he
      have hh := q.virtual_delete_imp d I hd H v S he
      rw [hv,hFold] at hh
      exact Or.inr hh

end WeightedECSS.Frontier.QuotientData
