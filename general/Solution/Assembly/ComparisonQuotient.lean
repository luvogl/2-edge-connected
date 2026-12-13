module

public import Solution.Assembly.ComparisonFrontier
public import Solution.Frontier.CanonicalQuotient
import Solution.Frontier.QuotientCuts
import Solution.Frontier.AttachmentNetwork
import Mathlib.Tactic

/-! Contract an integral comparison along a frontier. The virtual edge
keeps every quotient cut of size at least two, and degree two permits
deleting a proper nonsingleton stop. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph Frontier

lemma degree_two_delete (G : Graph) {H : Edges G} (hH : G.feasible H)
    {v : V G} (hV : (G.cut H {v}).card ≤ 2) {S : Shore G}
    (hS : S.Nonempty) (hV' : v ∉ S) (hW : ∃ w, w ≠ v ∧ w ∉ S) :
    (deleteCut G H v S).Nonempty := by
  let T := (univ : Shore G) \ (insert v S)
  have hTN : T.Nonempty := by
    obtain ⟨w,hw,hws⟩ := hW
    exact ⟨w,by simp [T,hw,hws]⟩
  have hTP : G.proper T := ⟨hTN,fun h => by have : v ∈ T := h.symm ▸ mem_univ v; simp [T] at this⟩
  have hSP : G.proper S := ⟨hS,fun h => hV' (h.symm ▸ mem_univ v)⟩
  by_contra hn
  have hn' (e : E G) (he : e ∈ G.cut H S) : (G.ends e).1 = v ∨ (G.ends e).2 = v := by
    by_contra h
    have hp := not_or.mp h
    have hC := (G.mem_cut_iff _ _ _).mp he
    exact hn ⟨e,mem_deleteCut_iff.mpr ⟨hC.1,hp.1,hp.2,hC.2⟩⟩
  have hT (e : E G) (he : e ∈ G.cut H T) : (G.ends e).1 = v ∨ (G.ends e).2 = v := by
    by_contra h
    have hp := not_or.mp h
    have he' : e ∈ G.cut H S := by
      have hh := (G.mem_cut_iff _ _ _).mp he
      simp only [T,mem_sdiff,mem_univ,true_and,mem_insert,hp.1,hp.2,false_or] at hh
      exact (G.mem_cut_iff _ _ _).mpr ⟨hh.1,by tauto⟩
    exact h (hn' _ he')
  have hSV : G.cut H S ⊆ G.cut H {v} := by
    intro e he
    have hh := (G.mem_cut_iff _ _ _).mp he
    have hm := hn' e he
    refine (G.mem_cut_iff _ _ _).mpr ⟨hh.1,?_⟩
    simp only [mem_singleton]
    intro heq
    have he' : (G.ends e).1 = v ∧ (G.ends e).2 = v :=
      hm.elim (fun h => ⟨h,heq.mp h⟩) (fun h => ⟨heq.mpr h,h⟩)
    exact hh.2 (by simp [he'.1,he'.2])
  have hTV : G.cut H T ⊆ G.cut H {v} := by
    intro e he
    have hh := (G.mem_cut_iff _ _ _).mp he
    have hm := hT e he
    refine (G.mem_cut_iff _ _ _).mpr ⟨hh.1,?_⟩
    simp only [mem_singleton]
    intro heq
    have he' : (G.ends e).1 = v ∧ (G.ends e).2 = v :=
      hm.elim (fun h => ⟨h,heq.mp h⟩) (fun h => ⟨heq.mpr h,h⟩)
    exact hh.2 (by simp [he'.1,he'.2])
  have hd : Disjoint (G.cut H S) (G.cut H T) := by
    apply disjoint_left.mpr
    intro e he hf
    have hs := (G.mem_cut_iff _ _ _).mp he
    have ht := (G.mem_cut_iff _ _ _).mp hf
    rcases hn' e he with heq | heq
    · simp only [heq,hV',false_iff] at hs
      have hb : (G.ends e).2 ∈ S := Decidable.not_not.mp hs.2
      have hN₁ : v ∉ T := by simp [T]
      have hN₂ : (G.ends e).2 ∉ T := by simp [T,hb]
      exact ht.2 (by simp [heq,hN₁,hN₂])
    · simp only [heq,hV',iff_false] at hs
      have hb : (G.ends e).1 ∈ S := Decidable.not_not.mp hs.2
      have hN₁ : v ∉ T := by simp [T]
      have hN₂ : (G.ends e).1 ∉ T := by simp [T,hb]
      exact ht.2 (by simp [heq,hN₁,hN₂])
  have hCard := card_le_card (union_subset hSV hTV)
  rw [card_union_of_disjoint hd] at hCard
  have h₁ := hH S hSP
  have h₂ := hH T hTP
  omega

namespace FrontierInputQuotient

variable (a : FrontierInput) (F : Finset (Shore a.G)) (O : Edges a.G)
variable (p : Partition a.C F) (hTwo : 2 ≤ F.card)

@[reducible, expose] def model : QuotientData := a.canonicalQuotient F p hTwo

@[expose] def labels : Finset (model a F p hTwo).Label :=
  insert (model a F p hTwo).virtual
    ((O ∩ (model a F p hTwo).inter).image (model a F p hTwo).physical)

lemma bought : (model a F p hTwo).bought (labels a F O p hTwo) = O ∩ a.G.interCluster a.C F := by
  let q := model a F p hTwo
  ext e
  change e ∈ q.bought (labels a F O p hTwo) ↔ e ∈ O ∩ q.inter
  rw [QuotientData.bought,mem_filter]
  change e ∈ q.inter ∧ q.physical e ∈ insert q.virtual ((O ∩ q.inter).image q.physical) ↔ _
  rw [mem_insert,or_iff_right (q.phys_ne_virt e)]
  refine ⟨?_,?_⟩
  · rintro ⟨he,h⟩
    obtain ⟨j,hj,hEq⟩ := mem_image.mp h
    exact q.phys_inj hEq ▸ hj
  · intro hm
    exact ⟨(mem_inter.mp hm).2,mem_image_of_mem _ hm⟩

lemma bought_cut (S : Finset (model a F p hTwo).Id) :
    let q := model a F p hTwo
    a.G.cut (q.bought (labels a F O p hTwo)) (q.foldShore S) =
      a.G.cut (a.G.internal O a.C) (q.foldShore S) := by
  let q := model a F p hTwo
  change a.G.cut (q.bought _) (q.foldShore S) = _
  rw [bought]
  ext e
  refine ⟨?_,?_⟩
  · intro hm
    obtain ⟨he,hc⟩ := (a.G.mem_cut_iff _ _ _).mp hm
    obtain ⟨hO,hI⟩ := mem_inter.mp he
    have h := (mem_filter.mp hI).1
    exact (a.G.mem_cut_iff _ _ _).mpr ⟨mem_filter.mpr ⟨hO,(mem_filter.mp h).2⟩,hc⟩
  · intro hm
    obtain ⟨he,hc⟩ := (a.G.mem_cut_iff _ _ _).mp hm
    obtain ⟨hO,h1,h2⟩ := mem_filter.mp he
    have hNot : ¬ ∃ U ∈ F, e ∈ a.G.internal univ U := by
      rintro ⟨U,hU,hE⟩
      obtain ⟨i,hi⟩ := q.member_exists U hU
      have h := (mem_filter.mp hE).2
      have hRoute₁ := (q.route_in h1 {i}).mp (q.foldShore_route_single i ▸ hi.symm ▸ h.1)
      have hRoute₂ := (q.route_in h2 {i}).mp (q.foldShore_route_single i ▸ hi.symm ▸ h.2)
      have hRoute := (mem_singleton.mp hRoute₁).trans (mem_singleton.mp hRoute₂).symm
      exact hc ((q.route_in h1 S).trans (hRoute ▸ (q.route_in h2 S).symm))
    have hI := (p.inter_iff_no_containing (mem_filter.mpr ⟨mem_univ _,h1,h2⟩)).mpr hNot
    exact (a.G.mem_cut_iff _ _ _).mpr ⟨mem_inter.mpr ⟨hO,hI⟩,hc⟩

include p hTwo in
lemma joins (hO : a.G.feasible O) (hX : a.X = a.G.cut O a.C)
    (hF : ∀ D ∈ F, 1 < D.card → (a.G.cut O D).card = 2) :
    a.G.joinsFrontier a.C a.X F (O ∩ a.G.interCluster a.C F) := by
  let q := model a F p hTwo
  let H := labels a F O p hTwo
  let G' := q.graph a.d ∅ a.hD
  have hv : q.virtual ∈ H := mem_insert_self _ _
  have hC : a.C = univ ∨ (a.G.cut O a.C).card = 2 := by
    by_cases h : a.C = univ
    · exact Or.inl h
    · exact Or.inr (hX ▸ ((ite_eq_right h).mp a.stateIndex.2.2).2.2)
  have hInside := inside_state hO hC
  have hJ : G'.feasible H := by
    intro S hS
    have hUne : q.foldShore S ⊂ a.C := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨q.foldShore_subset S,?_⟩
      intro he
      obtain ⟨v,hv⟩ := q.foldShore_nonempty (show (univ \ S).Nonempty from sdiff_nonempty.mpr
        (fun hh => hS.2 (eq_univ_of_forall (fun i => hh (mem_univ i)))))
      rw [q.foldShore_opposite,he,sdiff_self] at hv
      exact notMem_empty _ hv
    have hh := (hInside.2 _ hUne (q.foldShore_nonempty hS.1)).2
    rw [q.cut_card a.d ∅ a.hD H S hv,bought_cut a F O p hTwo S]
    change 2 ≤ (a.G.cut (a.G.internal O a.C) (q.foldShore S)).card + a.G.virtualCross a.X (q.foldShore S)
    rwa [hX]
  have hDegree (v : q.Id) (hV : v ∈ q.terminalMask) : (G'.cut H {v}).card ≤ 2 := by
    have hD := hF _ (q.member_mem v) (mem_filter.mp hV).2
    have hSplit := cut_split_card (O := O) (p.inside (q.member_mem v))
    rw [q.cut_card a.d ∅ a.hD H {v} hv,bought_cut a F O p hTwo {v},q.foldShore_route_single]
    change (a.G.cut (a.G.internal O a.C) (q.member v)).card + a.G.virtualCross a.X (q.member v) ≤ 2
    rw [hX]
    rw [hD] at hSplit
    unfold virtualCross
    split <;> omega
  have h := q.joins_of_quotient a.d ∅ a.hD hJ hv
    (fun v hV S hS hV' hW => degree_two_delete G' hJ (hDegree v hV) hS hV' hW)
  rwa [bought a F O p hTwo] at h

end FrontierInputQuotient
end WeightedECSS.Assembly
