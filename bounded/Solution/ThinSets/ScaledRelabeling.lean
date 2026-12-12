module

public import Solution.Graph.ScaledRelabeling
import Solution.ThinSets.Ratio
import Mathlib.Tactic.FieldSimp

/-! Relabel thin rows and scale all their prices by the common factor. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights.ScaledRelabeling

open Graph
variable {G N : Graph} (f : ScaledRelabeling G N)

@[expose] def edgeSetEquiv : Edges G ≃ Edges N where
  toFun := f.edgeSet
  invFun := fun A => A.map f.edges.symm.toEmbedding
  left_inv A := by
    ext e
    simp only [edgeSet,mem_map_equiv,Equiv.symm_symm,Equiv.symm_apply_apply]
  right_inv B := by
    ext e
    simp only [edgeSet,mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]

@[expose] def family (U : Finset (Edges G)) : Finset (Edges N) := U.map f.edgeSetEquiv.toEmbedding

lemma family_mem (U : Finset (Edges G)) (P : Edges G) : f.edgeSet P ∈ f.family U ↔ P ∈ U := by
  have he : f.edgeSetEquiv P = f.edgeSet P := rfl
  rw [← he,family,mem_map_equiv,Equiv.symm_apply_apply]

lemma family_surjective : Function.Surjective f.family := by
  intro U
  refine ⟨U.map f.edgeSetEquiv.symm.toEmbedding,?_⟩
  ext P
  simp only [family,mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]

lemma edgeSet_surjective : Function.Surjective f.edgeSet := f.edgeSetEquiv.surjective

lemma family_union (U : Finset (Edges G)) : (f.family U).biUnion id = f.edgeSet (U.biUnion id) := by
  ext e
  obtain ⟨j,rfl⟩ := f.edges.surjective e
  simp only [f.edgeSet_mem,mem_biUnion,id_eq]
  constructor
  · rintro ⟨P,hP,hj⟩
    obtain ⟨Q,rfl⟩ := f.edgeSet_surjective P
    exact ⟨Q,(f.family_mem U Q).mp hP,(f.edgeSet_mem Q j).mp hj⟩
  · rintro ⟨P,hP,hj⟩
    exact ⟨f.edgeSet P,(f.family_mem U P).mpr hP,(f.edgeSet_mem P j).mpr hj⟩

lemma provider_map (T P : Edges G) : N.providers (f.edgeSet T) (f.edgeSet P) = f.edgeSet (G.providers T P) := by
  ext e
  obtain ⟨j,rfl⟩ := f.edges.surjective e
  simp only [Graph.providers,mem_filter,mem_sdiff,← f.links_map,f.edgeSet_mem,f.route_map,f.edgeSet_subset]

lemma shadowPrice_map (T P : Edges G) :
    N.shadowPrice (f.edgeSet T) (f.edgeSet P) = f.scale * G.shadowPrice T P := by
  have hEq : (N.providers (f.edgeSet T) (f.edgeSet P)).Nonempty ↔ (G.providers T P).Nonempty := by
    rw [f.provider_map]
    exact map_nonempty
  by_cases hp : (G.providers T P).Nonempty
  · let A := G.providers T P
    obtain ⟨e,he,heq⟩ := G.shadowPrice_attained hp
    have hMin (j : E G) (hj : j ∈ A) : G.c e ≤ G.c j := by
      rw [heq,Graph.shadowPrice,dite_eq_left hp]
      exact min'_le _ _ (mem_image_of_mem _ hj)
    have hf : f.edges e ∈ N.providers (f.edgeSet T) (f.edgeSet P) := by
      rw [f.provider_map,f.edgeSet_mem]
      exact he
    calc
      _ = N.c (f.edges e) := N.shadowPrice_of_cheapest hf fun j hj => by
        obtain ⟨i,rfl⟩ := f.edges.surjective j
        rw [f.provider_map,f.edgeSet_mem] at hj
        rw [f.prices,f.prices]
        exact mul_le_mul_of_nonneg_left (hMin i hj) f.scale_pos.le
      _ = _ := by rw [f.prices,heq]
  · simp only [Graph.shadowPrice,dite_eq_right hp,dite_eq_right (fun hn => hp (hEq.mp hn)),mul_zero]

lemma familyPrice_map (T : Edges G) (U : Finset (Edges G)) :
    N.familyPrice (f.edgeSet T) (f.family U) = f.scale * G.familyPrice T U := by
  simp only [Graph.familyPrice,family,sum_map,Equiv.toEmbedding_apply,mul_sum]
  exact sum_congr rfl fun P _ => f.shadowPrice_map T P

lemma shadow_map (T P : Edges G) :
    N.shadow (f.edgeSet T) (f.edgeSet P) ↔ G.shadow T P := by
  unfold Graph.shadow
  rw [f.provider_map]
  constructor
  · rintro ⟨hp,⟨u,v,he⟩,hn⟩
    obtain ⟨u,rfl⟩ := f.vertices.surjective u
    obtain ⟨v,rfl⟩ := f.vertices.surjective v
    rw [f.path_map] at he
    exact ⟨map_nonempty.mp hp,⟨u,v,f.edgeSet_injective he⟩,map_nonempty.mp hn⟩
  · rintro ⟨hp,⟨u,v,he⟩,hn⟩
    exact ⟨map_nonempty.mpr hp,⟨f.vertices u,f.vertices v,by rw [f.path_map,he]⟩,map_nonempty.mpr hn⟩

lemma reference_map (T : Edges G) (r : V G) (U : Finset (Edges G)) :
    N.reference (f.edgeSet T) (f.vertices r) (f.family U) ↔ G.reference T r U := by
  constructor
  · intro h
    refine ⟨map_nonempty.mp h.1,?_,?_⟩
    · intro P hp
      obtain ⟨hP,u,v,he,hsub⟩ := h.2.1 (f.edgeSet P) ((f.family_mem U P).mpr hp)
      obtain ⟨u,rfl⟩ := f.vertices.surjective u
      obtain ⟨v,rfl⟩ := f.vertices.surjective v
      rw [f.path_map] at he hsub
      exact ⟨(f.shadow_map T P).mp hP,⟨u,v,f.edgeSet_injective he,(f.edgeSet_subset _ _).mp hsub⟩⟩
    · intro P hp Q hq hne
      exact (disjoint_map _).mp (h.2.2 _ ((f.family_mem U P).mpr hp) _ ((f.family_mem U Q).mpr hq)
        (fun he => hne (f.edgeSet_injective he)))
  · intro h
    refine ⟨map_nonempty.mpr h.1,?_,?_⟩
    · intro P hp
      obtain ⟨P,rfl⟩ := f.edgeSet_surjective P
      obtain ⟨hP,u,v,he,hsub⟩ := h.2.1 P ((f.family_mem U P).mp hp)
      refine ⟨(f.shadow_map T P).mpr hP,⟨f.vertices u,f.vertices v,?_,?_⟩⟩
      · rw [f.path_map,he]
      · rw [f.path_map]
        exact (f.edgeSet_subset _ _).mpr hsub
    · intro P hp Q hq hne
      obtain ⟨P,rfl⟩ := f.edgeSet_surjective P
      obtain ⟨Q,rfl⟩ := f.edgeSet_surjective Q
      exact (disjoint_map _).mpr (h.2.2 _ ((f.family_mem U P).mp hp) _ ((f.family_mem U Q).mp hq)
        (fun he => hne (congrArg f.edgeSet he)))

private lemma onPath_map (T P : Edges G) (v : V G) :
    N.onPath (f.edgeSet T) (f.edgeSet P) (f.vertices v) ↔ G.onPath T P v := by
  have hEnd (e : E G) : ((N.ends (f.edges e)).1 = f.vertices v ∨ (N.ends (f.edges e)).2 = f.vertices v) ↔
      (G.ends e).1 = v ∨ (G.ends e).2 = v := by
    rcases f.endpoints e with he | he
    · simp only [he,f.vertices.injective.eq_iff]
    · simp only [he,f.vertices.injective.eq_iff,or_comm]
  constructor
  · rintro ⟨hn,u,w,he,hv⟩
    obtain ⟨u,rfl⟩ := f.vertices.surjective u
    obtain ⟨w,rfl⟩ := f.vertices.surjective w
    rw [f.path_map] at he
    refine ⟨map_nonempty.mp hn,u,w,f.edgeSet_injective he,?_⟩
    rcases hv with hv | hv | ⟨e,he,h⟩
    · exact Or.inl (f.vertices.injective hv)
    · exact Or.inr (Or.inl (f.vertices.injective hv))
    · obtain ⟨e,rfl⟩ := f.edges.surjective e
      exact Or.inr (Or.inr ⟨e,(f.edgeSet_mem P e).mp he,(hEnd e).mp h⟩)
  · rintro ⟨hn,u,w,he,hv⟩
    refine ⟨map_nonempty.mpr hn,f.vertices u,f.vertices w,by rw [f.path_map,he],?_⟩
    rcases hv with rfl | rfl | ⟨e,he,h⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨f.edges e,(f.edgeSet_mem P e).mpr he,(hEnd e).mpr h⟩)

lemma thin_map (T : Edges G) (b : ℕ) (C : Finset (Edges G)) :
    N.thin (f.edgeSet T) b (f.family C) ↔ G.thin T b C := by
  classical
  have hcount (v : V G) : ((f.family C).filter fun P => N.onPath (f.edgeSet T) P (f.vertices v)).card =
      (C.filter fun P => G.onPath T P v).card := by
    have hEq : ((f.family C).filter fun P => N.onPath (f.edgeSet T) P (f.vertices v)) =
        f.family (C.filter fun P => G.onPath T P v) := by
      ext P
      obtain ⟨P,rfl⟩ := f.edgeSet_surjective P
      simp only [mem_filter,f.family_mem,f.onPath_map]
    rw [hEq,family,card_map]
  constructor
  · intro h
    exact ⟨fun P hp => (f.shadow_map T P).mp (h.1 _ ((f.family_mem C P).mpr hp)),
      fun v => hcount v ▸ h.2 (f.vertices v)⟩
  · intro h
    constructor
    · intro P hp
      obtain ⟨P,rfl⟩ := f.edgeSet_surjective P
      exact (f.shadow_map T P).mpr (h.1 _ ((f.family_mem C P).mp hp))
    · intro v
      obtain ⟨v,rfl⟩ := f.vertices.surjective v
      exact (hcount v).symm ▸ h.2 v

lemma drop_map (U C : Finset (Edges G)) :
    N.drop (f.family U) (f.family C) = f.family (G.drop U C) := by
  ext P
  obtain ⟨P,rfl⟩ := f.edgeSet_surjective P
  simp only [Graph.drop,mem_filter,f.family_mem,f.family_union,f.edgeSet_subset]

lemma eligible_map (T : Edges G) (b : ℕ) (U C : Finset (Edges G)) :
    N.eligible (f.edgeSet T) b (f.family U) (f.family C) ↔ G.eligible T b U C := by
  unfold Graph.eligible
  rw [f.thin_map,f.drop_map,f.familyPrice_map,mul_pos_iff_of_pos_left f.scale_pos]

lemma ratio_map (T : Edges G) (U C : Finset (Edges G)) :
    N.ratio (f.edgeSet T) (f.family U) (f.family C) = G.ratio T U C := by
  rw [Graph.ratio,Graph.ratio,f.drop_map,f.familyPrice_map,f.familyPrice_map,mul_div_mul_left _ _ f.scale_pos.ne']

lemma h_map (T : Edges G) (b : ℕ) (r : V G) (U : Finset (Edges G)) (hb : 1 ≤ b) (hU : G.reference T r U) :
    N.h (f.edgeSet T) b (f.family U) = G.h T b U := by
  obtain ⟨C,hC,hEq,_,_⟩ := G.h_attained hU hb
  obtain ⟨D,hD,hEq',_,_⟩ := N.h_attained ((f.reference_map T r U).mpr hU) hb
  obtain ⟨D,rfl⟩ := f.family_surjective D
  have h1 := N.h_le_ratio ((f.eligible_map T b U C).mpr hC)
  have h2 := G.h_le_ratio ((f.eligible_map T b U D).mp hD)
  rw [f.ratio_map,hEq] at h1
  rw [f.ratio_map] at hEq'
  exact le_antisymm h1 (h2.trans_eq hEq')

theorem thinFeasible_map (K : ℚ) (hK : 1 ≤ K) (x : Point G) (hx : G.thinFeasible K x) : N.thinFeasible K (f.point x) := by
  intro T hT r U hU
  obtain ⟨T,rfl⟩ := f.edgeSet_surjective T
  obtain ⟨r,rfl⟩ := f.vertices.surjective r
  obtain ⟨U,rfl⟩ := f.family_surjective U
  have hu := (f.reference_map T r U).mp hU
  have h := hx T ((f.treeFor_map T).mp hT) r U hu
  unfold Graph.thinRow at h ⊢
  rw [← f.links_map,← show f.edgeSet (G.links \ T) = f.edgeSet G.links \ f.edgeSet T from map_sdiff _ _,
    f.spend_map,f.familyPrice_map,f.h_map T _ r U (thinness_pos hK) hu]
  have hScale : 0 ≤ (f.scale : ℝ) := by exact_mod_cast f.scale_pos.le
  push_cast at h ⊢
  calc
    _ = (f.scale : ℝ) * ((1-(eta K : ℝ))*G.familyPrice T U*G.h T (thinness K) U) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hScale

end BoundedWeights.ScaledRelabeling
