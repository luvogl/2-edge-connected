module

public import Solution.ThinSets.CoverTreeConstruction
public import Solution.Optimization.TreeMarginalOptimizer
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Charge each selected shadow at its first endpoint and each selected up-link at its first edge. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def shadowOwner (i : ShadowIndex G) : V G := (finProdFinEquiv.symm i).1

lemma shadowOwner_onPath {T : Edges G} {i : ShadowIndex G} (hi : G.shadowActive T i) :
    G.onPath T (G.shadowPath T i) (G.shadowOwner i) :=
  ⟨hi.1.1, (finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2, rfl, Or.inl rfl⟩

@[expose] def backupFirst {T : Edges G} {r : V G} {U : Finset (Edges G)}
    (hU : G.reference T r U) (P : U) : E G :=
  P.val.min' (hU.2.1 P.val P.property).1.1

lemma backupFirst_mem {T : Edges G} {r : V G} {U : Finset (Edges G)}
    (hU : G.reference T r U) (P : U) : G.backupFirst hU P ∈ P.val := min'_mem _ _

@[expose] def shadowCharge (T : Edges G) {b : ℕ} (v : V G) (s : CoverState G b) : ℚ :=
  ∑ i : ShadowIndex G, if i ∈ s.indices ∧ G.shadowOwner i = v then G.shadowPrice T (G.shadowPath T i) else 0

@[expose] def backupCharge {T : Edges G} {r : V G} {U : Finset (Edges G)} {b : ℕ}
    (hU : G.reference T r U) (v : V G) (s : CoverState G b) : ℚ :=
  ∑ P : U, if s.2 = true ∧ (G.rootEnds T r (G.backupFirst hU P)).2 = v then G.shadowPrice T P.val else 0

@[expose] def coverCost {T : Edges G} {r : V G} {U : Finset (Edges G)} {b : ℕ}
    (hU : G.reference T r U) (q : ℚ) : TreeConstraints.Coord (V := V G) (E := T) (S := CoverState G b) → ℚ
  | .inl (v,s) => q * G.backupCharge hU v s - G.shadowCharge T v s
  | .inr _ => 0

private lemma sum_at_owner {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    (owner : I → V) (p : I → V → Prop) [∀ i v, Decidable (p i v)] (w : I → ℚ) :
    (∑ v, ∑ i, if p i v ∧ owner i = v then w i else 0) =
      ∑ i, if p i (owner i) then w i else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (owner i)]
  · simp
  · intro v _ hv
    exact ite_eq_right (fun h => hv h.2.symm)
  · simp

lemma shadowCharge_total {T : Edges G} {r : V G} {U : Finset (Edges G)} {b : ℕ}
    (hT : G.tree T) (hU : G.reference T r U) {a : V G → CoverState G b}
    (ha : (G.coverTree T hT r U b).assignment a) :
    (∑ v, G.shadowCharge T v (a v)) = G.familyPrice T (G.stateLabels T r a).shadows := by
  let A := G.stateLabels T r a
  let I := (univ : Finset (V G)).biUnion (fun v => (a v).indices)
  have hActive (i : ShadowIndex G) (hi : i ∈ I) : G.shadowActive T i := by
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hi
    exact ((ha.1 v).1 i hv).1
  have hIndex (i : ShadowIndex G) : i ∈ (a (G.shadowOwner i)).indices ↔ i ∈ I := by
    refine ⟨fun hi => mem_biUnion.mpr ⟨_,mem_univ _,hi⟩,fun hi => ?_⟩
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hi
    have hSh : G.shadowPath T i ∈ A.shadows := mem_biUnion.mpr
      ⟨v,mem_univ _,mem_image_of_mem _ hv⟩
    have hValid := G.stateLabels_valid hT hU ha
    have hBag := (CoverLabels.mem_bag_iff hValid hT _ _).mpr ⟨hSh,G.shadowOwner_onPath (hActive i hi)⟩
    obtain ⟨j,hj,he⟩ := mem_image.mp (show G.shadowPath T i ∈ (a (G.shadowOwner i)).indices.image _ from hBag)
    have hEq := G.shadowActive_injective T ((ha.1 _).1 j hj).1 (hActive i hi) he
    exact hEq ▸ hj
  have hEq : I.image (G.shadowPath T) = A.shadows := by
    ext P
    change P ∈ I.image (G.shadowPath T) ↔ P ∈ univ.biUnion (fun v => (a v).indices.image (G.shadowPath T))
    simp only [I,mem_image,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨i,⟨v,hv⟩,rfl⟩
      exact ⟨v,i,hv,rfl⟩
    · rintro ⟨v,i,hi,rfl⟩
      exact ⟨i,⟨v,hi⟩,rfl⟩
  have hInj : (↑I : Set (ShadowIndex G)).InjOn (G.shadowPath T) := fun i hi j hj he =>
    G.shadowActive_injective T (hActive i hi) (hActive j hj) he
  change (∑ v, G.shadowCharge T v (a v)) = G.familyPrice T A.shadows
  simp only [shadowCharge,familyPrice,← hEq,sum_image hInj]
  refine (sum_at_owner (G.shadowOwner) (fun i v => i ∈ (a v).indices)
    (fun i => G.shadowPrice T (G.shadowPath T i))).trans ?_
  rw [show I = univ.filter (fun i => i ∈ I) by simp, sum_filter]
  exact sum_congr rfl fun i _ => by simp only [hIndex]

lemma backupCharge_total {T : Edges G} {r : V G} {U : Finset (Edges G)} {b : ℕ}
    (hT : G.tree T) (hU : G.reference T r U) {a : V G → CoverState G b}
    (ha : (G.coverTree T hT r U b).assignment a) :
    (∑ v, G.backupCharge hU v (a v)) = G.familyPrice T ((G.stateLabels T r a).backups U) := by
  let A := G.stateLabels T r a
  let own (P : U) := (G.rootEnds T r (G.backupFirst hU P)).2
  have hMark (P : U) : (a (own P)).2 = true ↔ P.val ∈ A.backups U := by
    refine ⟨fun h => mem_filter.mpr ⟨P.property,G.backupFirst hU P,G.backupFirst_mem hU P,h⟩,?_⟩
    rintro h
    obtain ⟨_,e,he,hm⟩ := mem_filter.mp h
    exact CoverLabels.backup_mark (G.stateLabels_valid hT hU ha) hT
      (hU.2.1 P.val P.property).1 P.property he (G.backupFirst_mem hU P) hm
  change (∑ v, ∑ P : U, if (a v).2 = true ∧ own P = v then G.shadowPrice T P.val else 0) = G.familyPrice T (A.backups U)
  refine (sum_at_owner own (fun _ v => (a v).2 = true) (fun P => G.shadowPrice T P.val)).trans ?_
  simp only [hMark,familyPrice,CoverLabels.backups,sum_filter]
  rw [← sum_attach U]
  apply sum_congr rfl
  intro P _
  simp only [mem_filter,P.property,true_and]

lemma coverCost_total {T : Edges G} {r : V G} {U : Finset (Edges G)} {b : ℕ}
    (hT : G.tree T) (hU : G.reference T r U) (q : ℚ) {a : V G → CoverState G b}
    (ha : (G.coverTree T hT r U b).assignment a) :
    (∑ c, G.coverCost hU q c * (G.coverTree T hT r U b).atom a c) =
      -G.coverValue T q (G.stateLabels T r a).shadows ((G.stateLabels T r a).backups U) := by
  simp only [Fintype.sum_sum_type,show ∀ c : T × CoverState G b × CoverState G b,
    G.coverCost hU q (.inr c) = 0 from fun c => by rcases c with ⟨_,_,_⟩; rfl,
    zero_mul,sum_const_zero,add_zero]
  rw [Fintype.sum_prod_type]
  simp only [coverCost,TreeConstraints.atom,mul_ite,mul_one,mul_zero]
  have hSum (v : V G) : (∑ s : CoverState G b,
      if s = a v then q * G.backupCharge hU v s - G.shadowCharge T v s else 0) =
        q * G.backupCharge hU v (a v) - G.shadowCharge T v (a v) := by
    rw [sum_eq_single (a v) (fun s _ h => ite_eq_right h) (by simp),ite_eq_left rfl]
  simp only [hSum,sum_sub_distrib,← mul_sum,G.shadowCharge_total hT hU ha,G.backupCharge_total hT hU ha,
    coverValue,neg_sub]

end WeightedECSS.Graph
