module

public import Solution.ThinSets.CoverLinearProgram

/-! Precompute the vertex and edge facts used by the bag tests. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.ThinInput

@[expose] def allowedShadows (a : ThinInput) (v : V a.G) : Finset a.G.ShadowIndex :=
  univ.filter fun i => a.G.shadowActive a.T i ∧
    ∃ e ∈ a.G.shadowPath a.T i, a.G.incident v e

@[expose] def incomingShadows (a : ThinInput) (v : V a.G) : Finset a.G.ShadowIndex :=
  univ.filter fun i => ∃ e ∈ a.T, (a.G.rootEnds a.T a.r e).2 = v ∧
    (∃ P ∈ a.U, e ∈ P) ∧ e ∈ a.G.shadowPath a.T i

@[expose] def crossingShadows (a : ThinInput) (e : E a.G) : Finset a.G.ShadowIndex :=
  univ.filter fun i => e ∈ a.G.shadowPath a.T i

@[expose] def repeatedBackup (a : ThinInput) (e : E a.G) : Prop :=
  ∃ f ∈ a.T, (a.G.rootEnds a.T a.r f).2 = (a.G.rootEnds a.T a.r e).1 ∧
    ∃ P ∈ a.U, e ∈ P ∧ f ∈ P

@[expose] def homeBackupPrice (a : ThinInput) (v : V a.G) : ℚ :=
  ∑ P : a.U, if (a.G.rootEnds a.T a.r (a.G.backupFirst a.reference P)).2 = v then a.G.shadowPrice a.T P.val else 0

@[expose] def homeShadowPrice (a : ThinInput) (v : V a.G) (i : a.G.ShadowIndex) : ℚ :=
  if a.G.shadowOwner i = v then a.G.shadowPrice a.T (a.G.shadowPath a.T i) else 0

lemma allowed_iff (a : ThinInput) {b : ℕ} (v : V a.G) (s : a.G.CoverState b) :
    a.G.stateAllowed a.T a.r a.U v s ↔
      s.indices ⊆ a.allowedShadows v ∧ (s.2 = true → ¬Disjoint s.indices (a.incomingShadows v)) := by
  unfold Graph.stateAllowed
  apply and_congr
  · change _ ↔ ∀ i ∈ s.indices, i ∈ a.allowedShadows v
    simp only [allowedShadows,mem_filter,mem_univ,true_and]
    refine forall_congr' fun i => imp_congr_right fun _ => and_congr_right fun hi => ?_
    exact a.G.onPath_iff_incident a.tree.1 hi.1 v
  · apply imp_congr_right
    intro _
    rw [Finset.not_disjoint_iff]
    simp only [incomingShadows,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨e,hT,hv,hP,i,hi,hpath⟩
      exact ⟨i,hi,e,hT,hv,hP,hpath⟩
    · rintro ⟨i,hi,e,hT,hv,hP,hpath⟩
      exact ⟨e,hT,hv,hP,i,hi,hpath⟩

lemma compatible_iff (a : ThinInput) {b : ℕ} (e : E a.G) (u v : a.G.CoverState b) :
    a.G.stateCompatible a.T a.r a.U e u v ↔
      u.indices ∩ a.crossingShadows e = v.indices ∩ a.crossingShadows e ∧
      (a.repeatedBackup e → u.2 = v.2) := by
  have hInter (I : Finset a.G.ShadowIndex) : I.filter (fun i => e ∈ a.G.shadowPath a.T i) = I ∩ a.crossingShadows e := by
    ext i
    simp [crossingShadows]
  unfold Graph.stateCompatible
  rw [hInter,hInter]
  apply and_congr_right
  intro _
  exact ⟨fun h ⟨f,hT,hv,hP⟩ => h f hT hv hP,fun h f hT hv hP => h ⟨f,hT,hv,hP⟩⟩

lemma backupCharge_eq (a : ThinInput) {b : ℕ} (v : V a.G) (s : a.G.CoverState b) :
    a.G.backupCharge a.reference v s = if s.2 then a.homeBackupPrice v else 0 := by
  cases hs : s.2 <;> simp only [Graph.backupCharge,homeBackupPrice,hs,Bool.false_eq_true,false_and,
    true_and,ite_true,ite_false,sum_const_zero]

lemma shadowCharge_eq (a : ThinInput) {b : ℕ} (v : V a.G) (s : a.G.CoverState b) :
    a.G.shadowCharge a.T v s = ∑ i ∈ s.indices, a.homeShadowPrice v i := by
  unfold Graph.shadowCharge homeShadowPrice
  conv_rhs => rw [show s.indices = univ.filter (fun i => i ∈ s.indices) by simp,sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [ite_and]

end BoundedWeights.ThinInput
