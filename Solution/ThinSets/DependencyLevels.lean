module

public import Model
public import Solution.ThinSets.DependencyBranching

/-! Label each up-link by the number of colors encountered along its dependency path. -/

public section
noncomputable section
open Finset Relation
open Classical
attribute [local instance] propDecidable
set_option autoImplicit false

namespace BoundedWeights.DependencyCovers

open Graph
variable {G : Graph} {T : Edges G} {r : V G} {U W : Finset (Edges G)} (D : DependencyCovers G T r U W)

def level (D : DependencyCovers G T r U W) (Q : Edges G) : ℕ := by
  classical
  exact if h : ∃ u P, D.arc u P Q then
    level D h.choose_spec.choose + (if ∃ R, D.arc h.choose R h.choose_spec.choose then 0 else 1)
    else 0
termination_by G.rootDepth T r (D.apex Q)
decreasing_by exact h.choose_spec.choose_spec.2.2.2.1

lemma level_step (hT : G.tree T) (hU : G.reference T r U) {u P Q : Edges G} (h : D.arc u P Q) :
    D.level Q = D.level P + (if ∃ R, D.arc u R P then 0 else 1) := by
  classical
  have he : ∃ u P, D.arc u P Q := ⟨u,P,h⟩
  obtain ⟨h₁,h₂⟩ := arc_unique_parent D hT hU he.choose_spec.choose_spec h
  let next (u P : Edges G) := D.level P + (if ∃ R, D.arc u R P then 0 else 1)
  calc
    D.level Q = next he.choose he.choose_spec.choose := by rw [level,dite_eq_left he]
    _ = next u P := congrArg₂ next h₁ h₂

lemma level_le_of_reaches (hT : G.tree T) (hU : G.reference T r U) (keep : Edges G → Prop)
    {a b : Edges G} (h : ReflTransGen (D.branching hT hU keep).arc a b) : D.level a ≤ D.level b := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨_,h,_⟩ := h
    rw [level_step D hT hU h]
    omega

private lemma level_along_one_label (hT : G.tree T) (hU : G.reference T r U)
    {u P Q : Edges G} (hP : ∃ S, D.arc u S P)
    (h : ReflTransGen (D.branching hT hU (fun v => v = u)).arc P Q) :
    D.level P = D.level Q ∧ ∃ S, D.arc u S Q := by
  classical
  induction h with
  | refl => exact ⟨rfl,hP⟩
  | @tail A B hPA hab ih =>
    obtain ⟨v,hAB,rfl⟩ := hab
    refine ⟨?_,⟨A,hAB⟩⟩
    rw [level_step D hT hU hAB,ite_eq_left ih.2,add_zero]
    exact ih.1

def labelLevel (u : Edges G) : ℕ := by
  classical
  exact if h : ∃ Q P, D.arc u P Q then D.level h.choose else 0

lemma labelLevel_of_arc (hT : G.tree T) (hU : G.reference T r U) {u P Q : Edges G} (h : D.arc u P Q) :
    D.labelLevel u = D.level Q := by
  classical
  have hn : ∃ Q P, D.arc u P Q := ⟨Q,P,h⟩
  let A := hn.choose
  have hA : ∃ S, D.arc u S A := hn.choose_spec
  obtain ⟨S,hSA⟩ := hA
  rw [labelLevel,dite_eq_left hn]
  change D.level A = D.level Q
  rcases le_total (G.rootDepth T r (D.apex A)) (G.rootDepth T r (D.apex Q)) with hle | hle
  · exact (level_along_one_label D hT hU ⟨S,hSA⟩
      (cover_reaches_of_apex_le D hT hU (fun v => v = u) h.1 rfl hSA.2.2.1 h.2.2.1 hle)).1
  · exact (level_along_one_label D hT hU ⟨P,h⟩
      (cover_reaches_of_apex_le D hT hU (fun v => v = u) h.1 rfl h.2.2.1 hSA.2.2.1 hle)).1.symm

lemma exists_first_of_label (hT : G.tree T) (hU : G.reference T r U) {u P Q : Edges G} (h : D.arc u P Q) :
    ∃ P₀ ∈ D.cover u, (∀ S ∈ D.cover u, G.rootDepth T r (D.apex P₀) ≤ G.rootDepth T r (D.apex S)) ∧
      D.level P₀ + 1 = D.level Q := by
  classical
  obtain ⟨P₀,hP₀,hmin⟩ := exists_min_image (D.cover u) (fun S => G.rootDepth T r (D.apex S)) ⟨P,h.2.1⟩
  refine ⟨P₀,hP₀,hmin,?_⟩
  have hne : P₀ ≠ Q := fun he => (not_lt_of_ge (hmin P h.2.1)) (he.symm ▸ h.2.2.2.1)
  let keep (v : Edges G) := v = u
  have hreach := cover_reaches_of_apex_le D hT hU keep h.1 rfl hP₀ h.2.2.1 (hmin Q h.2.2.1)
  rcases hreach.cases_head with hEq | ⟨A,hA,hAQ⟩
  · exact (hne hEq).elim
  obtain ⟨v,hA,hv⟩ := hA
  change v = u at hv
  subst v
  have hn : ¬ ∃ S, D.arc u S P₀ := fun ⟨S,hS⟩ => (not_lt_of_ge (hmin S hS.2.1)) hS.2.2.2.1
  have hfirst : D.level P₀ + 1 = D.level A := by
    simpa only [ite_eq_right hn] using (level_step D hT hU hA).symm
  exact hfirst.trans
    (level_along_one_label D hT hU ⟨P₀,hA⟩ hAQ).1

private lemma residue_in_length {n : ℕ} (hn : 0 < n) (i : Fin n) (a : ℕ) :
    ∃ c, a < c ∧ c ≤ a+n ∧ c % n = i.val := by
  let q := a/n*n
  have hq : q + a % n = a := by
    dsimp [q]
    rw [Nat.mul_comm,add_comm]
    exact Nat.mod_add_div a n
  have hMod : (q+i.val) % n = i.val := by
    simp [q,Nat.add_mod,Nat.mod_eq_of_lt i.isLt]
  have haMod := Nat.mod_lt a hn
  have hi := i.isLt
  by_cases h : a < q+i.val
  · exact ⟨q+i.val,h,by omega,hMod⟩
  · refine ⟨q+i.val+n,by omega,by omega,?_⟩
    simpa [Nat.add_mod,Nat.mod_eq_of_lt i.isLt] using hMod

private lemma level_on_crossing (hT : G.tree T) (hU : G.reference T r U) (keep : Edges G → Prop)
    {a b : Edges G} (h : ReflTransGen (D.branching hT hU keep).arc a b) {k : ℕ}
    (ha : D.level a < k) (hb : k ≤ D.level b) :
    ∃ u, keep u ∧ D.labelLevel u = k := by
  classical
  induction h with
  | refl => omega
  | @tail P Q hpre hlast ih =>
    by_cases hP : k ≤ D.level P
    · exact ih hP
    obtain ⟨u,hArc,hk⟩ := hlast
    have hr := level_step D hT hU hArc
    have hEq : D.level Q = k := by
      split_ifs at hr <;> omega
    exact ⟨u,hk,(labelLevel_of_arc D hT hU hArc).trans hEq⟩

theorem kept_level_gap (hT : G.tree T) (hU : G.reference T r U) {n : ℕ} (hn : 0 < n) (i : Fin n)
    {a b : Edges G}
    (h : ReflTransGen (D.branching hT hU (fun u => D.labelLevel u % n ≠ i.val)).arc a b) :
    D.level b - D.level a < n := by
  by_contra hn'
  obtain ⟨c,h₁,h₂,h₃⟩ := residue_in_length hn i (D.level a)
  have hle : c ≤ D.level b := by omega
  obtain ⟨u,hkeep,hu⟩ := level_on_crossing D hT hU _ h h₁ hle
  exact hkeep (hu.symm ▸ h₃)

end BoundedWeights.DependencyCovers
