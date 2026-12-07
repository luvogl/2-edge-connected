module

public import Model

/-! Paths and roots in a directed forest with at most one incoming arc. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

open Relation

structure Branching (α : Type) where
  arc : α → α → Prop
  rank : α → ℕ
  rank_lt : ∀ {a b}, arc a b → rank a < rank b
  unique_parent : ∀ {a b c}, arc a c → arc b c → a = b

namespace Branching

variable {α : Type} (B : Branching α)

def root (B : Branching α) (a : α) : α := by
  classical
  exact if h : ∃ p, B.arc p a then root B h.choose else a
termination_by B.rank a
decreasing_by exact B.rank_lt h.choose_spec

lemma root_eq_of_parent {a b : α} (h : B.arc a b) : B.root b = B.root a := by
  classical
  have he : ∃ p, B.arc p b := ⟨a,h⟩
  rw [root,dite_eq_left he,B.unique_parent he.choose_spec h]

lemma root_reaches (a : α) : ReflTransGen B.arc (B.root a) a := by
  classical
  induction a using (measure B.rank).wf.induction with
  | h a ih =>
    by_cases he : ∃ p, B.arc p a
    · obtain ⟨p,hp⟩ := he
      rw [root_eq_of_parent B hp]
      exact (ih p (B.rank_lt hp)).tail hp
    · rw [root,dite_eq_right he]

lemma root_eq_of_reaches {a b : α} (h : ReflTransGen B.arc a b) : B.root a = B.root b := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (root_eq_of_parent B h).symm

lemma reaches_rank_le {a b : α} (h : ReflTransGen B.arc a b) : B.rank a ≤ B.rank b := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (B.rank_lt h).le

lemma reaches_rank_lt {a b : α} (h : ReflTransGen B.arc a b) (hne : a ≠ b) : B.rank a < B.rank b := by
  cases h with
  | refl => exact (hne rfl).elim
  | tail hpre hlast => exact (reaches_rank_le B hpre).trans_lt (B.rank_lt hlast)

lemma reaches_comparable {a b c : α} (ha : ReflTransGen B.arc a c) (hb : ReflTransGen B.arc b c) :
    ReflTransGen B.arc a b ∨ ReflTransGen B.arc b a := by
  induction ha with
  | refl => exact Or.inr hb
  | @tail p c hap hpc ih =>
    cases hb with
    | refl => exact Or.inl (.tail hap hpc)
    | @tail q _ hbq hqc =>
      have hpq := B.unique_parent hpc hqc
      exact ih (hpq.symm ▸ hbq)

lemma arc_crossing_rank {a b : α} (h : ReflTransGen B.arc a b) (k : ℕ)
    (ha : B.rank a < k) (hb : k ≤ B.rank b) :
    ∃ x y, ReflTransGen B.arc a x ∧ B.arc x y ∧ ReflTransGen B.arc y b ∧ B.rank x < k ∧ k ≤ B.rank y := by
  induction h with
  | refl => omega
  | @tail x y hax hxy ih =>
    by_cases h₁ : k ≤ B.rank x
    · obtain ⟨p,q,hp,hpq,hqx,hpl,hqh⟩ := ih h₁
      exact ⟨p,q,hp,hpq,hqx.tail hxy,hpl,hqh⟩
    · exact ⟨x,y,hax,hxy,.refl,lt_of_not_ge h₁,hb⟩

lemma subpaths_of_restricted_path {edge : α → α → Prop} (hsub : ∀ {a b}, edge a b → B.arc a b)
    {a p b : α} (h : ReflTransGen edge a b) (hap : ReflTransGen B.arc a p) (hpb : ReflTransGen B.arc p b) :
    ReflTransGen edge a p ∧ ReflTransGen edge p b := by
  induction h with
  | refl =>
    by_cases hne : a = p
    · exact hne ▸ ⟨ReflTransGen.refl,ReflTransGen.refl⟩
    · exact (not_lt_of_ge (B.reaches_rank_le hpb) (B.reaches_rank_lt hap hne)).elim
  | @tail x y hax hxy ih =>
    rcases hpb.cases_tail with hep | ⟨z,hpz,hzy⟩
    · subst p
      exact ⟨hax.tail hxy,ReflTransGen.refl⟩
    · have hzx := B.unique_parent hzy (hsub hxy)
      obtain ⟨h₁,h₂⟩ := ih (hzx ▸ hpz)
      exact ⟨h₁,h₂.tail hxy⟩

end Branching

end BoundedWeights
