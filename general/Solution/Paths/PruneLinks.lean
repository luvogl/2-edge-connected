module

public import Solution.Paths.PruneConditions
import Mathlib.Tactic

/-! Delete irregular links in the quotient first. Regular deletions then
preserve all physical cuts covered by earlier regular links. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def pathPrunable (P Y : Edges G) (regular : Bool) (e : E G) : Prop :=
  (G.localTerminals P e ↔ regular = true) ∧
    if regular then G.protectedLabel (P ∪ Y.erase e) e else G.quotientProtected P (Y.erase e) e

@[expose] def prunePathLink (P : Edges G) (regular : Bool) (Y : Edges G) (e : E G) : Edges G :=
  if G.pathPrunable P Y regular e then Y.erase e else Y

@[expose] def retainedPathLinks (P X : Edges G) : Edges G :=
  let labels := List.finRange G.m
  labels.foldl (G.prunePathLink P true) (labels.foldl (G.prunePathLink P false) X)

theorem pathPrunable_mono {P Y Y' : Edges G} {regular : Bool} {e : E G} (h : Y ⊆ Y')
    (he : G.pathPrunable P Y regular e) : G.pathPrunable P Y' regular e := by
  have h' := erase_subset_erase e h
  cases regular
  · exact ⟨he.1,G.quotientProtected_mono h' he.2⟩
  · exact ⟨he.1,G.robust_mono (union_subset_union Subset.rfl h') he.2⟩

theorem prunePathLink_subset (P Y : Edges G) (regular : Bool) (e : E G) :
    G.prunePathLink P regular Y e ⊆ Y := by
  unfold prunePathLink
  split
  · exact erase_subset _ _
  · exact Subset.rfl

theorem prunePathPass_subset (P Y : Edges G) (regular : Bool) (labels : List (E G)) :
    labels.foldl (G.prunePathLink P regular) Y ⊆ Y := by
  induction labels generalizing Y with
  | nil => exact Subset.rfl
  | cons e labels ih => exact (ih _).trans (G.prunePathLink_subset _ _ _ _)

theorem prunePathPass_blocks {P Y : Edges G} (regular : Bool) (labels : List (E G)) {e : E G}
    (he : e ∈ labels) (hkeep : e ∈ labels.foldl (G.prunePathLink P regular) Y) :
    ¬ G.pathPrunable P (labels.foldl (G.prunePathLink P regular) Y) regular e := by
  induction labels generalizing Y with
  | nil => exact (List.not_mem_nil he).elim
  | cons y labels ih =>
    rcases List.mem_cons.mp he with he | he
    · subst y
      have hy : e ∈ G.prunePathLink P regular Y e := G.prunePathPass_subset _ _ _ _ hkeep
      intro h
      have hn := G.pathPrunable_mono (G.prunePathPass_subset P Y regular (e :: labels)) h
      rw [prunePathLink,ite_eq_left hn] at hy
      exact notMem_erase e _ hy
    · exact ih he hkeep

private theorem irreg_pass_keeps_regular (P Y : Edges G) (labels : List (E G))
    {e : E G} (he : e ∈ Y) (hreg : G.localTerminals P e) :
    e ∈ labels.foldl (G.prunePathLink P false) Y := by
  induction labels generalizing Y with
  | nil => exact he
  | cons y ys ih =>
    apply ih
    unfold prunePathLink
    split
    · rename_i h
      refine mem_erase.mpr ⟨fun hne => ?_,he⟩
      subst y
      exact Bool.false_ne_true (h.1.mp hreg)
    · exact he

theorem retainedPathLinks_spec (P X : Edges G) (hx : G.betweenChildren P X) :
    G.retainedPathLinks P X ⊆ X ∧
      (∀ e ∈ X \ G.retainedPathLinks P X, G.quotientProtected P (G.retainedPathLinks P X) e ∧
        (G.localTerminals P e → G.protectedLabel (P ∪ G.retainedPathLinks P X) e)) ∧
      ∀ e ∈ G.retainedPathLinks P X,
        (G.localTerminals P e → ¬ G.protectedLabel (P ∪ (G.retainedPathLinks P X).erase e) e) ∧
        (¬ G.localTerminals P e → ¬ G.quotientProtected P ((G.retainedPathLinks P X).erase e) e) := by
  let labels := List.finRange G.m
  let Q := labels.foldl (G.prunePathLink P false) X
  let Y := labels.foldl (G.prunePathLink P true) Q
  have hYX : Y ⊆ X := (G.prunePathPass_subset _ _ _ _).trans (G.prunePathPass_subset _ _ _ _)
  have hdel : ∀ regular (ls : List (E G)) (A : Edges G), A ⊆ X →
      (∀ e ∈ X \ A, G.quotientProtected P A e) →
      ∀ e ∈ X \ (ls.foldl (G.prunePathLink P regular) A),
        G.quotientProtected P (ls.foldl (G.prunePathLink P regular) A) e := by
    intro regular ls
    induction ls with
    | nil => intro A _ h; exact h
    | cons f ls ih =>
      intro A hA hQ
      apply ih _ ((G.prunePathLink_subset _ _ _ _).trans hA)
      intro e he
      unfold prunePathLink at he ⊢
      by_cases hf : G.pathPrunable P A regular f
      · rw [ite_eq_left hf] at he ⊢
        have htest : G.quotientProtected P (A.erase f) f := by
          cases regular
          · exact hf.2
          · exact G.quotient_of_protected hf.2
        by_cases heq : e = f
        · exact heq.symm ▸ htest
        · have hnot : e ∉ A := fun hmem => (mem_sdiff.mp he).2 (mem_erase.mpr ⟨heq,hmem⟩)
          intro S hcross hP
          exact G.prune_quotient_cut_preserved htest hP (hQ e (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,hnot⟩) S hcross hP)
      · rw [ite_eq_right hf] at he ⊢
        exact hQ e he
  have hphys : ∀ (ls : List (E G)) (A : Edges G), A ⊆ X →
      (∀ e ∈ X \ A, G.localTerminals P e → G.protectedLabel (P ∪ A) e) →
      ∀ e ∈ X \ (ls.foldl (G.prunePathLink P true) A), G.localTerminals P e →
        G.protectedLabel (P ∪ (ls.foldl (G.prunePathLink P true) A)) e := by
    intro ls
    induction ls with
    | nil => intro A _ h; exact h
    | cons f ls ih =>
      intro A hA hR
      apply ih _ ((G.prunePathLink_subset _ _ _ _).trans hA)
      intro e he hregular
      unfold prunePathLink at he ⊢
      by_cases hf : G.pathPrunable P A true f
      · rw [ite_eq_left hf] at he ⊢
        have htest : G.protectedLabel (P ∪ A.erase f) f := hf.2
        by_cases heq : e = f
        · exact heq.symm ▸ htest
        · have hnot : e ∉ A := fun hmem => (mem_sdiff.mp he).2 (mem_erase.mpr ⟨heq,hmem⟩)
          intro S hsep
          by_cases hmem : f ∈ P
          · have hno : f ∉ A := fun h => hx f (hA h) (G.joined_of_mem hmem)
            simpa only [erase_eq_of_notMem hno] using
              hR e (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,hnot⟩) hregular S hsep
          · exact G.prune_physical_cut_preserved hmem htest
              (hR e (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,hnot⟩) hregular S hsep)
      · rw [ite_eq_right hf] at he ⊢
        exact hR e he hregular
  have hQX : Q ⊆ X := G.prunePathPass_subset _ _ _ _
  have hQ : ∀ e ∈ X \ Q, G.quotientProtected P Q e := hdel false labels X Subset.rfl
    (fun _ he => by simp at he)
  have hQphys : ∀ e ∈ X \ Q, G.localTerminals P e → G.protectedLabel (P ∪ Q) e := by
    intro e he hreg
    exact ((mem_sdiff.mp he).2 (G.irreg_pass_keeps_regular P X labels (mem_sdiff.mp he).1 hreg)).elim
  have hA := hdel true labels Q hQX hQ
  have hB := hphys labels Q hQX hQphys
  refine ⟨hYX,fun e he => ⟨hA e he,hB e he⟩,fun e he => ⟨?_,?_⟩⟩
  · intro hreg hp
    exact G.prunePathPass_blocks true labels (List.mem_finRange e) he
      ⟨⟨fun _ => rfl,fun _ => hreg⟩,hp⟩
  · intro hreg hp
    have he' : e ∈ Q := G.prunePathPass_subset _ _ _ _ he
    have hmono := G.quotientProtected_mono (erase_subset_erase _ (G.prunePathPass_subset P Q true labels)) hp
    exact G.prunePathPass_blocks false labels (List.mem_finRange e) he'
      ⟨⟨fun h => (hreg h).elim,fun h => (Bool.false_ne_true h).elim⟩,hmono⟩

end WeightedECSS.Graph
