module

public import Model
import Mathlib.Tactic.FinCases
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.ThinSets.Ratio

/-! The thin-set price inequality on the three-vertex path in the paper. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph
set_option allowUnsafeReducibility true in
attribute [local reducible] threeVertex

private abbrev T : Edges threeVertex := {(0 : Fin 5), (1 : Fin 5)}
private abbrev leftPath : Edges threeVertex := {(0 : Fin 5)}
private abbrev rightPath : Edges threeVertex := {(1 : Fin 5)}
private abbrev U : Finset (Edges threeVertex) := {leftPath, rightPath}

private lemma free_eq : threeVertex.free = T := by
  ext e
  simp only [free, mem_filter, mem_univ, true_and]
  change (if (e : Fin 5).val < 2 then (0 : ℚ) else
    if (e : Fin 5).val = 4 then 3/2 else 1) = 0 ↔ e ∈ T
  fin_cases e <;> norm_num [T, Fin.ext_iff]

private lemma links_eq : threeVertex.links = {(2 : Fin 5), (3 : Fin 5), (4 : Fin 5)} := by
  rw [links, free_eq]
  ext e
  fin_cases e <;> decide

private lemma cut_left : threeVertex.cut T {(0 : Fin 3)} = leftPath := by
  ext e
  fin_cases e <;> decide

private lemma cut_right : threeVertex.cut T {(2 : Fin 3)} = rightPath := by
  ext e
  fin_cases e <;> decide

private lemma join_tree (u v : Fin 3) : threeVertex.joined T u v := by
  have h₀ : threeVertex.joined T (0 : Fin 3) (1 : Fin 3) := by
    have h := joined_of_mem threeVertex (A := T) (e := (0 : Fin 5)) (show (0 : Fin 5) ∈ T by decide)
    exact h
  have h₁ : threeVertex.joined T (1 : Fin 3) (2 : Fin 3) := by
    have h := joined_of_mem threeVertex (A := T) (e := (1 : Fin 5)) (show (1 : Fin 5) ∈ T by decide)
    exact h
  have h₂ := joined_trans threeVertex h₀ h₁
  have hrefl (v : Fin 3) := joined_refl threeVertex T v
  fin_cases u <;> fin_cases v <;> first
    | exact hrefl _
    | exact h₀
    | exact h₁
    | exact h₂
    | exact joined_symm threeVertex h₀
    | exact joined_symm threeVertex h₁
    | exact joined_symm threeVertex h₂

private lemma joined_left_erase (u v : Fin 3) :
    threeVertex.joined (T.erase (0 : Fin 5)) u v ↔ (u = 0 ↔ v = 0) := by
  have h := joined_erase_iff_of_singleton_cut threeVertex cut_left (join_tree u v)
  change _ ↔ ((u : Fin 3) ∈ ({0} : Finset (Fin 3)) ↔ v ∈ ({0} : Finset (Fin 3))) at h
  simpa only [mem_singleton] using h

private lemma joined_right_erase (u v : Fin 3) :
    threeVertex.joined (T.erase (1 : Fin 5)) u v ↔ (u = 2 ↔ v = 2) := by
  have h := joined_erase_iff_of_singleton_cut threeVertex cut_right (join_tree u v)
  change _ ↔ ((u : Fin 3) ∈ ({2} : Finset (Fin 3)) ↔ v ∈ ({2} : Finset (Fin 3))) at h
  simpa only [mem_singleton] using h

private lemma tree_for : threeVertex.treeFor T := by
  refine ⟨⟨?_, join_tree⟩, free_eq ▸ Subset.rfl⟩
  intro e he
  rcases mem_insert.mp he with he' | he'
  · subst e
    refine ⟨he, ?_⟩
    change ¬ threeVertex.joined (T.erase (0 : Fin 5)) (0 : Fin 3) (1 : Fin 3)
    rw [joined_left_erase]
    decide
  · obtain rfl := mem_singleton.mp he'
    refine ⟨he, ?_⟩
    change ¬ threeVertex.joined (T.erase (1 : Fin 5)) (1 : Fin 3) (2 : Fin 3)
    rw [joined_right_erase]
    decide

private lemma mem_path_test (u v : Fin 3) (e : Fin 5) :
    e ∈ threeVertex.path T u v ↔
      (e = 0 ∧ ¬ (u = 0 ↔ v = 0)) ∨ (e = 1 ∧ ¬ (u = 2 ↔ v = 2)) := by
  classical
  rw [path, mem_filter]
  simp only [join_tree, true_and]
  change (e ∈ ({0,1} : Finset (Fin 5)) ∧ _) ↔ _
  simp only [mem_insert, mem_singleton]
  by_cases he : e = 0
  · subst e
    rw [joined_left_erase]
    simp
  · by_cases he' : e = 1
    · subst e
      rw [joined_right_erase]
      simp
    · simp [he, he']

private lemma path01 : threeVertex.path T (0 : Fin 3) (1 : Fin 3) = leftPath := by
  ext e
  change (e : Fin 5) ∈ _ ↔ e ∈ ({0} : Finset (Fin 5))
  rw [mem_path_test, mem_singleton]
  simp

private lemma path12 : threeVertex.path T (1 : Fin 3) (2 : Fin 3) = rightPath := by
  ext e
  change (e : Fin 5) ∈ _ ↔ e ∈ ({1} : Finset (Fin 5))
  rw [mem_path_test, mem_singleton]
  simp

private lemma path02 : threeVertex.path T (0 : Fin 3) (2 : Fin 3) = T := by
  ext e
  change (e : Fin 5) ∈ _ ↔ e ∈ ({0,1} : Finset (Fin 5))
  rw [mem_path_test, mem_insert, mem_singleton]
  simp

private lemma route2 : threeVertex.route T (2 : Fin 5) = leftPath := path01
private lemma route3 : threeVertex.route T (3 : Fin 5) = rightPath := path12
private lemma route4 : threeVertex.route T (4 : Fin 5) = T := path02

private lemma off_tree : threeVertex.links \ T = {(2 : Fin 5), (3 : Fin 5), (4 : Fin 5)} := by
  rw [links_eq]
  ext e
  fin_cases e <;> decide

private lemma provider_test (P : Edges threeVertex) (e : Fin 5) :
    e ∈ threeVertex.providers T P ↔ (e = 2 ∨ e = 3 ∨ e = 4) ∧ P ⊆ threeVertex.route T e := by
  classical
  change e ∈ (threeVertex.links \ T).filter _ ↔ _
  rw [mem_filter, off_tree]
  simp only [mem_insert, mem_singleton]

private lemma providers_left : threeVertex.providers T leftPath = ({2,4} : Finset (Fin 5)) := by
  ext e
  change (e : Fin 5) ∈ _ ↔ e ∈ ({2,4} : Finset (Fin 5))
  rw [provider_test]
  by_cases h₂ : e = 2
  · subst e
    rw [route2]
    decide
  · by_cases h₃ : e = 3
    · subst e
      rw [route3]
      decide
    · by_cases h₄ : e = 4
      · subst e
        rw [route4]
        decide
      · simp [h₂, h₃, h₄]

private lemma price_left : threeVertex.shadowPrice T leftPath = 1 := by
  have h := shadowPrice_of_cheapest threeVertex (T := T) (P := leftPath) (e := (2 : Fin 5))
  rw [providers_left] at h
  apply h (show (2 : Fin 5) ∈ ({2,4} : Finset (Fin 5)) by decide)
  intro f hf
  rcases mem_insert.mp hf with rfl | hf
  · exact le_rfl
  · obtain rfl := mem_singleton.mp hf
    change (1 : ℚ) ≤ 3/2
    norm_num

private lemma providers_right : threeVertex.providers T rightPath = ({3,4} : Finset (Fin 5)) := by
  ext e
  change (e : Fin 5) ∈ _ ↔ e ∈ ({3,4} : Finset (Fin 5))
  rw [provider_test]
  by_cases h₂ : e = 2
  · subst e
    rw [route2]
    decide
  · by_cases h₃ : e = 3
    · subst e
      rw [route3]
      decide
    · by_cases h₄ : e = 4
      · subst e
        rw [route4]
        decide
      · simp [h₂, h₃, h₄]

private lemma price_right : threeVertex.shadowPrice T rightPath = 1 := by
  have h := shadowPrice_of_cheapest threeVertex (T := T) (P := rightPath) (e := (3 : Fin 5))
  rw [providers_right] at h
  apply h (show (3 : Fin 5) ∈ ({3,4} : Finset (Fin 5)) by decide)
  intro f hf
  rcases mem_insert.mp hf with rfl | hf
  · exact le_rfl
  · obtain rfl := mem_singleton.mp hf
    change (1 : ℚ) ≤ 3/2
    norm_num

private lemma providers_long : threeVertex.providers T T = ({4} : Finset (Fin 5)) := by
  ext e
  change (e : Fin 5) ∈ _ ↔ e ∈ ({4} : Finset (Fin 5))
  rw [provider_test]
  by_cases h₂ : e = 2
  · subst e
    rw [route2]
    decide
  · by_cases h₃ : e = 3
    · subst e
      rw [route3]
      decide
    · by_cases h₄ : e = 4
      · subst e
        rw [route4]
        decide
      · simp [h₂, h₃, h₄]

private lemma price_long : threeVertex.shadowPrice T T = 3/2 := by
  have h := shadowPrice_of_cheapest threeVertex (T := T) (P := T) (e := (4 : Fin 5))
  rw [providers_long] at h
  apply h (mem_singleton_self _)
  intro f hf
  obtain rfl := mem_singleton.mp hf
  exact le_rfl

private lemma two_ref : threeVertex.reference T (0 : Fin 3) U := by
  classical
  have hL : threeVertex.shadow T leftPath := ⟨by decide, ⟨(0 : Fin 3), (1 : Fin 3), path01.symm⟩, by rw [providers_left]; exact insert_nonempty _ _⟩
  have hR : threeVertex.shadow T rightPath := ⟨by decide, ⟨(1 : Fin 3), (2 : Fin 3), path12.symm⟩, by rw [providers_right]; exact insert_nonempty _ _⟩
  refine ⟨insert_nonempty _ _, ?_, ?_⟩
  · intro P hP
    rcases mem_insert.mp hP with rfl | hP
    · exact ⟨hL, (0 : Fin 3), (1 : Fin 3), path01.symm, path01.symm ▸ Subset.rfl⟩
    · obtain rfl := mem_singleton.mp hP
      refine ⟨hR, (1 : Fin 3), (2 : Fin 3), path12.symm, ?_⟩
      rw [path02]
      decide
  · intro P hP Q hQ hn
    have h : Disjoint leftPath rightPath := by decide
    have hP' : P = leftPath ∨ P = rightPath := by simpa using hP
    have hQ' : Q = leftPath ∨ Q = rightPath := by simpa using hQ
    rcases hP' with rfl | rfl <;> rcases hQ' with rfl | rfl
    · contradiction
    · exact h
    · exact h.symm
    · contradiction

private lemma two_price : threeVertex.familyPrice T U = 2 := by
  unfold familyPrice
  rw [sum_insert (show leftPath ∉ ({rightPath} : Finset (Edges threeVertex)) by decide), sum_singleton,
    price_left, price_right]
  norm_num

private lemma drop_long : threeVertex.drop U {T} = U := by
  ext P
  rw [drop_spec, singleton_biUnion, id_eq]
  refine ⟨And.left, fun hP => ⟨hP, ?_⟩⟩
  have hP' : P = leftPath ∨ P = rightPath := by simpa using hP
  rcases hP' with rfl | rfl <;> decide

private lemma shadow_cases {P : Edges threeVertex} (hP : threeVertex.shadow T P) :
    P = leftPath ∨ P = rightPath ∨ P = T := by
  classical
  obtain ⟨u, v, h⟩ := hP.2.1
  have hs : P ⊆ T := h ▸ path_subset threeVertex T u v
  have hmem (e : E threeVertex) (he : e ∈ P) : e = (0 : Fin 5) ∨ e = (1 : Fin 5) := by
    exact (mem_insert.mp (hs he)).imp id (fun h => mem_singleton.mp h)
  by_cases h₀ : (0 : Fin 5) ∈ P
  · by_cases h₁ : (1 : Fin 5) ∈ P
    · exact Or.inr (Or.inr (Subset.antisymm hs (insert_subset h₀ (singleton_subset_iff.mpr h₁))))
    · exact Or.inl (Subset.antisymm (fun e he => mem_singleton.mpr ((hmem e he).resolve_right (fun h => h₁ (h ▸ he))))
        (singleton_subset_iff.mpr h₀))
  · obtain ⟨e, he⟩ := hP.1
    have h₁ : (1 : Fin 5) ∈ P := (hmem e he).resolve_left (fun h => h₀ (h ▸ he)) ▸ he
    exact Or.inr (Or.inl (Subset.antisymm
      (fun e he => mem_singleton.mpr ((hmem e he).resolve_left (fun h => h₀ (h ▸ he))))
      (singleton_subset_iff.mpr h₁)))

private lemma ratio_lower {b : ℕ} {C : Finset (Edges threeVertex)} (hC : threeVertex.eligible T b U C) :
    3/4 ≤ threeVertex.ratio T U C := by
  classical
  let D := threeVertex.drop U C
  have hden : 0 < threeVertex.familyPrice T D := hC.2
  change 3/4 ≤ threeVertex.familyPrice T C / threeVertex.familyPrice T D
  apply (le_div_iff₀ hden).mpr
  by_cases ht : T ∈ C
  · have ha := familyPrice_mono threeVertex (T := T) (singleton_subset_iff.mpr ht)
    rw [familyPrice, sum_singleton, price_long] at ha
    have hd := (familyPrice_mono threeVertex (T := T) (drop_subset threeVertex U C)).trans_eq two_price
    linarith only [ha, hd]
  · have hD : D ⊆ C := by
      intro P hP
      obtain ⟨hPU, hsub⟩ := (drop_spec threeVertex).mp hP
      have hp : P = leftPath ∨ P = rightPath := by simpa using hPU
      obtain ⟨e, he⟩ := (two_ref.2.1 P hPU).1.1
      obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp (hsub he)
      have hn : Q ≠ T := fun heq => ht (heq ▸ hQ)
      have hq' := (shadow_cases (hC.1.1 Q hQ)).elim Or.inl (fun h => Or.inr (h.resolve_right hn))
      rcases hp with rfl | rfl <;> rcases hq' with rfl | rfl
      · exact hQ
      · have hn₀ : ¬ ((0 : Fin 5) = (1 : Fin 5)) := by decide
        exact (hn₀ ((mem_singleton.mp he).symm.trans (mem_singleton.mp heQ))).elim
      · have hn₁ : ¬ ((1 : Fin 5) = (0 : Fin 5)) := by decide
        exact (hn₁ ((mem_singleton.mp he).symm.trans (mem_singleton.mp heQ))).elim
      · exact hQ
    have hn := familyPrice_mono threeVertex (T := T) hD
    linarith only [hden, hn]

/-- ex:three. The long link drops both unit-priced backups. -/
theorem three_vertex_price (K : ℚ) (hK : 3/2 ≤ K) :
    let G := threeVertex
    let T := G.free
    let U : Finset (Edges threeVertex) := {{(0 : Fin 5)}, {(1 : Fin 5)}}
    G.treeFor T ∧ G.reference T (0 : Fin 3) U ∧ G.familyPrice T U = 2 ∧ G.h T (thinness K) U = 3/4 ∧
    ∀ x, G.thinRow K x T U ↔ ((1-eta K)*2*(3/4) : ℚ) ≤ G.spend x (G.links \ T) := by
  classical
  dsimp only
  rw [free_eq]
  have hb := thinness_pos (by linarith only [hK] : 1 ≤ K)
  have hsingle : threeVertex.eligible T (thinness K) U {T} := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro P hP
      obtain rfl := mem_singleton.mp hP
      exact ⟨by decide, ⟨(0 : Fin 3), (2 : Fin 3), path02.symm⟩, by rw [providers_long]; exact singleton_nonempty _⟩
    · intro v
      exact (card_le_card (filter_subset _ _)).trans (by simpa using hb)
    · rw [drop_long, two_price]
      norm_num
  have hupper := h_le_ratio threeVertex hsingle
  rw [ratio, drop_long, two_price, familyPrice, sum_singleton, price_long] at hupper
  obtain ⟨C, hC, hval, _, _⟩ := h_attained threeVertex two_ref hb
  have hlow := ratio_lower hC
  rw [hval] at hlow
  have hh : threeVertex.h T (thinness K) U = 3/4 := le_antisymm (by linarith only [hupper]) hlow
  refine ⟨tree_for, two_ref, two_price, hh, fun x => ?_⟩
  rw [thinRow, two_price, hh]

end BoundedWeights
