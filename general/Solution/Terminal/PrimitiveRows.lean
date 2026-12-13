module

public import Solution.Terminal.Generators
public import Solution.Ascending.CutAccounting
import Mathlib.Tactic

/-! Basic and shifted demands use explicit lists of ordinary rows.
Transfers add intervening coordinates with nonnegative coefficients. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem generated_congr {f g : Point G → ℝ} (h : G.generated 2 f)
    (he : ∀ x, f x = g x) : G.generated 2 g := by
  obtain ⟨rows,hr,hf⟩ := h
  exact ⟨rows,hr,fun x => he x ▸ hf x⟩

theorem generated_cut_row (S : Shore G) (hS : G.proper S) :
    G.generated 2 (fun x => G.mass x (G.cut univ S) - 2) := by
  refine ⟨[OrdinaryRow.cut S,OrdinaryRow.cut S],?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with (rfl | rfl) <;> exact hS
  · intro x
    simp only [Nat.cast_ofNat,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,rowSlack]
    ring

theorem generated_add {f g : Point G → ℝ} (hf : G.generated 2 f) (hg : G.generated 2 g) :
    G.generated 2 (fun x => f x + g x) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hf⟩ := hg
  refine ⟨a ++ b,fun r h => (List.mem_append.mp h).elim (ha r) (hb r),fun x => ?_⟩
  rw [mul_add,List.map_append,List.sum_append,he,hf]

theorem generated_mass (D : Edges G) : G.generated 2 (fun x => G.mass x D) := by
  have h (x : Point G) : (D.toList.map (fun e => G.rowSlack x (.lower e))).sum = G.mass x D := by
    simp only [rowSlack,row_finset_sum,mass]
  refine ⟨(D.toList ++ D.toList).map (OrdinaryRow.lower (G := G)),?_,?_⟩
  · intro r hr
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
    trivial
  · intro x
    simp only [List.map_append,List.map_map,List.sum_append,Function.comp_def,h,Nat.cast_ofNat]
    ring

theorem generated_cover_mass {D A B : Edges G} {f : Point G → ℝ}
    (h : G.generated 2 (fun x => G.mass x D + f x)) (hD : D ⊆ A ∪ B) :
    G.generated 2 (fun x => G.mass x A + G.mass x B + f x) := by
  obtain ⟨rows,hr,hf⟩ := h
  let A₀ := D ∩ A
  let B₀ := D \ A
  have ha : A₀ ⊆ A := inter_subset_right
  have hb : B₀ ⊆ B := fun e he =>
    (mem_union.mp (hD (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2
  have hpart : A₀ ∪ B₀ = D := by
    ext e
    simp only [A₀,B₀,mem_union,mem_inter,mem_sdiff]
    tauto
  have hdis : Disjoint A₀ B₀ := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h').2 (mem_inter.mp h).2
  let extra := ((A \ A₀).toList ++ (B \ B₀).toList).map (OrdinaryRow.lower (G := G))
  have he (r : OrdinaryRow G) (hr : r ∈ extra) : G.allowed r := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
    trivial
  refine ⟨rows ++ extra ++ extra,?_ ,?_⟩
  · intro r hr'
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact (List.mem_append.mp hr').elim (hr r) (he r)
    · exact he r hr'
  · intro x
    have hex : (extra.map (G.rowSlack x)).sum = G.mass x (A \ A₀) + G.mass x (B \ B₀) := by
      simp only [extra,List.map_map,List.map_append,List.sum_append,Function.comp_def,rowSlack,
        row_finset_sum,mass]
    have hsplitA : G.mass x (A \ A₀) + G.mass x A₀ = G.mass x A := sum_sdiff ha
    have hsplitB : G.mass x (B \ B₀) + G.mass x B₀ = G.mass x B := sum_sdiff hb
    have hm : G.mass x D = G.mass x A₀ + G.mass x B₀ := by
      rw [← hpart]
      exact sum_union hdis
    simp only [Nat.cast_ofNat,List.map_append,List.sum_append,hex,← hf x]
    linarith only [hsplitA,hsplitB,hm]

theorem generated_basic_row (S : Shore G) (hS : G.proper S) {f : E G}
    (hf : f ∈ G.cut univ S) :
    G.generated 2 (fun x => G.mass x ((G.cut univ S).erase f) - 1) := by
  refine ⟨[OrdinaryRow.cut S,OrdinaryRow.cut S,OrdinaryRow.upper f,OrdinaryRow.upper f],?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl) <;> first | exact hS | trivial
  · intro x
    have hm : G.mass x (G.cut univ S) = x f + G.mass x ((G.cut univ S).erase f) := by
      conv_lhs => unfold mass; rw [← insert_erase hf,sum_insert (notMem_erase _ _)]
      rfl
    simp only [Nat.cast_ofNat,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,rowSlack]
    linarith only [hm]

theorem generated_shift_row (S v : Shore G) (hv : G.proper v)
    (hl : G.proper (S \ v)) (hr : G.proper (S ∪ v)) :
    G.generated 2 (fun x =>
      G.mass x (G.away (G.cut univ S) v) + (G.mass x (G.cut univ v) - 2) - 1) := by
  refine ⟨[OrdinaryRow.cut (S \ v),OrdinaryRow.cut (S ∪ v),OrdinaryRow.cut v],?_,?_⟩
  · intro row h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with (rfl | rfl | rfl)
    · exact hl
    · exact hr
    · exact hv
  · intro x
    simp only [Nat.cast_ofNat,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,rowSlack]
    linarith only [G.shifted_cut_sum S v x]

theorem betweenParts_mass (x : Point G) {v w : Shore G} (hvw : Disjoint v w) :
    2 * G.mass x (G.betweenParts v w) + G.mass x (G.cut univ (v ∪ w)) =
      G.mass x (G.cut univ v) + G.mass x (G.cut univ w) := by
  have hb : G.betweenParts v w = (univ : Edges G).filter (fun e =>
      ¬ ((G.ends e).1 ∈ v ↔ (G.ends e).2 ∈ v) ∧
      ¬ ((G.ends e).1 ∈ w ↔ (G.ends e).2 ∈ w)) := by
    ext e
    simp [betweenParts,cut]
  have he : G.mass x (G.betweenParts v w) + G.mass x (G.betweenParts v w) +
      G.mass x (G.cut univ (v ∪ w)) = G.mass x (G.cut univ v) + G.mass x (G.cut univ w) := by
    simp only [hb,mass,cut,sum_filter,← sum_add_distrib,mem_union]
    apply sum_congr rfl
    intro e _
    have h₁ : (G.ends e).1 ∈ v → (G.ends e).1 ∉ w := fun hv hw => disjoint_left.mp hvw hv hw
    have h₂ : (G.ends e).2 ∈ v → (G.ends e).2 ∉ w := fun hv hw => disjoint_left.mp hvw hv hw
    by_cases h₃ : (G.ends e).1 ∈ v <;> by_cases h₄ : (G.ends e).2 ∈ v <;>
      by_cases h₅ : (G.ends e).1 ∈ w <;> by_cases h₆ : (G.ends e).2 ∈ w <;>
      first | exact (h₁ h₃ h₅).elim | exact (h₂ h₄ h₆).elim | simp [h₃,h₄,h₅,h₆]
  linarith only [he]

theorem generated_bank_row {S v w : Shore G} {A D : Edges G} (hS : G.proper S)
    (hv : G.proper v) (hw : G.proper w) (hu : G.proper (v ∪ w)) (hvw : Disjoint v w)
    (hcover : G.cut univ S ⊆ (A ∪ D) ∪ G.betweenParts v w) :
    G.generated 2 (fun x => G.mass x A + G.mass x D +
      ((G.mass x (G.cut univ v) - 2) + (G.mass x (G.cut univ w) - 2)) - 1) := by
  have h₁ : G.generated 2 (fun x => G.mass x (G.cut univ S) + (-2)) :=
    G.generated_congr (G.generated_cut_row S hS) (fun _ => sub_eq_add_neg ..)
  have h₂ := G.generated_cover_mass h₁ hcover
  have h₃ : G.generated 2 (fun x => G.mass x (A ∪ D) +
      (G.mass x (G.betweenParts v w) + (-2))) :=
    G.generated_congr h₂ (fun _ => add_assoc ..)
  have h₄ := G.generated_cover_mass h₃ (Subset.rfl : A ∪ D ⊆ A ∪ D)
  have h₅ : G.generated 2 (fun x =>
      ((G.mass x (G.cut univ v) - 2) + (G.mass x (G.cut univ w) - 2) +
        (G.mass x (G.cut univ (v ∪ w)) - 2)) / 2) := by
    refine ⟨[OrdinaryRow.cut v,OrdinaryRow.cut w,OrdinaryRow.cut (v ∪ w)],?_,?_⟩
    · intro r hr
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
      rcases hr with (rfl | rfl | rfl)
      · exact hv
      · exact hw
      · exact hu
    · intro x
      simp only [Nat.cast_ofNat,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,rowSlack]
      ring
  apply G.generated_congr (G.generated_add h₄ h₅)
  intro x
  linarith only [G.betweenParts_mass x hvw]

end WeightedECSS.Graph
