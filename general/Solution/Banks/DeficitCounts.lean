module

public import Solution.Graph.ComponentRefinement
public import Solution.Banks.PairTriple
import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! A disconnected group of bank children charges its outer cut to missing-label mass. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem bankDeficit_eq_missing (Y : Edges G) (x : Point G) (D : Shore G) :
    G.bankDeficit Y x D = G.mass x (G.cut (univ \ Y) D) := by
  have h : G.cut univ D \ G.cut Y D = G.cut (univ \ Y) D := by
    ext e
    simp only [G.mem_cut_iff,mem_sdiff,mem_univ,true_and]
    tauto
  have hs : G.mass x (G.cut univ D \ G.cut Y D) + G.mass x (G.cut Y D) = G.mass x (G.cut univ D) :=
    sum_sdiff (G.cut_mono (subset_univ Y) D)
  rw [h] at hs
  unfold bankDeficit childSlack
  linarith

theorem bankDeficit_nonneg (Y : Edges G) (x : Point G) (hX : ∀ e, 0 ≤ x e) (D : Shore G) :
    0 ≤ G.bankDeficit Y x D := by
  rw [G.bankDeficit_eq_missing]
  exact sum_nonneg (fun e _ => hX e)

private theorem mass_biUnion_le {T : Type} (x : Point G) (hx : ∀ e, 0 ≤ x e)
    (s : Finset T) (A : T → Edges G) :
    G.mass x (s.biUnion A) ≤ ∑ t ∈ s, G.mass x (A t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert t s ht ih =>
    rw [biUnion_insert,sum_insert ht]
    have h := sum_union_inter (f := x) (s₁ := A t) (s₂ := s.biUnion A)
    have h0 : 0 ≤ G.mass x (A t ∩ s.biUnion A) := sum_nonneg fun e _ => hx e
    change G.mass x (A t ∪ s.biUnion A) + G.mass x (A t ∩ s.biUnion A) = _ at h
    change _ = G.mass x (A t) + G.mass x (s.biUnion A) at h
    linarith only [h,h0,ih]

theorem bank_components_bound (F Y : Edges G) (C : Shore G) (x : Point G)
    (hx : ∀ e, 0 ≤ x e) (hcut : ∀ D, G.proper D → 2 ≤ G.mass x (G.cut univ D)) :
    ((G.bankChildren (F ∪ Y) C).card : ℝ) ≤
      1 + (∑ D ∈ G.bankChildren F C, G.bankDeficit Y x D)/2 := by
  let T := G.bankChildren (F ∪ Y) C
  let B := G.bankChildren F C
  let B' := G.subcomponents F
  have hT : T ⊆ G.components (F ∪ Y) := filter_subset _ _
  have hSub : T.biUnion B' ⊆ B := by
    intro D hD
    obtain ⟨P,hP,hD⟩ := mem_biUnion.mp hD
    exact mem_filter.mpr ⟨(mem_filter.mp hD).1,(mem_filter.mp hD).2.trans (mem_filter.mp hP).2⟩
  have hPos : 0 ≤ ∑ D ∈ B, G.bankDeficit Y x D :=
    sum_nonneg fun D _ => G.bankDeficit_nonneg Y x hx D
  by_cases hCount : 1 < T.card
  · have hPer (P : Shore G) (hP : P ∈ T) : 2 ≤ ∑ D ∈ B' P, G.bankDeficit Y x D := by
      have hPC : P ∈ G.components (F ∪ Y) := hT hP
      have hp : G.proper P := by
        refine ⟨G.components_nonempty _ hPC,?_⟩
        intro he
        obtain ⟨W,hW,hn⟩ := exists_mem_ne hCount P
        obtain ⟨v,hv⟩ := G.components_nonempty _ (hT hW)
        exact disjoint_left.mp (G.components_disjoint _ W (hT hW) P hPC hn) hv (he ▸ mem_univ v)
      have hCov := G.subcomponents_cover (subset_union_left : F ⊆ F ∪ Y) hPC
      have hNo : G.cut Y P = ∅ := by
        rw [G.cut_eq_empty_iff]
        exact fun e he => G.componentEnds hPC (mem_union_right _ he)
      have hContain : G.cut univ P ⊆ (B' P).biUnion (G.cut (univ \ Y)) := by
        intro e he
        have hNY : e ∉ Y := fun heY => by
          have hz : e ∈ G.cut Y P := (G.mem_cut_iff _ _ _).mpr ⟨heY,((G.mem_cut_iff _ _ _).mp he).2⟩
          rw [hNo] at hz
          exact notMem_empty _ hz
        have hCross := ((G.mem_cut_iff _ _ _).mp he).2
        by_cases hL : (G.ends e).1 ∈ P
        · have hR : (G.ends e).2 ∉ P := fun hr => hCross (iff_of_true hL hr)
          obtain ⟨D,hD,hLD⟩ := mem_biUnion.mp (hCov.symm ▸ hL)
          have hRD : (G.ends e).2 ∉ D := fun hr => hR ((mem_filter.mp hD).2 hr)
          exact mem_biUnion.mpr ⟨D,hD,(G.mem_cut_iff _ _ _).mpr
            ⟨mem_sdiff.mpr ⟨mem_univ _,hNY⟩,fun h => hRD (h.mp hLD)⟩⟩
        · have hR : (G.ends e).2 ∈ P := by
            by_contra hn
            exact hCross (iff_of_false hL hn)
          obtain ⟨D,hD,hRD⟩ := mem_biUnion.mp (hCov.symm ▸ hR)
          have hLD : (G.ends e).1 ∉ D := fun hl => hL ((mem_filter.mp hD).2 hl)
          exact mem_biUnion.mpr ⟨D,hD,(G.mem_cut_iff _ _ _).mpr
            ⟨mem_sdiff.mpr ⟨mem_univ _,hNY⟩,fun h => hLD (h.mpr hRD)⟩⟩
      calc
        2 ≤ G.mass x (G.cut univ P) := hcut P hp
        _ ≤ G.mass x ((B' P).biUnion (G.cut (univ \ Y))) :=
          sum_le_sum_of_subset_of_nonneg hContain (fun e _ _ => hx e)
        _ ≤ ∑ D ∈ B' P, G.mass x (G.cut (univ \ Y) D) := G.mass_biUnion_le x hx _ _
        _ = _ := sum_congr rfl fun D _ => (G.bankDeficit_eq_missing Y x D).symm
    have hh := sum_le_sum hPer
    rw [sum_const,nsmul_eq_mul,← sum_biUnion ((G.subcomponents_disjoint F (F ∪ Y)).subset hT)] at hh
    have hAll := sum_le_sum_of_subset_of_nonneg (f := G.bankDeficit Y x) hSub
      (fun D _ _ => G.bankDeficit_nonneg Y x hx D)
    change (T.card : ℝ) ≤ 1 + _
    linarith only [hh,hAll]
  · have hN : T.card ≤ 1 := Nat.le_of_not_gt hCount
    change (T.card : ℝ) ≤ 1 + _
    have hN' : (T.card : ℝ) ≤ 1 := by exact_mod_cast hN
    linarith

end WeightedECSS.Graph
