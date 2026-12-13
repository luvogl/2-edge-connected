module

public import Solution.Exchanges.MarkedHeads
import Solution.Graph.CutSums
import Mathlib.Tactic

/-! Orient each counted label into a good part, and charge its presence
in an outcome to expensive arcs whose heads are marked. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

@[expose] def goodVertex (D : Arcs G) (w : Mix (Arcs G)) (γ t : ℝ) (u : V G) : Prop :=
  ∃ C ∈ G.goodParts D w γ t, u ∈ C

@[expose] def goodEnd (D : Arcs G) (w : Mix (Arcs G)) (γ t : ℝ) (e : E G) : Prop :=
  G.goodVertex D w γ t (G.ends e).1 ∨ G.goodVertex D w γ t (G.ends e).2

@[expose] def goodOrientation (D : Arcs G) (w : Mix (Arcs G)) (γ t : ℝ) (e : E G) : Arc G :=
  (e,decide (¬ G.goodVertex D w γ t (G.ends e).2))

theorem goodOrientation_fst (D : Arcs G) (w : Mix (Arcs G)) (γ t : ℝ) (e : E G) :
    (G.goodOrientation D w γ t e).1 = e := rfl

theorem goodOrientation_head {D : Arcs G} {w : Mix (Arcs G)} {γ t : ℝ} {e : E G}
    (h : G.goodEnd D w γ t e) :
    G.goodVertex D w γ t (G.arcEnds (G.goodOrientation D w γ t e)).2 := by
  by_cases hv : G.goodVertex D w γ t (G.ends e).2
  · simp [goodOrientation,arcEnds,hv]
  · have hl := h.resolve_right hv
    simpa [goodOrientation,arcEnds,hv] using hl

private theorem expensive_orientation {r : V G} {D Y : Arcs G} (hY : G.packing r Y)
    (w : Mix (Arcs G)) {γ s t : ℝ} (hst : s ≤ t) (I : Edges G)
    (hI : ∀ e ∈ I, s < (G.c e : ℝ) ∧ (G.c e : ℝ) ≤ t ∧ G.goodEnd D w γ t e ∧
      ¬ G.joined (G.proj (G.cheapArcs D t)) (G.ends e).1 (G.ends e).2) :
    ((Y ∩ I.image (G.goodOrientation D w γ t)).card : ℝ) ≤
      2 * (G.marks D w γ s t Y).card + 2 * (G.rankGain Y D s : ℝ) + G.defect Y s := by
  let L := G.marks D w γ s t Y
  let A := G.proj (G.cheapArcs D s)
  let B := G.proj (G.cheapArcs Y s)
  let Q := (G.priceParts Y s).filter (fun C => ∃ M ∈ L, (C ∩ M).Nonempty)
  have hQ : Q ⊆ G.priceParts Y s := filter_subset _ _
  have hQcard := G.marked_components_card A B (G.marks_subset D w γ s t Y) hQ
    (fun C hC => (mem_filter.mp hC).2)
  have hQr : Q.card ≤ L.card + G.rankGain Y D s := by
    rw [G.rankGain_eq_components]
    simp only [priceParts,G.cheapArcs_union,G.proj_union]
    rw [union_comm B]
    exact hQcard
  have hins : Y ∩ I.image (G.goodOrientation D w γ t) ⊆ Q.biUnion (G.expensiveHeads Y s) := by
    intro a ha
    obtain ⟨haY,ha⟩ := mem_inter.mp ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    let a := G.goodOrientation D w γ t e
    let u := (G.arcEnds a).2
    let v := (G.arcEnds a).1
    obtain ⟨hp₁,hp₂,hgood,hsep⟩ := hI e he
    obtain ⟨C,hCG,huC⟩ := G.goodOrientation_head hgood
    have hCP : C ∈ G.priceParts D t := (mem_sdiff.mp hCG).1
    have hvC : v ∉ C := by
      intro hvC
      obtain ⟨p,hp⟩ := (mem_components_iff G _ _).mp hCP
      have hpu := (mem_component_iff G _ _ _).mp (hp.symm ▸ huC)
      have hpv := (mem_component_iff G _ _ _).mp (hp.symm ▸ hvC)
      have hj := joined_trans G (joined_symm G hpv) hpu
      apply hsep
      change G.joined _ (G.arcEnds a).1 (G.arcEnds a).2 at hj
      unfold arcEnds at hj
      split at hj
      · exact joined_symm G hj
      · exact hj
    have haCut : e ∈ G.cut (G.proj (G.cheapArcs Y t)) C := by
      refine (mem_cut_iff G _ _ _).mpr ⟨mem_image_of_mem Prod.fst (mem_filter.mpr ⟨haY,hp₂⟩),?_⟩
      intro hj
      have hequiv : v ∈ C ↔ u ∈ C := by
        change (G.arcEnds a).1 ∈ C ↔ (G.arcEnds a).2 ∈ C
        unfold arcEnds
        split
        · exact hj.symm
        · exact hj
      exact hvC (hequiv.mpr huC)
    have hCtouch : C ∈ G.touched D Y t := mem_filter.mpr ⟨hCP,e,haCut⟩
    let M := G.component A u
    have huM : u ∈ M := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
    have hMC : M ⊆ C := G.component_subset_of_mem (G.proj_mono (G.cheapArcs_mono D hst)) hCP huC
    have hML : M ∈ L :=
      mem_biUnion.mpr ⟨C,mem_inter.mpr ⟨hCG,hCtouch⟩,
        mem_filter.mpr ⟨(mem_components_iff G _ _).mpr ⟨u,rfl⟩,hMC⟩⟩
    let V := G.component B u
    have huV : u ∈ V := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
    have hVQ : V ∈ Q := mem_filter.mpr ⟨(mem_components_iff G _ _).mpr ⟨u,rfl⟩,M,hML,
      u,mem_inter.mpr ⟨huV,huM⟩⟩
    exact mem_biUnion.mpr ⟨V,hVQ,mem_inter.mpr
      ⟨mem_sdiff.mpr ⟨haY,fun ha => hp₁.not_ge (mem_filter.mp ha).2⟩,
        mem_filter.mpr ⟨mem_univ _,huV⟩⟩⟩
  have hin : ((Y ∩ I.image (G.goodOrientation D w γ t)).card : ℝ) ≤
      ((Q.biUnion (G.expensiveHeads Y s)).card : ℝ) := by exact_mod_cast card_le_card hins
  have hq : (Q.card : ℝ) ≤ (L.card : ℝ) + (G.rankGain Y D s : ℝ) := by exact_mod_cast hQr
  have hd := G.expensiveHeads_union_le hY s hQ
  linarith only [hin,hq,hd]

theorem mean_orientation_charge {r : V G} {D : Arcs G} {x : Point G}
    {w : Mix (Arcs G)} (hw : G.dominated x r w)
    {γ s t : ℝ} (hγ : 0 ≤ γ) (hst : s ≤ t) (I : Edges G)
    (hI : ∀ e ∈ I, s < (G.c e : ℝ) ∧ (G.c e : ℝ) ≤ t ∧ G.goodEnd D w γ t e ∧
      ¬ G.joined (G.proj (G.cheapArcs D t)) (G.ends e).1 (G.ends e).2) :
    (∑ e ∈ I, mean w (fun Y => G.arcIndicator Y (G.goodOrientation D w γ t e))) ≤
      4 * mean w (fun Y => (G.rankGain D Y t : ℝ)) +
      2 * γ * (((G.priceParts D s).card - (G.priceParts D t).card : ℕ) : ℝ) +
      2 * mean w (fun Y => (G.rankGain Y D s : ℝ)) + mean w (fun Y => G.defect Y s) := by
  let ori := G.goodOrientation D w γ t
  have hinj : Function.Injective ori := fun a b he => congrArg Prod.fst he
  rw [← mean_finset_sum]
  change mean w (fun Y => ∑ e ∈ I, G.arcIndicator Y (ori e)) ≤ _
  have he (Y : Arcs G) : (∑ e ∈ I, G.arcIndicator Y (ori e)) = (↑(Y ∩ I.image ori).card : ℝ) := by
    rw [← G.sum_arcIndicator,sum_image (fun _ _ _ _ he => hinj he)]
  simp_rw [he]
  have h := mean_mono_support w (f := fun Y => (↑(Y ∩ I.image ori).card : ℝ))
    (g := fun Y => 2 * (G.marks D w γ s t Y).card + 2 * (G.rankGain Y D s : ℝ) + G.defect Y s)
    hw.1.1 (fun a ha => expensive_orientation G (hw.2.1 a ha) w hst I hI)
  simp_rw [mean_add,mean_scale] at h
  have hm := G.mean_marks_le D hw.1 hγ hst
  linarith only [h,hm]

end Graph
end WeightedECSS
