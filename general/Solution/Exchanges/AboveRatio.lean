module

public import Solution.Exchanges.RatioGrid
import Solution.Optimization.Bottlenecks
import Solution.Parameters
import Mathlib.Tactic

/-! Charge exceptional price ratios using the cheaper of the two arc
marginals for each physical label. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

@[expose] def marginalFloor (w : Mix (Arcs G)) (e : E G) : ℝ :=
  min (mean w (fun Y => G.arcIndicator Y (e,false)))
    (mean w (fun Y => G.arcIndicator Y (e,true)))

theorem marginalFloor_nonneg {w : Mix (Arcs G)} (hw : distribution w) (e : E G) :
    0 ≤ G.marginalFloor w e := by
  have hn (a : Arc G) : 0 ≤ mean w (fun Y => G.arcIndicator Y a) := by
    have h := mean_mono_support w (f := fun _ => 0) (g := fun Y => G.arcIndicator Y a) hw.1
      (fun a ha => by unfold arcIndicator; split <;> norm_num)
    simpa [mean_const] using h
  exact le_min (hn _) (hn _)

theorem marginalFloor_le_arc (w : Mix (Arcs G)) (a : Arc G) :
    G.marginalFloor w a.1 ≤ mean w (fun Y => G.arcIndicator Y a) := by
  obtain ⟨e,b⟩ := a
  cases b
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem marginalFloor_gap {h : ℚ} {x : Point G} {r : V G} {w : Mix (Arcs G)} {D : Arcs G}
    (hs : G.atStop h x r w D) (X : Edges G) :
    G.spend x X ≤ G.spend (G.marginalFloor w) X + (epsilon h : ℝ) * G.z x := by
  have hw := hs.2.2.2.1
  have hmin := hs.2.2.2.2.2.1
  let y (a : Arc G) := mean w (fun Y => G.arcIndicator Y a)
  have he (e : E G) := hw.2.2 (e,false)
  have he' (e : E G) := hw.2.2 (e,true)
  have hcost : mean w G.arcPrice = ∑ e, (G.c e : ℝ) * (y (e,false) + y (e,true)) := by
    rw [show G.arcPrice = fun D => ∑ a, (G.c a.1 : ℝ) * G.arcIndicator D a from funext G.arcPrice_sum,
      mean_finset_sum,Fintype.sum_prod_type]
    simp [mean_scale,y,mul_add,add_comm]
  have hlow : (2 - (epsilon h : ℝ)) * G.z x ≤ mean w G.arcPrice := by
    have hn := mean_mono_support w (f := fun _ => (2 - (epsilon h : ℝ)) * G.z x)
      (g := G.arcPrice) hw.1.1 (fun a ha => (hmin a.1 (hw.2.1 a ha)).le)
    have hmass : ((w.map Prod.snd).sum : ℝ) = 1 := by exact_mod_cast hw.1.2
    simpa only [mean_const,hmass,one_mul] using hn
  have hle : (∑ e ∈ X, (G.c e : ℝ) * (x e - G.marginalFloor w e)) ≤
      ∑ e, (G.c e : ℝ) * (2 * x e - (y (e,false) + y (e,true))) := by
    calc
      _ ≤ ∑ e ∈ X, (G.c e : ℝ) * (2 * x e - (y (e,false) + y (e,true))) := by
        apply sum_le_sum
        intro e _
        apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast G.nonneg e)
        change x e - min (y (e,false)) (y (e,true)) ≤ _
        have h₁ : y (e,false) ≤ x e := he e
        have h₂ : y (e,true) ≤ x e := he' e
        rw [min_def]
        split <;> linarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun e _ _ => by
        have hn : 0 ≤ (G.c e : ℝ) := by exact_mod_cast G.nonneg e
        have h₁ : y (e,false) ≤ x e := he e
        have h₂ : y (e,true) ≤ x e := he' e
        exact mul_nonneg hn (by linarith))
  have hrw : (∑ e, (G.c e : ℝ) * (2 * x e - (y (e,false) + y (e,true)))) =
      2 * G.z x - mean w G.arcPrice := by
    rw [hcost]
    unfold z spend
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by ring
  rw [hrw] at hle
  simp_rw [mul_sub,sum_sub_distrib] at hle
  unfold spend
  linarith only [hle,hlow]

theorem goodEnd_iff_not_badEndpoints {D : Arcs G} {w : Mix (Arcs G)} {γ t : ℝ} {e : E G}
    (hsep : ¬ G.joined (G.proj (G.cheapArcs D t)) (G.ends e).1 (G.ends e).2) :
    G.goodEnd D w γ t e ↔ ¬ G.badEndpoints D w γ e t := by
  let A := G.proj (G.cheapArcs D t)
  let u := (G.ends e).1
  let v := (G.ends e).2
  let C := G.component A u
  let T := G.component A v
  have hC : C ∈ G.priceParts D t := (mem_components_iff G _ _).mpr ⟨u,rfl⟩
  have hT : T ∈ G.priceParts D t := (mem_components_iff G _ _).mpr ⟨v,rfl⟩
  have hu : u ∈ C := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
  have hv : v ∈ T := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
  have hne : C ≠ T := fun h => hsep ((component_eq_iff G _ _ _).mp h)
  have hn (p : V G) :
      G.goodVertex D w γ t p → ¬ ∃ S ∈ G.badParts D w γ t, p ∈ S := by
    rintro ⟨S,hS,hp⟩ ⟨T,hT,hp'⟩
    obtain ⟨hSP,hS'⟩ := mem_sdiff.mp hS
    have hTP := (mem_filter.mp hT).1
    by_cases h : S = T
    · exact hS' (h.symm ▸ hT)
    · exact disjoint_left.mp (G.components_disjoint A S hSP T hTP h) hp hp'
  constructor
  · rintro (hg | hg) ⟨S,hS,T,hT,_,heS,heT⟩
    · exact hn u hg ⟨S,hS,heS⟩
    · exact hn v hg ⟨T,hT,heT⟩
  · intro hn
    by_cases hCb : C ∈ G.badParts D w γ t
    · by_cases hTb : T ∈ G.badParts D w γ t
      · exact (hn ⟨C,hCb,T,hTb,hne,hu,hv⟩).elim
      · exact Or.inr ⟨T,mem_sdiff.mpr ⟨hT,hTb⟩,hv⟩
    · exact Or.inl ⟨C,mem_sdiff.mpr ⟨hC,hCb⟩,hu⟩

theorem goodEnd_stable (D : Arcs G) (w : Mix (Arcs G)) (γ : ℝ) (e : E G)
    {s t : ℝ} (h : G.samePrices s t) :
    G.goodEnd D w γ s e ↔ G.goodEnd D w γ t e := by
  have he : G.goodParts D w γ s = G.goodParts D w γ t := by
    simp only [goodParts,G.badParts_eq_of_samePrices h,priceParts,G.cheapArcs_eq_of_samePrices h]
  simp only [goodEnd,goodVertex,he]

private theorem ratio_label_length {h : ℚ} {D : Arcs G} {w : Mix (Arcs G)} {R : ℕ → Edges G}
    (hR : G.allScans h D w R) {T : Edges G} (ht : G.treeFor T)
    (hi : T ⊆ G.proj D ∪ G.extraLabels h R)
    (hm : ∀ S ⊆ G.proj D ∪ G.extraLabels h R, G.tree S → G.price T ≤ G.price S)
    {j : ℕ} (hj : j < mSteps h) (hs : 0 < stepRatio h j)
    {e : E G} (he : e ∈ G.ratioExcess h T j) :
    let γ : ℝ := (theta h : ℝ) / stepRatio h j
    let U := G.scanUpper h j e
    (∀ t ≤ U, ¬ G.joined (G.proj (G.cheapArcs D t)) (G.ends e).1 (G.ends e).2) ∧
      stepRatio h j * (G.c e : ℝ) / 2 ≤ G.priceLength (G.c e) U (fun t => G.goodEnd D w γ t e) := by
  dsimp only
  let U := G.scanUpper h j e
  let A := G.proj D ∪ G.extraLabels h R
  let γ := (theta h : ℝ) / stepRatio h j
  have hp : (0 : ℝ) ≤ G.c e := by exact_mod_cast G.nonneg e
  have hpU : (G.c e : ℝ) ≤ U := by
    change (G.c e : ℝ) ≤ (1+stepRatio h j) * (G.c e : ℝ)
    nlinarith [mul_nonneg hs.le hp]
  have hU := hp.trans hpU
  have hx : U < (G.bottleneck T e : ℝ) := (mem_filter.mp he).2
  have hn : ¬ G.joined (A.filter fun f => (G.c f : ℝ) ≤ U) (G.ends e).1 (G.ends e).2 :=
    fun h => hx.not_ge (G.minimum_tree_bottleneck hi ht.1 hm hU e h)
  have hsep (t : ℝ) (h : t ≤ U) :
      ¬ G.joined (G.proj (G.cheapArcs D t)) (G.ends e).1 (G.ends e).2 := by
    apply mt (joined_mono G ?_) hn
    rw [G.proj_cheapArcs]
    exact fun f hf => mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hf).1,(mem_filter.mp hf).2.trans h⟩
  refine ⟨hsep,?_⟩
  have hscan := hR j hj.le
  have hnot : e ∉ G.scanLabels h D w j := by
    intro hel
    have hconn := (scan_invariants G D _ _ _ hscan).1 e hel
    apply hn (joined_mono G ?_ hconn)
    apply filter_subset_filter
    apply union_subset_union Subset.rfl
    intro f hf
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj.le),hf⟩)
  have hel : e ∈ G.links := by
    rw [G.mem_links_iff]
    intro hzero
    have hc := G.bottleneck_le_label (ht.2 ((G.mem_free_iff e).mpr hzero))
    exact hx.not_ge (hc.trans hpU)
  have hbad : G.priceLength (G.c e) U (G.badEndpoints D w γ e) <
      stepRatio h j * (G.c e : ℝ) / 2 := by
    apply lt_of_not_ge
    intro hb
    apply hnot
    rw [scanLabels,ite_eq_right hj.ne]
    exact mem_filter.mpr ⟨hel,hb⟩
  have heq : G.priceLength (G.c e) U (fun t => ¬G.badEndpoints D w γ e t) =
      G.priceLength (G.c e) U (fun t => G.goodEnd D w γ t e) := by
    unfold priceLength
    apply sum_congr rfl
    intro p hp
    have hp' := (mem_filter.mp hp).2
    have h := hsep (G.prevPrice (G.c e) p) ((PriceIntegral.previous_le _ hp'.1.le).trans hp'.2)
    dsimp only
    simp only [G.goodEnd_iff_not_badEndpoints (w := w) (γ := γ) h]
    split <;> simp_all
  have hcomp := G.priceLength_complement hp hpU (G.badEndpoints D w γ e)
  rw [heq] at hcomp
  change _ + _ = (1 + stepRatio h j) * (G.c e : ℝ) - (G.c e : ℝ) at hcomp
  linarith only [hbad,hcomp]

end Graph

open Graph

private theorem epsilon_le_smallA {h : ℚ} (hh : 0 < h) (hh' : h ≤ 1/100) :
    (epsilon h : ℝ) ≤ (smallA h : ℝ) := by
  have ha : 0 ≤ smallA h := by unfold smallA; positivity
  have hm : (1 : ℚ) ≤ mSteps h := by exact_mod_cast mSteps_pos hh hh'
  have hu : smallA h ≤ 1 := by
    unfold smallA
    have hd : (1 : ℚ) ≤ 10^5 * (mSteps h : ℚ)^2 := by nlinarith only [hm,sq_nonneg ((mSteps h : ℚ)-1)]
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)).mpr
    rw [one_mul]
    exact le_trans (pow_le_one₀ hh.le (hh'.trans (by norm_num))) hd
  rw [epsilon_eq_nu_mul]
  have hn : (nu h : ℝ) ≤ 1 := by
    exact_mod_cast (show nu h ≤ 1 by unfold nu; linarith only [hu])
  exact mul_le_of_le_one_left (by exact_mod_cast ha) hn

/-- Labels above a ratio threshold must expose good components for at
least half their scan interval. Charge those components at the two
thresholds and transfer from arc marginals back to guide mass. -/
theorem above_ratio (G : Graph) (h : ℚ) (x : Point G) (r : V G)
    (w : Mix (Arcs G)) (D : Arcs G) (hs : G.atStop h x r w D)
    (R : ℕ → Edges G) (hR : G.allScans h D w R)
    (T : Edges G) (ht : G.treeFor T) (hi : T ⊆ G.proj D ∪ G.extraLabels h R)
    (hm : ∀ S ⊆ G.proj D ∪ G.extraLabels h R, G.tree S → G.price T ≤ G.price S)
    (_hc : (1 - (h : ℝ))*G.z x < G.price T) :
    ∀ j < mSteps h, stepRatio h j * G.spend x (G.ratioExcess h T j) ≤
      (404/100*(theta h : ℝ) + 88*(smallA h : ℝ) + 49*stepRatio h j*smallA h)*G.z x := by
  intro j hj
  let q := stepRatio h j
  let k := 1+q
  let γ : ℝ := (theta h : ℝ)/q
  let X := G.ratioExcess h T j
  let V := G.priceSteps ∪ G.priceSteps.image (fun p => k*p)
  let a := G.marginalFloor w
  let U := G.scanUpper h j
  let P (e : E G) (t : ℝ) := G.goodEnd D w γ t e
  let I (t : ℝ) : Edges G := X.filter (fun e => (G.c e : ℝ) ≤ t ∧ t < U e ∧ P e t)
  have hq : 0 < q := stepRatio_pos hs.1 j
  have hk : 1 ≤ k := by dsimp [k]; linarith
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hθ := theta_pos hs.1 hs.2.1
  have hγ : 0 < γ := div_pos hθ hq
  have hdist := hs.2.2.2.1
  have hz := hs.2.2.1.2.2.2.2
  have hD := hs.2.2.2.2.1
  have hmD := hs.2.2.2.2.2.2.2.2.1
  have hv (t : ℝ) (ht : t ∈ V) : 0 ≤ t := by
    rcases mem_union.mp ht with h | h
    · exact G.priceSteps_nonneg t h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact mul_nonneg hk'.le (G.priceSteps_nonneg p hp)
  have hu (e : E G) : (G.c e : ℝ) ≤ U e := by
    change (G.c e : ℝ) ≤ k * (G.c e : ℝ)
    exact le_mul_of_one_le_left (by exact_mod_cast G.nonneg e) hk
  have hlabel (e : E G) (he : e ∈ X) := ratio_label_length G hR ht hi hm hj hq he
  have hlower : q / 2 * G.spend a X ≤ ∑ e ∈ X, a e * G.priceLength (G.c e) (U e) (P e) := by
    unfold spend
    rw [mul_sum]
    apply sum_le_sum
    intro e he
    have ha := G.marginalFloor_nonneg hdist.1 e
    have hp := mul_le_mul_of_nonneg_left (hlabel e he).2 ha
    change a e * (q * (G.c e : ℝ) / 2) ≤ a e * G.priceLength (G.c e) (U e) (P e) at hp
    convert hp using 1
    ring
  have hsum := G.weightedPriceLengths V hv subset_union_left X U a
    (fun e _ => mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ e))))
    (fun e _ => hu e) P (fun e _ _ h => G.goodEnd_stable D w γ e h)
  let bound (t : ℝ) : ℝ :=
    4 * mean w (fun Y => (G.rankGain D Y t : ℝ)) +
      2 * γ * (((G.priceParts D (t/k)).card - (G.priceParts D t).card : ℕ) : ℝ) +
      2 * mean w (fun Y => (G.rankGain Y D (t/k) : ℝ)) + mean w (fun Y => G.defect Y (t/k))
  have hpt (t : ℝ) (ht : 0 ≤ t) : (∑ e ∈ I t, a e) ≤ bound t := by
    have hsep (e : E G) (he : e ∈ I t) :
        t/k < (G.c e : ℝ) ∧ (G.c e : ℝ) ≤ t ∧ G.goodEnd D w γ t e ∧
        ¬ G.joined (G.proj (G.cheapArcs D t)) (G.ends e).1 (G.ends e).2 := by
      obtain ⟨heX,hec,heu,hep⟩ := mem_filter.mp he
      refine ⟨(div_lt_iff₀ hk').mpr (by rw [mul_comm]; exact heu),hec,hep,
        (hlabel e heX).1 t heu.le⟩
    have hst : t/k ≤ t := (div_le_iff₀ hk').mpr (le_mul_of_one_le_right ht hk)
    refine le_trans (sum_le_sum (fun e _ => G.marginalFloor_le_arc w (G.goodOrientation D w γ t e))) ?_
    exact G.mean_orientation_charge hdist hγ.le hst (I t) hsep
  have hI : PriceIntegral.rectangles V (fun t => ∑ e ∈ I t, a e) ≤ PriceIntegral.rectangles V bound := by
    apply sum_le_sum
    intro v hV
    exact mul_le_mul_of_nonneg_left (hpt _ (PriceIntegral.previous_nonneg V v))
      (sub_nonneg.mpr (PriceIntegral.previous_le V (hv v hV)))
  rw [hsum] at hlower
  have hiInt := hlower.trans hI
  have hbound := G.rectangles_orientation_bound hD hdist V hv hk subset_union_left subset_union_right γ
  change PriceIntegral.rectangles V bound = _ at hbound
  rw [hbound] at hiInt
  have hγq : γ * q = (theta h : ℝ) := div_mul_cancel₀ _ hq.ne'
  have hkr : k - 1 = q := by dsimp [k]; ring
  have hchange : 2 * γ * ((k - 1) * G.packingMST D) =
      2 * (theta h : ℝ) * G.packingMST D := by
    rw [hkr,mul_assoc (2 : ℝ),← mul_assoc γ,hγq,mul_assoc]
  rw [hchange] at hiInt
  obtain ⟨hg,hl,hd⟩ := integrated_comparison G h x r w D hs
  have htl := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * k by positivity)
  have htd := mul_le_mul_of_nonneg_left hd hk'.le
  have htm := mul_le_mul_of_nonneg_left hmD (show 0 ≤ 2 * (theta h : ℝ) by positivity)
  have hfloor := G.marginalFloor_gap hs X
  have hε := mul_le_mul_of_nonneg_right (epsilon_le_smallA hs.1 hs.2.1) hz.le
  have hgap := mul_le_mul_of_nonneg_left (hfloor.trans (add_le_add_right hε _)) hq.le
  change q * G.spend x X ≤ _
  dsimp only [k] at hiInt htl htd
  change q * G.spend x X ≤
    (404/100*(theta h : ℝ) + 88*(smallA h : ℝ) + 49*q*smallA h) * G.z x
  linarith only [hiInt,hg,htl,htd,htm,hgap]

end WeightedECSS
