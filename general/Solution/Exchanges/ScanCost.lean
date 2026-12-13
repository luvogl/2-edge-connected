module

public import Solution.Exchanges.ScanForests
import Solution.Parameters
import Mathlib.Tactic

/-! Charge active scan labels to the available components, then add the
costs of the separate passes. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

@[expose] def badEndpoints (D : Arcs G) (w : Mix (Arcs G)) (γ : ℝ) (e : E G) (t : ℝ) : Prop :=
  ∃ S ∈ G.badParts D w γ t, ∃ T ∈ G.badParts D w γ t,
    S ≠ T ∧ (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ T

theorem badEndpoints_card {D : Arcs G} {A R : Edges G} {U : E G → ℝ}
    (hs : G.scan D A U R) (w : Mix (Arcs G)) (γ t : ℝ) :
    (R.filter fun e => (G.c e : ℝ) ≤ t ∧ t < U e ∧ G.badEndpoints D w γ e t).card ≤
      (G.badParts D w γ t).card := by
  let F := R.filter fun e => (G.c e : ℝ) ≤ t ∧ t < U e ∧ G.badEndpoints D w γ e t
  let I := G.badParts D w γ t
  have hI : I ⊆ G.priceParts D t := filter_subset _ _
  apply G.active_subset_card_le hs t (F := F)
    (fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,
      (mem_filter.mp he).2.1,(mem_filter.mp he).2.2.1.le⟩) I hI
  intro C hC
  obtain ⟨hC,hCb⟩ := mem_sdiff.mp hC
  apply (cut_eq_empty_iff G F C).mpr
  intro e he
  obtain ⟨S,hS,T,hT,_,heS,heT⟩ := (mem_filter.mp he).2.2.2
  have noMem (X : Shore G) (hX : X ∈ I) {u : V G} (hu : u ∈ X) : u ∉ C := by
    intro huC
    exact disjoint_left.mp (G.components_disjoint _ C hC X (hI hX)
      (fun heq => hCb (heq.symm ▸ hX))) huC hu
  exact iff_of_false (noMem S hS heS) (noMem T hT heT)

theorem priceParts_full {r : V G} {D : Arcs G} (hD : G.packing r D) {t : ℝ}
    (ht : ∀ p ∈ G.priceSteps, p ≤ t) : G.priceParts D t = {univ} := by
  have he : G.cheapArcs D t = D := filter_eq_self.mpr fun a _ => ht _ (mem_image_of_mem _ (mem_univ a.1))
  have hj := G.packing_proj_joined hD
  have hcomp (v : V G) : G.component (G.proj D) v = univ :=
    eq_univ_of_forall fun u => (mem_component_iff G _ _ _).mpr (hj v u)
  rw [priceParts,he]
  ext C
  rw [mem_components_iff,mem_singleton]
  exact ⟨fun ⟨v,hv⟩ => hv.symm.trans (hcomp v),fun h => ⟨r,(hcomp r).trans h.symm⟩⟩

theorem scan_largest_price {r : V G} {D : Arcs G} (hD : G.packing r D)
    {A R : Edges G} {s : ℝ} (hs : G.scan D A (fun e => (1+s) * G.c e) R) :
    s * (G.price R : ℝ) ≤ G.packingMST D := by
  let U (e : E G) : ℝ := (1+s) * G.c e
  let f (t : ℝ) : ℝ := (((G.priceParts D t).card - 1 : ℕ) : ℝ)
  have hc := G.scan_integrated_charge hs (fun _ _ => True) f (fun _ _ _ _ => Iff.rfl)
    (fun _ _ hv => by simp only [f,priceParts,G.cheapArcs_eq_of_samePrices hv D])
    (fun t _ ht => by simp [f,G.priceParts_full hD ht]) (fun t => ?_)
  · have he (e : E G) (he : e ∈ R) :
        G.priceLength (G.c e) (U e) (fun _ => True) = s * G.c e := by
      rw [G.priceLength_unrestricted (by exact_mod_cast G.nonneg e) (hs.1 e (G.scan_subset hs he)).2]
      change (1 + s) * (G.c e : ℝ) - (G.c e : ℝ) = _
      ring
    have hsum : (∑ e ∈ R, G.priceLength (G.c e) (U e) (fun _ => True)) = s * (G.price R : ℝ) := by
      rw [price,Rat.cast_sum,mul_sum]
      exact sum_congr rfl he
    change (∑ e ∈ R, G.priceLength (G.c e) (U e) (fun _ => True)) ≤ _ at hc
    rw [hsum] at hc
    rw [G.packingMST_integral D (by have := r.isLt; omega) (G.packing_proj_joined hD)]
    exact hc
  · let F := R.filter (fun e => (G.c e : ℝ) ≤ t ∧ t < U e ∧ True)
    have hF : F ⊆ G.active U R t := by
      intro e he
      obtain ⟨he,hp,hu,_⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨he,hp,hu.le⟩
    have hcount := G.active_subset_card hs t hF
    have hpos : 0 < (G.components (G.proj (G.cheapArcs D t) ∪ F)).card :=
      card_pos.mpr ⟨_,(mem_components_iff G _ _).mpr ⟨r,rfl⟩⟩
    have hle : F.card ≤ (G.priceParts D t).card - 1 := by omega
    have hc : (F.card : ℝ) ≤ f t := by
      dsimp only [f]
      exact_mod_cast hle
    simpa [F,U] using hc

theorem badParts_full {r : V G} {D : Arcs G} (hD : G.packing r D) (w : Mix (Arcs G))
    {γ t : ℝ} (hγ : 0 ≤ γ) (ht : ∀ p ∈ G.priceSteps, p ≤ t) : G.badParts D w γ t = ∅ := by
  have hp := G.priceParts_full hD ht
  have he (Y : Arcs G) : G.touched D Y t = ∅ := by
    simp [touched,hp,cut]
  simp [badParts,he,mean_const,hγ.not_gt]

theorem scan_small_price {r : V G} {D : Arcs G} {R : Edges G}
    {h : ℚ} {x : Point G} {w : Mix (Arcs G)} {j : ℕ}
    (hstop : G.atStop h x r w D) (hj : j < mSteps h)
    (hs : G.scan D (G.scanLabels h D w j) (G.scanUpper h j) R)
    (hspos : 0 < stepRatio h j) (hθ : 0 < (theta h : ℝ)) :
    (G.price R : ℝ) ≤ 20 * (smallA h : ℝ) * G.z x / (theta h : ℝ) := by
  let s := stepRatio h j
  let γ : ℝ := (theta h : ℝ) / s
  have hγ : 0 < γ := div_pos hθ hspos
  have hbound := G.scan_integrated_charge hs (G.badEndpoints D w γ)
    (fun t => ((G.badParts D w γ t).card : ℝ))
    (fun e u v h => by rw [badEndpoints,badEndpoints,G.badParts_eq_of_samePrices h])
    (fun u v h => by rw [G.badParts_eq_of_samePrices h])
    (fun t _ ht => by simp [G.badParts_full hstop.2.2.2.2.1 w hγ.le ht])
    (fun t => by exact_mod_cast G.badEndpoints_card hs w γ t)
  have hR : (s / 2) * (G.price R : ℝ) ≤
      ∑ e ∈ R, G.priceLength (G.c e) (G.scanUpper h j e) (G.badEndpoints D w γ e) := by
    rw [price,Rat.cast_sum,mul_sum]
    apply sum_le_sum
    intro e he
    have hel := G.scan_subset hs he
    rw [scanLabels,ite_eq_right hj.ne] at hel
    have hc := (mem_filter.mp hel).2
    change s * (G.c e : ℝ) / 2 ≤
      G.priceLength (G.c e) (G.scanUpper h j e) (G.badEndpoints D w γ e) at hc
    linarith only [hc]
  have hle := hR.trans (hbound.trans ((few_bad_parts G h x r w D hstop γ hγ).2.1.trans
    (few_bad_parts G h x r w D hstop γ hγ).2.2))
  apply (le_div_iff₀ hθ).mpr
  have hrw : 10 * (smallA h : ℝ) / γ * G.z x =
      10 * (smallA h : ℝ) * s * G.z x / (theta h : ℝ) := by
    rw [show γ = (theta h : ℝ) / s from rfl,div_div_eq_mul_div,div_mul_eq_mul_div]
  rw [hrw] at hle
  have := (le_div_iff₀ hθ).mp hle
  exact (mul_le_mul_iff_right₀ hspos).mp (by nlinarith only [this])

theorem price_union_le (A B : Edges G) : G.price (A ∪ B) ≤ G.price A + G.price B := by
  have hs := sum_union_inter (s₁ := A) (s₂ := B) (f := G.c)
  have hn : 0 ≤ ∑ e ∈ A ∩ B, G.c e := sum_nonneg fun e _ => G.nonneg e
  unfold price
  linarith

theorem price_biUnion_le {ι : Type} (S : Finset ι) (F : ι → Edges G) :
    G.price (S.biUnion F) ≤ ∑ i ∈ S, G.price (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [price]
  | @insert i S hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (G.price_union_le _ _).trans (add_le_add_right ih _)

end Graph

open Graph

theorem stepRatio_pos {h : ℚ} (hh : 0 < h) (j : ℕ) : 0 < stepRatio h j := by
  have hr : 0 < (h : ℝ) := by exact_mod_cast hh
  unfold stepRatio
  positivity

theorem theta_pos {h : ℚ} (hh : 0 < h) (hh' : h ≤ 1/100) : 0 < (theta h : ℝ) := by
  have hm := mSteps_pos hh hh'
  have hr : 0 < (h : ℝ) := by exact_mod_cast hh
  unfold theta
  push_cast
  positivity

private theorem scan_budget {h : ℚ} (hh : 0 < h) (hh' : h ≤ 1/100) :
    101/100 / stepRatio h (mSteps h) + 20*mSteps h*(smallA h : ℝ)/theta h ≤
      (404/100000 + 2/1000)*(h : ℝ)^2 := by
  have hr : 0 < (h : ℝ) := by exact_mod_cast hh
  have hm : 0 < (mSteps h : ℝ) := by exact_mod_cast mSteps_pos hh hh'
  have hpow : 250 / (h : ℝ)^3 ≤ (2:ℝ)^(mSteps h) := by
    have ha := Nat.le_pow_clog (show 1 < 2 by decide) ⌈250 / h^3⌉₊
    have hb : (250 / h^3 : ℚ) ≤ (2:ℚ)^(mSteps h) := by
      refine (Nat.le_ceil _).trans ?_
      unfold mSteps
      exact_mod_cast ha
    exact_mod_cast hb
  have hden : 250 ≤ stepRatio h (mSteps h) * (h : ℝ)^2 := by
    have hp := (div_le_iff₀ (pow_pos hr 3)).mp hpow
    unfold stepRatio
    convert hp using 1
    ring
  have ha : 101/100 / stepRatio h (mSteps h) ≤ (404/100000)*(h : ℝ)^2 := by
    apply (div_le_iff₀ (stepRatio_pos hh _)).mpr
    nlinarith only [hden]
  have hb : 20*mSteps h*(smallA h : ℝ)/theta h = (2/1000)*(h : ℝ)^2 := by
    unfold smallA theta
    push_cast
    field_simp
    ring
  rw [hb,add_mul]
  exact add_le_add_left ha _

/-- Each pass is independent. The integral bound applies to every order
that respects that pass's upper endpoints. -/
theorem scan_cost (G : Graph) (h : ℚ) (x : Point G) (r : V G)
    (w : Mix (Arcs G)) (D : Arcs G) (hs : G.atStop h x r w D) :
    (∃ R, G.allScans h D w R) ∧ ∀ R, G.allScans h D w R →
      let m := mSteps h
      let z := G.z x
      let b := (101/100 / stepRatio h m + 20*m*(smallA h : ℝ)/theta h)*z
      let b' := (404/100000 + 2/1000)*(h : ℝ)^2*z
      stepRatio h m * G.price (R m) ≤ G.packingMST D ∧
      (∀ j < m, (G.price (R j) : ℝ) ≤ 20*(smallA h : ℝ)*z/theta h) ∧
      (G.price (G.extraLabels h R) : ℝ) ≤ b ∧ b ≤ b' ∧ b' < 7/1000*(h : ℝ)^2*z := by
  have hdata := hs
  obtain ⟨hh,hh',hx,_,hD,_,_,_,hmD,_,_⟩ := hdata
  have hz := hx.2.2.2.2
  have hr (j : ℕ) := stepRatio_pos hh j
  constructor
  · have hex (j : ℕ) : ∃ R, G.scan D (G.scanLabels h D w j) (G.scanUpper h j) R := by
      apply G.exists_scan
      intro e he
      have hel : e ∈ G.links := by
        by_cases hj : j = mSteps h
        · simpa [scanLabels,hj] using he
        · rw [scanLabels,ite_eq_right hj] at he
          exact (mem_filter.mp he).1
      have hp : 0 < G.c e := (G.nonneg e).lt_of_ne (G.mem_links_iff e |>.mp hel).symm
      refine ⟨hp,?_⟩
      have hpr : 0 ≤ (G.c e : ℝ) := by exact_mod_cast hp.le
      unfold scanUpper
      nlinarith [mul_nonneg (hr j).le hpr]
    exact ⟨fun j => (hex j).choose,fun j _ => (hex j).choose_spec⟩
  · intro R hR
    let m := mSteps h
    let z := G.z x
    have hlast : stepRatio h m * (G.price (R m) : ℝ) ≤ G.packingMST D :=
      G.scan_largest_price hD (hR m le_rfl)
    have hsmall (j : ℕ) (hj : j < m) :
        (G.price (R j) : ℝ) ≤ 20*(smallA h : ℝ)*z/theta h :=
      G.scan_small_price hs hj (hR j hj.le) (hr _) (theta_pos hh hh')
    refine ⟨hlast,hsmall,?_,mul_le_mul_of_nonneg_right (scan_budget hh hh') hz.le,?_⟩
    · have htot : (G.price (G.extraLabels h R) : ℝ) ≤
          ∑ i ∈ range (m+1), (G.price (R i) : ℝ) := by
        have hfree : G.price G.free = 0 := sum_eq_zero fun e he => (G.mem_free_iff e).mp he
        have h := G.price_union_le G.free ((range (m+1)).biUnion R)
        rw [hfree,zero_add] at h
        have hi := h.trans (G.price_biUnion_le (range (m+1)) R)
        exact_mod_cast hi
      have hsum : (∑ i ∈ range m, (G.price (R i) : ℝ)) ≤
          (m : ℝ) * (20 * (smallA h : ℝ) * z / (theta h : ℝ)) := by
        simpa using sum_le_sum (fun j hj => hsmall j (mem_range.mp hj))
      have hlast' : (G.price (R m) : ℝ) ≤ (101/100 * z)/stepRatio h m :=
        (le_div_iff₀ (hr m)).mpr (by rw [mul_comm]; exact hlast.trans hmD)
      rw [sum_range_succ] at htot
      calc
        _ ≤ _ := htot
        _ ≤ (m : ℝ) * (20 * (smallA h : ℝ) * z / (theta h : ℝ)) +
              (101/100 * z)/stepRatio h m := add_le_add hsum hlast'
        _ = _ := by ring
    · have hpos : 0 < (h : ℝ)^2 * z := mul_pos
        (pow_pos (by exact_mod_cast hh) _) hz
      nlinarith only [hpos]

end WeightedECSS
