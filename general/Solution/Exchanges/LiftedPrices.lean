module

public import Solution.Exchanges.AboveRatio
import Solution.Optimization.Bottlenecks
import Solution.Optimization.SpanningTree
import Solution.Graph.ForestPaths
import Solution.Parameters
import Mathlib.Tactic

/-! Raise the original prices to the path bottlenecks of the enlarged
minimum tree. The new prices preserve this tree and its price. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

@[expose] def liftedPrices (T : Edges G) : Guide G := fun e => max (G.c e) (G.bottleneck T e)

theorem liftedPrices_eq_of_mem {T : Edges G} {e : E G} (he : e ∈ T) :
    G.liftedPrices T e = G.c e := by
  apply max_eq_left
  exact_mod_cast G.bottleneck_le_label he

theorem liftedPrices_input_price (T : Edges G) (e : E G) :
    ∃ f, G.liftedPrices T e = G.c f := by
  let S := insert 0 ((G.route T e).image G.c)
  have he : G.bottleneck T e ∈ S := max'_mem _ (insert_nonempty _ _)
  by_cases h : G.bottleneck T e ≤ G.c e
  · exact ⟨e,max_eq_left h⟩
  · have hb : G.bottleneck T e ≠ 0 :=
      fun hzero => h (hzero.symm ▸ G.nonneg e)
    obtain ⟨f,_,hf⟩ := mem_image.mp ((mem_insert.mp he).resolve_left hb)
    exact ⟨f,(max_eq_right (le_of_not_ge h)).trans hf.symm⟩

theorem liftedPrices_admissible {T : Edges G} (ht : G.treeFor T) :
    G.admissible (G.liftedPrices T) := by
  refine ⟨fun e he => (G.liftedPrices_eq_of_mem (ht.2 he)).trans ((G.mem_free_iff e).mp he),?_⟩
  exact fun e _ => ⟨le_max_left _ _,G.liftedPrices_input_price T e⟩

theorem liftedPrices_mst {T : Edges G} (hT : G.tree T) (hn : 0 < G.n) :
    G.mst (G.liftedPrices T) = (G.price T : ℝ) := by
  let d := realPoint (G.liftedPrices T)
  have hd (e : E G) : 0 ≤ d e := by
    change (0 : ℝ) ≤ (G.liftedPrices T e : ℝ)
    exact_mod_cast (G.nonneg e).trans (le_max_left (G.c e) (G.bottleneck T e))
  have hs (w : ℝ) (e : E G) (he : e ∈ (univ : Edges G).filter (fun f => d f ≤ w)) :
      G.joined (T.filter (fun f => d f ≤ w)) (G.ends e).1 (G.ends e).2 := by
    have hc := (path_connected G hT.1 (hT.2 (G.ends e).1 (G.ends e).2)).1
    apply joined_mono G _ hc
    intro f hf
    have hfT := path_subset G T _ _ hf
    have hfB : G.c f ≤ G.bottleneck T e :=
      le_max' _ _ (mem_insert_of_mem (mem_image_of_mem G.c hf))
    refine mem_filter.mpr ⟨hfT,?_⟩
    have hfd : d f = (G.c f : ℝ) := by simp [d,realPoint,G.liftedPrices_eq_of_mem hfT]
    rw [hfd]
    have hfe : (G.c f : ℝ) ≤ d e := by
      change (G.c f : ℝ) ≤ (G.liftedPrices T e : ℝ)
      exact_mod_cast hfB.trans (le_max_right (G.c e) _)
    exact hfe.trans (mem_filter.mp he).2
  obtain ⟨S,_,hS,hmin,htail⟩ :=
    G.exists_minimum_price_tree univ d hd hn (fun u v => joined_mono G (subset_univ T) (hT.2 u v))
  have hprices (e : E G) : d e ∈ G.priceSteps := by
    obtain ⟨f,hf⟩ := G.liftedPrices_input_price T e
    exact mem_image.mpr ⟨f,mem_univ f,by simp [d,realPoint,hf]⟩
  have heq : G.mass d T = G.mass d S := by
    rw [G.mass_priceIntegral d T _ G.priceSteps_nonneg (fun e _ => hprices e),
      G.mass_priceIntegral d S _ G.priceSteps_nonneg (fun e _ => hprices e)]
    simp_rw [htail,G.card_price_tail d hT hn (subset_univ T) _ (hs _)]
  have he (A : Edges G) : G.mass d A = (G.cost (G.liftedPrices T) A : ℝ) := by
    simp [d,realPoint,mass,cost,Rat.cast_sum]
  have hTe : G.mass d T = (G.price T : ℝ) := by
    rw [he,price,cost,Rat.cast_sum,Rat.cast_sum]
    exact sum_congr rfl fun e he => by rw [G.liftedPrices_eq_of_mem he]
  apply IsLeast.csInf_eq
  refine ⟨⟨T,hT,hTe.symm.trans (he T)⟩,?_⟩
  rintro _ ⟨A,hA,rfl⟩
  rw [← hTe,heq,← he]
  exact hmin A (subset_univ A) hA

theorem liftedPrices_max_ratio {h : ℚ} {D : Arcs G} {w : Mix (Arcs G)}
    {R : ℕ → Edges G} (hR : G.allScans h D w R) {T : Edges G} (ht : G.treeFor T)
    (hi : T ⊆ G.proj D ∪ G.extraLabels h R)
    (hm : ∀ S ⊆ G.proj D ∪ G.extraLabels h R, G.tree S → G.price T ≤ G.price S)
    (hq : 0 ≤ stepRatio h (mSteps h)) (e : E G) :
    (G.liftedPrices T e : ℝ) ≤ (1 + stepRatio h (mSteps h)) * G.c e := by
  let m := mSteps h
  have hp : (0 : ℝ) ≤ G.c e := by exact_mod_cast G.nonneg e
  have ho : (G.c e : ℝ) ≤ G.scanUpper h m e := by
    unfold scanUpper
    nlinarith only [mul_nonneg hq hp]
  rw [liftedPrices,Rat.cast_max,max_le_iff]
  refine ⟨ho,?_⟩
  by_cases he : e ∈ G.free
  · exact (G.bottleneck_le_label (ht.2 he)).trans ho
  · have heL : e ∈ G.links := by
      exact (G.mem_links_iff e).mpr (fun h => he ((G.mem_free_iff e).mpr h))
    have hj := (scan_invariants G D _ _ _ (hR m le_rfl)).1 e (by simpa [scanLabels,m] using heL)
    refine G.minimum_tree_bottleneck hi ht.1 hm (hp.trans ho) e (joined_mono G ?_ hj)
    apply filter_subset_filter
    apply union_subset_union Subset.rfl
    intro f hf
    exact mem_union_right _ (mem_biUnion.mpr ⟨m,mem_range.mpr (Nat.lt_succ_self _),hf⟩)

end Graph

open Graph

private theorem sum_doubling (h : ℝ) (m : ℕ) :
    h + (∑ j ∈ range m, (2:ℝ)^j * h) = (2:ℝ)^m*h := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,← add_assoc,ih,pow_succ]; ring

private theorem doubling_charge {a : ℝ} (ha : 0 ≤ a) (m : ℕ) {y : ℝ}
    (hy : y ≤ (2:ℝ)^m * a) :
    y ≤ a + ∑ j ∈ range m, if (2:ℝ)^j*a < y then (2:ℝ)^j*a else 0 := by
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    by_cases h : (2:ℝ)^m * a < y
    · have he : (∑ j ∈ range (m+1), if (2:ℝ)^j*a < y then (2:ℝ)^j*a else 0) =
          ∑ j ∈ range (m+1), (2:ℝ)^j*a := by
        apply sum_congr rfl
        intro j hj
        have hle : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [ite_eq_left ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle) ha).trans_lt h)]
      rwa [he,sum_doubling]
    · rw [sum_range_succ,ite_eq_right h,add_zero]
      exact ih (le_of_not_gt h)

private theorem largest_ratio_bound {h : ℚ} (hh : 0 < h) (hh' : h ≤ 1/100) :
    stepRatio h (mSteps h) ≤ 500 / (h : ℝ)^2 := by
  let m := mSteps h
  have hpos := mSteps_pos hh hh'
  have hpow : 2^(m-1) < ⌈250 / h^3⌉₊ := Nat.pow_lt_of_lt_clog (by change m-1 < m; omega)
  have hpow' : (2:ℚ)^(m-1) < 250 / h^3 :=
    by exact_mod_cast (Nat.lt_ceil.mp hpow : ((2^(m-1) : ℕ) : ℚ) < 250 / h^3)
  have hp : (2:ℝ)^(m-1) < 250 / (h : ℝ)^3 := by exact_mod_cast hpow'
  have hr : 0 < (h : ℝ) := by exact_mod_cast hh
  have hm : m = (m-1)+1 := by change 0 < m at hpos; omega
  apply (le_div_iff₀ (pow_pos hr 2)).mpr
  change (2:ℝ)^m * (h : ℝ) * (h : ℝ)^2 ≤ 500
  have hp' := (lt_div_iff₀ (pow_pos hr 3)).mp hp
  conv_lhs => rw [hm,pow_succ]
  linarith only [hp', show (2:ℝ)^(m-1) * 2 * (h : ℝ) * (h : ℝ)^2 =
    2 * ((2:ℝ)^(m-1) * (h : ℝ)^3) by ring]

private theorem ratio_budget {h : ℚ} (hh : 0 < h) (hh' : h ≤ 1/100) :
    (∑ j ∈ range (mSteps h), (404/100*(theta h : ℝ) + 88*(smallA h : ℝ) +
      49*stepRatio h j*smallA h)) ≤ (h : ℝ) := by
  let m := mSteps h
  let H := (h : ℝ)
  have hr : 0 < H := by dsimp [H]; exact_mod_cast hh
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast mSteps_pos hh hh'
  have h₁ : (m : ℝ) * (theta h : ℝ) = H / 10 := by
    unfold theta
    push_cast
    have hm : (m : ℝ) ≠ 0 := by linarith
    change (m : ℝ) * (H / (10 * m)) = _
    field_simp
  have ha : (0 : ℝ) ≤ (smallA h : ℝ) := by
    unfold smallA
    push_cast
    change 0 ≤ H^3 / (10^5*(m : ℝ)^2)
    positivity
  have h₂ : (m : ℝ) * (smallA h : ℝ) ≤ H / 100000 := by
    have hsq : H ^ 2 ≤ 1 := pow_le_one₀ hr.le
      (by dsimp [H]; exact_mod_cast hh'.trans (by norm_num : (1/100 : ℚ) ≤ 1))
    have hthree : H ^ 3 ≤ H := by nlinarith [mul_le_mul_of_nonneg_left hsq hr.le]
    have hm : (0 : ℝ) < m := by linarith
    unfold smallA
    push_cast
    change (m : ℝ) * (H^3 / (10^5*(m : ℝ)^2)) ≤ _
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (mul_pos (by norm_num) (pow_pos hm 2))).mpr
    have h₃ := mul_le_mul_of_nonneg_left hthree hm.le
    have h₄ := mul_le_mul_of_nonneg_left hmr (show 0 ≤ H * m by positivity)
    nlinarith only [h₃,h₄]
  have h₃ : stepRatio h m * (smallA h : ℝ) ≤ H / 200 := by
    refine (mul_le_mul_of_nonneg_right (largest_ratio_bound hh hh') ha).trans ?_
    have hm : (0 : ℝ) < m := by linarith
    unfold smallA
    push_cast
    change (500 / H^2) * (H^3 / (10^5 * (m : ℝ)^2)) ≤ H / 200
    have he : (500 / H^2) * (H^3 / (10^5 * (m : ℝ)^2)) = (H/200) / (m : ℝ)^2 := by
      field_simp
      norm_num
    rw [he]
    exact div_le_self (by positivity) (one_le_pow₀ hmr)
  have hrsum : (∑ j ∈ range m, stepRatio h j) ≤ stepRatio h m := by
    have he := sum_doubling H m
    change H + (∑ j ∈ range m, (2:ℝ)^j * H) = _ at he
    change (∑ j ∈ range m, (2:ℝ)^j * H) ≤ (2:ℝ)^m * H
    linarith only [he,hr]
  have hs₃ := (mul_le_mul_of_nonneg_right hrsum ha).trans h₃
  change (∑ j ∈ range m, _) ≤ H
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← sum_mul,← mul_sum]
  nlinarith only [h₁,h₂,hs₃,hr]

namespace Graph

variable (G : Graph)

theorem liftedPrices_guide_bound {h : ℚ} {x : Point G} {r : V G} {w : Mix (Arcs G)} {D : Arcs G}
    (hs : G.atStop h x r w D) {R : ℕ → Edges G} (hR : G.allScans h D w R)
    {T : Edges G} (ht : G.treeFor T) (hi : T ⊆ G.proj D ∪ G.extraLabels h R)
    (hm : ∀ S ⊆ G.proj D ∪ G.extraLabels h R, G.tree S → G.price T ≤ G.price S)
    (hc : (1 - (h : ℝ))*G.z x < G.price T) :
    G.dot (G.liftedPrices T) x ≤ (1 + 2*(h : ℝ))*G.z x := by
  let m := mSteps h
  let H := (h : ℝ)
  let d := G.liftedPrices T
  have hH : 0 < H := by dsimp [H]; exact_mod_cast hs.1
  have hz := hs.2.2.1.2.2.2.2
  have hx (e : E G) : 0 ≤ x e := (hs.2.2.1.2.2.2.1.1.1 e).1
  have hinc (e : E G) : (d e : ℝ) - G.c e ≤
      H * G.c e + ∑ j ∈ range m, if e ∈ G.ratioExcess h T j then stepRatio h j * G.c e else 0 := by
    have hp : (0 : ℝ) ≤ G.c e := by exact_mod_cast G.nonneg e
    have he := G.liftedPrices_max_ratio hR ht hi hm (stepRatio_pos hs.1 m).le e
    have hstep (j : ℕ) : (2:ℝ)^j * (H * G.c e) = stepRatio h j * G.c e := by
      simp only [stepRatio,H,mul_assoc]
    have hy : (d e : ℝ) - G.c e ≤ (2:ℝ)^m * (H * G.c e) := by
      rw [hstep m]
      linarith only [he]
    convert doubling_charge (mul_nonneg hH.le hp) m hy using 1
    congr 1
    apply sum_congr rfl
    intro j _
    rw [hstep j]
    have hj : e ∈ G.ratioExcess h T j ↔ stepRatio h j * (G.c e : ℝ) < (d e : ℝ) - G.c e := by
      have hnon := mul_nonneg (stepRatio_pos hs.1 j).le hp
      simp only [ratioExcess,scanUpper,d,liftedPrices,Rat.cast_max]
      rw [lt_sub_iff_add_lt,lt_max_iff]
      have hnp : ¬stepRatio h j * (G.c e : ℝ) + G.c e < G.c e := by linarith
      simp only [hnp,false_or]
      ring_nf
      simp
    simp only [hj]
  let charge (j : ℕ) (e : E G) : ℝ :=
    if e ∈ G.ratioExcess h T j then stepRatio h j * G.c e * x e else 0
  have hsum : G.dot d x - G.z x ≤ H * G.z x +
      ∑ j ∈ range m, stepRatio h j * G.spend x (G.ratioExcess h T j) := by
    calc
      _ = ∑ e, ((d e : ℝ) - G.c e) * x e := by simp [dot,z,spend,sub_mul,sum_sub_distrib]
      _ ≤ ∑ e, (H * ((G.c e : ℝ) * x e) + (∑ j ∈ range m, charge j e)) := by
        apply sum_le_sum
        intro e _
        simpa [add_mul,sum_mul,ite_mul,charge,mul_assoc] using
          mul_le_mul_of_nonneg_right (hinc e) (hx e)
      _ = _ := by
        rw [sum_add_distrib,← mul_sum,sum_comm]
        congr 1
        apply sum_congr rfl
        intro j _
        simp only [spend,charge,mul_sum,mul_assoc,← sum_filter,filter_mem_eq_inter,univ_inter]
  have hal := above_ratio G h x r w D hs R hR T ht hi hm hc
  have htotal : (∑ j ∈ range m, stepRatio h j * G.spend x (G.ratioExcess h T j)) ≤ H * G.z x := by
    refine (sum_le_sum (fun j hj => hal j (mem_range.mp hj))).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (ratio_budget hs.1 hs.2.1) hz.le
  change G.dot d x ≤ (1 + 2*H)*G.z x
  linarith only [hsum,htotal]

end Graph
end WeightedECSS
