module

public import Solution.Ascending.GridRange
import Mathlib.Tactic

/-! The phase average supplies a good grid. Snapping and trimming keep
its price bound while restricting the search to encoded breakpoints. -/

public section
noncomputable section
open Finset MeasureTheory Set intervalIntegral
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem phaseScale_strictMono : StrictMono G.phaseScale := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [G.phaseScale_succ]
  exact lt_mul_of_one_lt_right (G.phaseScale_pos i) qGrid_gt_one

theorem grid_of_breakpoint {d : Guide G} (hd : G.admissible d)
    {b : ℚ} (hb : b ∈ G.phaseBreakpoints d G.phaseScales) {p : Grid} (hp : p.phase = b)
    (hbands : G.bands d p) {offset : ℕ} (htop : ∀ i < p.count, p.top i = b*G.phaseScale (offset+i+1)) :
    G.grid d p := by
  obtain ⟨hb1,hbq,hbreak⟩ := G.phaseBreakpoints_mem hb
  refine ⟨hbands,?_⟩
  rcases hbreak with h | ⟨e,t,ht,hb⟩
  · exact Or.inl (hp.trans h)
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have hb0 : 0 < b := zero_lt_one.trans_le hb1
    have he : d e = b*G.phaseScale j := ((eq_div_iff (G.phaseScale_pos j).ne').mp hb).symm
    have hepos : 0 < d e := he.symm ▸ mul_pos hb0 (G.phaseScale_pos j)
    have heL : e ∈ G.links := (G.mem_links_iff e).mpr fun h =>
      hepos.ne' (hd.1 e ((G.mem_free_iff e).mpr h))
    obtain ⟨i,hi,hei⟩ := hbands.2.2.2.2.2 e heL
    obtain ⟨hl,hr⟩ := (mem_filter.mp hei).2
    rw [htop i hi,he] at hl hr
    rw [G.phaseScale_succ (offset+i),← mul_assoc,mul_div_cancel_right₀ _ (zero_lt_one.trans qGrid_gt_one).ne'] at hl
    have h₁ := G.phaseScale_strictMono.lt_iff_lt.mp (lt_of_mul_lt_mul_left hl hb0.le)
    have h₂ := G.phaseScale_strictMono.le_iff_le.mp (le_of_mul_le_mul_left hr hb0)
    have hj' : j = offset+i+1 := by omega
    exact Or.inr ⟨i,hi,e,(htop i hi).trans (hj' ▸ he).symm⟩

theorem trimmed_grid {d : Guide G} {x : Point G} (hx : G.context x) (hd : G.admissible d)
    {b : ℚ} (hb : b ∈ G.phaseBreakpoints d G.phaseScales) :
    ∃ p : Grid, p.phase = b ∧ G.grid d p ∧ ∃ offset : ℕ, offset+p.count ≤ G.phaseBandCount ∧
      ∀ i < p.count, p.top i = b*G.phaseScale (offset+i+1) := by
  obtain ⟨hb1,hbq,_⟩ := G.phaseBreakpoints_mem hb
  obtain ⟨p,hp,hbands,offset,hoff,htop⟩ := G.trimmed_bands hx hd hb1 hbq
  exact ⟨p,hp,G.grid_of_breakpoint hd hb hp hbands htop,offset,hoff,htop⟩

theorem grid_excess_le_phaseExcess {d : Guide G} {x : Point G} (hx : G.context x)
    {p : Grid} (hp : G.bands d p) {offset : ℕ} (h : offset+p.count ≤ G.phaseBandCount)
    (htop : ∀ i < p.count, p.top i = p.phase*G.phaseScale (offset+i+1)) :
    G.excessD d p x ≤ phaseExcess (G.priceExcess d x) (qGrid : ℝ)
      (G.phaseScale 0 : ℝ) G.phaseBandCount (p.phase : ℝ) := by
  let f := G.priceExcess d x
  let S (i : ℕ) := (p.phase : ℝ) * (G.phaseScale i : ℝ) * (qGrid : ℝ) * f ((p.phase : ℝ) * (G.phaseScale i : ℝ))
  have hn : 0 < G.n := by have := hx.1; omega
  have he (i : ℕ) (hi : i < p.count) : (p.top i : ℝ)*G.bandExcess d p x i = S (offset+i) := by
    have hprice : p.top i/qGrid = p.phase*G.phaseScale (offset+i) := by
      rw [htop i hi,G.phaseScale_succ,← mul_assoc,mul_div_cancel_right₀ _ (zero_lt_one.trans qGrid_gt_one).ne']
    rw [← G.priceExcess_at_grid hn,hprice]
    simp only [S,htop i hi,G.phaseScale_succ,Rat.cast_mul]
    ring
  have hsum : G.excessD d p x = ∑ j ∈ (range p.count).image (fun i => offset+i), S j := by
    unfold excessD
    rw [sum_image (by intro _ _ _ _ h; exact Nat.add_left_cancel h)]
    exact sum_congr rfl fun i hi => he i (mem_range.mp hi)
  have hsub : (range p.count).image (fun i => offset+i) ⊆ range G.phaseBandCount := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (by have := mem_range.mp hi; omega)
  have hnon (i : ℕ) : 0 ≤ S i := by
    have hp0 : (0 : ℝ) ≤ p.phase := by exact_mod_cast (zero_le_one.trans hp.1)
    have hsc : (0 : ℝ) ≤ G.phaseScale i := by exact_mod_cast (G.phaseScale_pos i).le
    have hq : (0 : ℝ) ≤ qGrid := by exact_mod_cast (zero_lt_one.trans qGrid_gt_one).le
    exact mul_nonneg (mul_nonneg (mul_nonneg hp0 hsc) hq) (G.priceExcess_nonneg hx.2.2.2.1.1 _)
  rw [hsum]
  have hle := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnon i)
  apply hle.trans_eq
  unfold phaseExcess
  apply sum_congr rfl
  intro i _
  have he : (G.phaseScale i : ℝ) = (G.phaseScale 0 : ℝ)*(qGrid : ℝ)^i := by
    rw [← Rat.cast_pow,← Rat.cast_mul,← G.phaseScale_as_power i]
  simp only [S,f,he]

theorem exists_good_phase {d : Guide G} {x : Point G} (hx : G.context x) (hd : G.admissible d) :
    ∃ b ∈ G.phaseBreakpoints d G.phaseScales,
      phaseExcess (G.priceExcess d x) (qGrid : ℝ) (G.phaseScale 0 : ℝ) G.phaseBandCount (b : ℝ) ≤
        10^41*(G.dot d x - G.mst d) := by
  let q := (qGrid : ℝ)
  let base := (G.phaseScale 0 : ℝ)
  let n := G.phaseBandCount
  let M := (G.phaseScale n : ℝ)
  let f := G.priceExcess d x
  have h0 : 0 < G.n := by have := hx.1; omega
  have hbox := hx.2.2.2.1.1
  have hnneg (e : E G) : 0 ≤ d e := by
    by_cases he : e ∈ G.free
    · simp [hd.1 e he]
    · exact (G.nonneg e).trans ((hd.2 e (mem_sdiff.mpr ⟨mem_univ _,he⟩)).1)
  have hq : 1 < q := by change (1 : ℝ) < qGrid; exact_mod_cast qGrid_gt_one
  have hb : 0 < base := by change (0 : ℝ) < G.phaseScale 0; exact_mod_cast G.phaseScale_pos 0
  have hM : base*q^n = M := by rw [show M = (G.phaseScale n : ℝ) from rfl,G.phaseScale_as_power n,Rat.cast_mul,Rat.cast_pow]
  have hMt (e : E G) : (d e : ℝ) ≤ M := by
    change (d e : ℝ) ≤ G.phaseScale G.phaseBandCount
    by_cases he : e ∈ G.free
    · rw [hd.1 e he,Rat.cast_zero]
      exact_mod_cast (G.phaseScale_pos _).le
    · have h := (G.phaseScale_range hd (b := 1) le_rfl qGrid_gt_one
        (mem_sdiff.mpr ⟨mem_univ _,he⟩)).2
      rw [one_mul] at h
      exact_mod_cast h
  have hbaseM : base ≤ M := by
    rw [← hM]
    exact le_mul_of_one_le_right hb.le (one_le_pow₀ hq.le)
  have hi := G.priceExcess_integrable hbox h0 hnneg
  have hn := G.priceExcess_nonneg (d := d) hbox
  have hintegral := G.integral_priceExcess_eq hbox h0 hnneg hMt
  have horig : 0 ≤ G.dot d x - G.mst d := by
    rw [← hintegral]
    exact integral_nonneg_of_forall (hb.le.trans hbaseM) hn
  have hle : (∫ t in base..base*q^n, f t) ≤ G.dot d x - G.mst d := by
    rw [hM,← hintegral]
    exact integral_mono_interval hb.le hbaseM le_rfl (ae_of_all _ hn) (hi _ _)
  obtain ⟨θ,hθ,hcost⟩ := exists_small_phase f hn hi hq hb n
  have ht : θ ∈ Ico 1 (qGrid : ℝ) := ⟨hθ.1.le,hθ.2⟩
  obtain ⟨b,hbph,hbθ,hsnap⟩ := G.phaseSnap (d := d) (scales := G.phaseScales)
    (fun s hs => by obtain ⟨i,_,rfl⟩ := mem_image.mp hs; exact G.phaseScale_pos i) ht
  have hs : phaseExcess f q base n (b : ℝ) ≤ phaseExcess f q base n θ := by
    unfold phaseExcess
    apply sum_le_sum
    intro j hj
    have hsc : (0 : ℝ) < G.phaseScale j := by exact_mod_cast G.phaseScale_pos j
    have hc : base*q^j = (G.phaseScale j : ℝ) := by
      rw [G.phaseScale_as_power,Rat.cast_mul,Rat.cast_pow]
    have hj' : G.phaseScale j ∈ G.phaseScales := mem_image.mpr ⟨j,mem_range.mpr
      ((mem_range.mp hj).trans (Nat.lt_succ_self _)),rfl⟩
    rw [hc,show f ((b : ℝ)*(G.phaseScale j : ℝ)) = f (θ*(G.phaseScale j : ℝ)) from
      G.priceExcess_mul_snap (fun e => hsnap e _ hj')]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbθ hsc.le) (zero_lt_one.trans hq).le) (hn _)
  have hnum : q^2/(q-1) ≤ (10^41 : ℝ) := by
    change ((qGrid : ℝ)^2 / ((qGrid : ℝ)-1)) ≤ 10^41
    norm_num [qGrid]
  have hlast : q^2*(∫ t in base..base*q^n, f t)/(q-1) ≤ 10^41*(G.dot d x - G.mst d) := by
    rw [mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_left hle (div_nonneg (sq_nonneg _) (sub_pos.mpr hq).le)).trans
      (mul_le_mul_of_nonneg_right hnum horig)
  exact ⟨b,hbph,hs.trans (hcost.trans hlast)⟩

theorem exists_good_grid {d : Guide G} {x : Point G} (hx : G.context x) (hd : G.admissible d) :
    ∃ p, G.grid d p ∧ G.excessD d p x ≤ 10^41*(G.dot d x - G.mst d) := by
  obtain ⟨b,hbph,hcost⟩ := G.exists_good_phase hx hd
  obtain ⟨p,hphase,hgrid,offset,hoff,htop⟩ := G.trimmed_grid hx hd hbph
  refine ⟨p,hgrid,?_⟩
  exact (G.grid_excess_le_phaseExcess hx hgrid.1 hoff (fun i hi => by rw [hphase]; exact htop i hi)).trans
    (by simpa only [hphase] using hcost)

end WeightedECSS.Graph
