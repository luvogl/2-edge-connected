module

public import Solution.Ascending.GridEncodingBounds
public import Solution.Ascending.PhaseBreakpoints
import Mathlib.Tactic

/-! A finite range of geometric thresholds covers all positive guide
prices. Trimming it to the occupied bands produces a valid grid. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def phaseRadius : ℕ := 10^40 * ((graphWord G).length+2)
@[expose] def phaseBandCount : ℕ := 2*G.phaseRadius + 1
@[expose] def phaseScale (i : ℕ) : ℚ := qGrid ^ ((i : ℤ) - G.phaseRadius - 1)
@[expose] def phaseScales : Finset ℚ := (range (G.phaseBandCount+1)).image G.phaseScale

@[expose] def phaseBand (d : Guide G) (b : ℚ) (i : ℕ) : Edges G :=
  univ.filter (fun e => b*G.phaseScale i < d e ∧ d e ≤ b*G.phaseScale (i+1))

theorem phaseScale_pos (i : ℕ) : 0 < G.phaseScale i :=
  zpow_pos (zero_lt_one.trans qGrid_gt_one) _

theorem phaseScale_succ (i : ℕ) : G.phaseScale (i+1) = G.phaseScale i * qGrid := by
  have hz : (qGrid : ℚ) ≠ 0 := (zero_lt_one.trans qGrid_gt_one).ne'
  unfold phaseScale
  rw [show ((i+1 : ℕ) : ℤ) - (G.phaseRadius : ℤ) - 1 = ((i : ℤ) - G.phaseRadius - 1)+1 by omega,
    zpow_add₀ hz,zpow_one]

theorem phaseScale_as_power (i : ℕ) : G.phaseScale i = G.phaseScale 0 * qGrid^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [G.phaseScale_succ,ih,pow_succ,mul_assoc]

theorem phaseScale_range {d : Guide G} (hd : G.admissible d) {b : ℚ} (h₁ : 1 ≤ b) (h₂ : b < qGrid)
    {e : E G} (he : e ∈ G.links) : b*G.phaseScale 0 < d e ∧ d e ≤ b*G.phaseScale G.phaseBandCount := by
  let L := (graphWord G).length
  let K := G.phaseRadius
  have hq : (0 : ℚ) < qGrid := zero_lt_one.trans qGrid_gt_one
  have hec : 0 < G.c e := lt_of_le_of_ne (G.nonneg e) (Ne.symm (G.mem_links_iff e |>.mp he))
  obtain ⟨hd₀,f,hf⟩ := hd.2 e he
  have hepos : 0 < d e := hec.trans_le hd₀
  have hprice : (1 : ℚ)/2^L ≤ d e ∧ d e ≤ (2 : ℚ)^L := hf.symm ▸ G.price_input_range (hf ▸ hepos)
  have hpow : (2 : ℚ)^(L+2) ≤ qGrid^K := calc
    _ ≤ (qGrid^(10^40 : ℕ))^(L+2) := pow_le_pow_left₀ (by norm_num) two_le_gridPower _
    _ = _ := (pow_mul _ _ _).symm
  have hUpper : G.phaseScale G.phaseBandCount = qGrid^K := by
    unfold phaseScale phaseBandCount
    rw [show ((2*G.phaseRadius+1 : ℕ) : ℤ) - (G.phaseRadius : ℤ) - 1 = (K : ℤ) by
      dsimp only [K]; push_cast; ring, zpow_natCast]
  have hLower : G.phaseScale 0 = (qGrid^K)⁻¹/qGrid := by
    unfold phaseScale
    rw [show ((0 : ℕ) : ℤ) - (G.phaseRadius : ℤ) - 1 = -((K : ℤ)+1) by dsimp only [K]; omega,
      zpow_neg,zpow_add₀ hq.ne',zpow_one,zpow_natCast,mul_inv,div_eq_mul_inv]
  constructor
  · rw [hLower]
    have hb := mul_lt_mul_of_pos_right h₂ (div_pos (inv_pos.mpr (pow_pos hq K)) hq)
    have hc : qGrid*((qGrid^K)⁻¹/qGrid) = (qGrid^K)⁻¹ := by field_simp [hq.ne']
    rw [hc] at hb
    have hl := (show (2 : ℚ)^L ≤ 2^(L+2) from pow_le_pow_right₀ (by norm_num) (by omega)).trans hpow
    exact hb.trans_le ((inv_anti₀ (by positivity) hl).trans (by simpa only [one_div] using hprice.1))
  · rw [hUpper]
    exact hprice.2.trans ((pow_le_pow_right₀ (by norm_num) (by omega)).trans
      (hpow.trans (le_mul_of_one_le_left (pow_nonneg hq.le K) h₁)))

private theorem bracket {f : ℕ → ℚ} {w : ℚ} (hstart : f 0 < w) (n : ℕ) (hend : w ≤ f n) :
    ∃ i < n, f i < w ∧ w ≤ f (i+1) := by
  induction n with
  | zero => exact (hstart.not_ge hend).elim
  | succ n ih =>
    by_cases h : w ≤ f n
    · obtain ⟨i,hi,hl,hr⟩ := ih h
      exact ⟨i,hi.trans (Nat.lt_succ_self _),hl,hr⟩
    · exact ⟨n,Nat.lt_succ_self _,lt_of_not_ge h,hend⟩

theorem phase_band_cover {d : Guide G} (hd : G.admissible d) {b : ℚ} (h₁ : 1 ≤ b) (h₂ : b < qGrid)
    {e : E G} (he : e ∈ G.links) : ∃ i < G.phaseBandCount, e ∈ G.phaseBand d b i := by
  obtain ⟨hl,hr⟩ := G.phaseScale_range hd h₁ h₂ he
  obtain ⟨i,hi,hL,hU⟩ := bracket (f := fun i => b*G.phaseScale i) hl G.phaseBandCount hr
  exact ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hL,hU⟩⟩

theorem phase_band_nonempty {d : Guide G} {x : Point G} (hx : G.context x) (hd : G.admissible d)
    {b : ℚ} (h₁ : 1 ≤ b) (h₂ : b < qGrid) :
    ((range G.phaseBandCount).filter (fun i => (G.phaseBand d b i).Nonempty)).Nonempty := by
  have he : G.links.Nonempty := by
    by_contra h
    have hn (e : E G) : G.c e = 0 := by
      by_contra hne
      exact h ⟨e,(G.mem_links_iff e).mpr hne⟩
    have hz : G.z x = 0 := by simp [z,spend,hn]
    exact hx.2.2.2.2.ne' hz
  obtain ⟨e,he⟩ := he
  obtain ⟨i,hi,hei⟩ := G.phase_band_cover hd h₁ h₂ he
  exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,⟨e,hei⟩⟩⟩

@[expose] def trimmedGridAt (b : ℚ) (lo hi : ℕ) : Grid :=
  ⟨b,(lo : ℤ) - (G.phaseRadius : ℤ),hi-lo+1⟩

theorem trimmed_bands_at {d : Guide G} (hd : G.admissible d) {b : ℚ} (h₁ : 1 ≤ b) (h₂ : b < qGrid)
    {lo hi : ℕ} (hmin : (G.phaseBand d b lo).Nonempty) (hmax : (G.phaseBand d b hi).Nonempty)
    (hhi : hi < G.phaseBandCount)
    (hext : ∀ i < G.phaseBandCount, (G.phaseBand d b i).Nonempty → lo ≤ i ∧ i ≤ hi) :
    let p := G.trimmedGridAt b lo hi
    G.bands d p ∧ lo+p.count ≤ G.phaseBandCount ∧
      ∀ i < p.count, p.top i = b*G.phaseScale (lo+i+1) := by
  let p := G.trimmedGridAt b lo hi
  have hlo : lo ≤ hi := (hext hi hhi hmax).1
  have htop (i : ℕ) : p.top i = b*G.phaseScale (lo+i+1) := by
    change b*qGrid^((lo : ℤ) - (G.phaseRadius : ℤ) + (i : ℤ)) = b*qGrid^(((lo+i+1 : ℕ) : ℤ) - G.phaseRadius-1)
    apply congrArg (fun z : ℤ => b*qGrid^z)
    push_cast
    ring
  have heq (i : ℕ) : G.band d p i = G.phaseBand d b (lo+i) := by
    have he : p.top i / qGrid = b*G.phaseScale (lo+i) := by
      rw [htop,G.phaseScale_succ,← mul_assoc,mul_div_cancel_right₀ _ (zero_lt_one.trans qGrid_gt_one).ne']
    ext e
    simp only [band,phaseBand,mem_filter]
    rw [he,htop]
  refine ⟨?_,?_,fun i _ => htop i⟩
  · refine ⟨h₁,h₂,by simp [trimmedGridAt],?_,?_,?_⟩
    · rw [heq,add_zero]
      exact hmin
    · have hlast : lo+(p.count-1) = hi := by dsimp only [p,trimmedGridAt]; omega
      rw [heq,hlast]
      exact hmax
    · intro e he
      obtain ⟨i,hi,hei⟩ := G.phase_band_cover hd h₁ h₂ he
      obtain ⟨hb₁,hb₂⟩ := hext i hi ⟨e,hei⟩
      refine ⟨i-lo,by dsimp only [p,trimmedGridAt]; omega,?_⟩
      rw [heq,show lo+(i-lo) = i by omega]
      exact hei
  · dsimp only [p,trimmedGridAt]
    omega

theorem trimmed_bands {d : Guide G} {x : Point G} (hx : G.context x) (hd : G.admissible d)
    {b : ℚ} (h₁ : 1 ≤ b) (h₂ : b < qGrid) :
    ∃ p : Grid, p.phase = b ∧ G.bands d p ∧ ∃ offset : ℕ, offset+p.count ≤ G.phaseBandCount ∧
      ∀ i < p.count, p.top i = b*G.phaseScale (offset+i+1) := by
  let I := (range G.phaseBandCount).filter (fun i => (G.phaseBand d b i).Nonempty)
  have hI : I.Nonempty := G.phase_band_nonempty hx hd h₁ h₂
  let lo := I.min' hI
  let hi := I.max' hI
  have hmin : lo ∈ I := min'_mem _ _
  have hmax : hi ∈ I := max'_mem _ _
  have hext (i : ℕ) (hi : i < G.phaseBandCount) (hB : (G.phaseBand d b i).Nonempty) : lo ≤ i ∧ i ≤ I.max' hI := by
    have hmem : i ∈ I := mem_filter.mpr ⟨mem_range.mpr hi,hB⟩
    exact ⟨min'_le _ _ hmem,le_max' _ _ hmem⟩
  obtain ⟨hb,hoff,htop⟩ := G.trimmed_bands_at hd h₁ h₂ (mem_filter.mp hmin).2 (mem_filter.mp hmax).2
    (mem_range.mp (mem_filter.mp hmax).1) hext
  exact ⟨G.trimmedGridAt b lo hi,rfl,hb,lo,hoff,htop⟩

end WeightedECSS.Graph
