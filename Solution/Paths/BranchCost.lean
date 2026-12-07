module

public import Model
import Solution.Graph.DegreeAccounting
import Solution.Paths.PriceConstants
import Solution.Paths.ResidualPrice
import Solution.Probability.Expectation
import Solution.Relaxation.IntegralPoints
import Solution.Rounding.RelativeGreedy

/-! The expected cost of a completion of the layered path forest. -/

public section
noncomputable section
open Finset hiding expect
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

private lemma price_le_of_links (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    {A : Edges G} (hA : A ⊆ G.links) : (G.price A : ℝ) ≤ (K : ℝ) * A.card := by
  have hq : G.price A ≤ K * (A.card : ℚ) := by
    unfold price
    calc
      _ ≤ ∑ _ ∈ A, K := sum_le_sum fun e he => (hx.1.2.2.1.2.2.2 e (hA he)).2
      _ = _ := by simp [mul_comm]
  exact_mod_cast hq

lemma complete_path_price (K : ℚ) (x : Point G) (hx : G.pathContext K x) (M Y B H : Edges G)
    (C : Finset (Edges G)) (hp : G.pathOutcome (G.free ∪ M))
    (hC : G.chainCover (G.free ∪ M) C (layers K))
    (hY : G.sparse (G.free ∪ M) (G.exterior (G.free ∪ M)) Y)
    (hB : G.chainLinks (G.free ∪ M) C B)
    (hH : (G.price H : ℝ) ≤ 2*G.spend x (G.residual (G.free ∪ M ∪ Y ∪ B))) :
    (G.price ((G.free ∪ M ∪ Y ∪ B ∪ H) \ G.free) : ℝ) ≤
      G.price M + (6*(K : ℝ)*(G.components (G.free ∪ M)).card +
        (4*(K : ℝ)*G.k/(layers K : ℝ) + 4*(K : ℝ)*G.slack x +
          2*Real.sqrt (2*(K : ℝ)*G.k*((layers K : ℝ)+1)*G.delta x*G.z x))) := by
  classical
  let P := G.free ∪ M
  let A := P ∪ Y ∪ B
  let κ : ℝ := K
  have hκ : 0 ≤ κ := by
    change 0 ≤ (K : ℝ)
    exact_mod_cast (zero_le_one.trans hx.1.1)
  have hprep : G.prepared K P A := ⟨C,Y,B,hC,hY,hB,rfl⟩
  have hres := residual_price G K x hx P A hp hprep
  have hYlinks : Y ⊆ G.links := hY.1.trans (filter_subset _ _)
  have hBlinks : B ⊆ G.links := hB.1.trans ((filter_subset _ _).trans sdiff_subset)
  have hYcard : (Y.card : ℝ) ≤ 4*(G.components P).card := by exact_mod_cast hY.2.1
  have hBcard : (B.card : ℝ) ≤ 2*(C.card : ℝ) := by exact_mod_cast hB.2.1
  have hCcard : (C.card : ℝ) ≤ (G.components P).card + 2*(G.k : ℝ)/(layers K : ℝ) := by
    have h : (C.card : ℝ) ≤ (G.components P).card + ((2*G.k/layers K : ℕ) : ℝ) := by
      exact_mod_cast hC.2.2.2
    apply h.trans
    exact add_le_add_right (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_div_le (α := ℝ) (m := 2*G.k) (n := layers K))) _
  have hYprice := (price_le_of_links G K x hx hYlinks).trans (mul_le_mul_of_nonneg_left hYcard hκ)
  have hBprice := (price_le_of_links G K x hx hBlinks).trans
    (mul_le_mul_of_nonneg_left (hBcard.trans (mul_le_mul_of_nonneg_left hCcard (by norm_num))) hκ)
  have hHprice := hH.trans (mul_le_mul_of_nonneg_left hres (by norm_num))
  have hUnion (D E : Edges G) : (G.price (D ∪ E) : ℝ) ≤ (G.price D : ℝ) + G.price E := by
    exact_mod_cast price_union_le G D E
  have hDrop : G.price ((A ∪ H) \ G.free) ≤ G.price (A ∪ H) :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun e _ _ => G.nonneg e
  have hG : (G.price ((A ∪ H) \ G.free) : ℝ) ≤ (G.price M : ℝ) + G.price Y + G.price B + G.price H := by
    have hDrop' : (G.price ((A ∪ H) \ G.free) : ℝ) ≤ (G.price (A ∪ H) : ℝ) := by exact_mod_cast hDrop
    have h := hDrop'.trans (hUnion A H)
    unfold A at h
    have hpY := hUnion P Y
    have hPYB := hUnion (P ∪ Y) B
    have hP : G.price P = G.price M := price_union_free G M
    rw [hP] at hpY
    linarith only [h,hpY,hPYB]
  change _ ≤ (G.price M : ℝ) + (6*κ*(G.components P).card + (4*κ*G.k/(layers K : ℝ) + 4*κ*G.slack x +
    2*Real.sqrt (2*κ*G.k*((layers K : ℝ)+1)*G.delta x*G.z x)))
  unfold κ at hκ ⊢
  have halg : (K : ℝ)*(2*((G.components P).card + 2*(G.k : ℝ)/(layers K : ℝ))) =
      2*(K : ℝ)*(G.components P).card + 4*(K : ℝ)*G.k/(layers K : ℝ) := by ring
  rw [halg] at hBprice
  linarith only [hG,hYprice,hBprice,hHprice]

private lemma sqrt_k_delta_le (G : Graph) (x : Point G) {a : ℝ} (ha : 0 ≤ a)
    (hΔ : 0 ≤ G.delta x) (hkz : (G.k : ℝ) ≤ G.z x) :
    Real.sqrt ((G.k : ℝ) * a * G.delta x * G.z x) ≤ G.z x * Real.sqrt (a * G.delta x) := by
  have hz := (Nat.cast_nonneg G.k).trans hkz
  have hnonneg : 0 ≤ a * G.delta x := mul_nonneg ha hΔ
  calc
    _ ≤ Real.sqrt (G.z x * a * G.delta x * G.z x) := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkz ha) hΔ) hz)
    _ = _ := by
      rw [show G.z x * a * G.delta x * G.z x = (G.z x)^2 * (a * G.delta x) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hz]

/-- Average the prices of the computed path completions. -/
theorem path_candidates_bound (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    (w : List (Edges G × ℝ)) (hw : (∀ a ∈ w, 0 ≤ a.2) ∧ (w.map Prod.snd).sum = 1)
    (hc : expect w (fun A => G.price A) ≤ G.z x)
    (hp : expect w (fun A => (G.components (G.free ∪ A)).card) ≤ G.pathBound K x)
    (H : Edges G → Edges G)
    (hCandidates : ∀ a ∈ w, (G.price (H a.1) : ℝ) ≤
      G.price a.1 + (6*(K : ℝ)*(G.components (G.free ∪ a.1)).card +
        (4*(K : ℝ)*G.k/(layers K : ℝ) + 4*(K : ℝ)*G.slack x +
          2*Real.sqrt (2*(K : ℝ)*G.k*((layers K : ℝ)+1)*G.delta x*G.z x)))) :
    expect w (fun A => G.price (H A)) ≤ G.rho K x * G.z x ∧ G.rho K x < 130/100 ∧
      ∀ z₀ : ℝ, 0 < z₀ → G.z x ≤ (1+2*gamma K)*z₀ → expect w (fun A => G.price (H A)) < 1301/1000*z₀ := by
  classical
  let κ : ℝ := K
  let l : ℝ := layers K
  let z := G.z x
  let δ := G.delta x
  let d := G.slack x
  let k : ℝ := G.k
  let R := 4*κ*k/l + 4*κ*d + 2*Real.sqrt (2*κ*k*(l+1)*δ*z)
  let count (M : Edges G) : ℝ := (G.components (G.free ∪ M)).card
  have hκ : 0 ≤ κ := by
    change 0 ≤ (K : ℝ)
    exact_mod_cast (zero_le_one.trans hx.1.1)
  have hsum : (expect w fun M => G.price (H M)) ≤ z + (6*κ*G.pathBound K x + R) := by
    have hmon := expect_mono w (f := fun M => (G.price (H M) : ℝ))
      (g := fun M => (G.price M : ℝ) + (6*κ*count M + R))
      hw.1 (fun a ha => hCandidates a ha)
    rw [expect_add, expect_add, expect_mul_left, expect_const w hw.2] at hmon
    exact hmon.trans (add_le_add hc (add_le_add_left (mul_le_mul_of_nonneg_left hp (by positivity)) R))
  obtain ⟨_,_,_,_,_,h1,hkm,hmz,_,_,hdelta⟩ := degree_accounting G K x hx.1
  have hkz : k ≤ z := hkm.trans hmz
  have hk : 0 < k := by
    change 0 < (G.k : ℝ)
    exact_mod_cast (show 0 < G.k by omega)
  have hz : 0 < z := hk.trans_le hkz
  have hroot := sqrt_k_delta_le G x (a := l) (by positivity) hdelta.1 hkz
  have hroot' := sqrt_k_delta_le G x (a := 2*κ*(l+1)) (by positivity) hdelta.1 hkz
  have hr : 2*κ*k*(l+1)*δ*z = k*(2*κ*(l+1))*δ*z := by ring
  have ht : z + (6*κ*G.pathBound K x + R) ≤ G.rho K x * z := by
    have h₁ := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 72*κ by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hroot' (show (0 : ℝ) ≤ 2 by norm_num)
    change 72*κ*Real.sqrt (k*l*δ*z) ≤ 72*κ*(z*Real.sqrt (l*δ)) at h₁
    change 2*Real.sqrt (k*(2*κ*(l+1))*δ*z) ≤ 2*(z*Real.sqrt (2*κ*(l+1)*δ)) at h₂
    change z + (6*κ*(k/l + 3*d + G.internalPrice x + 12*Real.sqrt (k*l*δ*z)) +
      (4*κ*k/l + 4*κ*d + 2*Real.sqrt (2*κ*k*(l+1)*δ*z))) ≤
      (1 + 6*κ/l + 4*κ/l + 22*κ*d/z + 6*κ*G.internalPrice x/z +
        72*κ*Real.sqrt (l*δ) + 2*Real.sqrt (2*κ*(l+1)*δ))*z
    rw [hr, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul,
      div_mul_cancel₀ _ hz.ne', div_mul_cancel₀ _ hz.ne']
    have hfac := mul_le_mul_of_nonneg_left hkz (show 0 ≤ 10*κ/l by positivity)
    calc
      _ = z + 10*κ/l*k + 22*κ*d + 6*κ*G.internalPrice x +
          72*κ*Real.sqrt (k*l*δ*z) + 2*Real.sqrt (k*(2*κ*(l+1))*δ*z) := by ring
      _ ≤ z + 10*κ/l*z + 22*κ*d + 6*κ*G.internalPrice x +
          72*κ*(z*Real.sqrt (l*δ)) + 2*(z*Real.sqrt (2*κ*(l+1)*δ)) :=
        add_le_add (add_le_add (add_le_add_left (add_le_add_left (add_le_add_right hfac z) _) _) h₁) h₂
      _ = _ := by ring
  have hf := hsum.trans ht
  exact ⟨hf,path_ratio_lt G K x hx,
    fun _ hz₀ hratio => path_price_before_reduction G K x hx hz₀ hratio hf⟩

/-- The cost bound follows from sparse links, chain links, and a priced residual completion. -/
theorem path_branch_from_completion (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    (w : List (Edges G × ℝ)) (hw : (∀ a ∈ w, 0 ≤ a.2 ∧ G.pathOutcome (G.free ∪ a.1) ∧ a.1 ⊆ G.terminalLinks) ∧
      (w.map Prod.snd).sum = 1) (hc : expect w (fun A => G.price A) ≤ G.z x)
    (hp : expect w (fun A => (G.components (G.free ∪ A)).card) ≤ G.pathBound K x)
    (hprep : ∀ P, G.pathOutcome P → ∃ C Y B, G.chainCover P C (layers K) ∧
      G.sparse P (G.exterior P) Y ∧ G.chainLinks P C B)
    (hfinish : ∀ P A, G.pathOutcome P → G.prepared K P A →
      ∃ S ⊆ G.residual A, (G.price S : ℝ) ≤ 2*G.spend x (G.residual A) ∧ G.feasible (A ∪ S)) :
    ∃ H : Edges G → Edges G, (∀ a ∈ w, G.completesPath K (G.free ∪ a.1) (H a.1) ∧ G.purchase (H a.1)) ∧
      expect w (fun A => G.price (H A)) ≤ G.rho K x * G.z x ∧ G.rho K x < 130/100 ∧
      ∀ z₀ : ℝ, 0 < z₀ → G.z x ≤ (1+2*gamma K)*z₀ → expect w (fun A => G.price (H A)) < 1301/1000*z₀ := by
  classical
  let κ : ℝ := K
  let l : ℝ := layers K
  let z := G.z x
  let δ := G.delta x
  let d := G.slack x
  let k : ℝ := G.k
  let R := 4*κ*k/l + 4*κ*d + 2*Real.sqrt (2*κ*k*(l+1)*δ*z)
  let count (M : Edges G) : ℝ := (G.components (G.free ∪ M)).card
  have hκ : 0 ≤ κ := by
    change 0 ≤ (K : ℝ)
    exact_mod_cast (zero_le_one.trans hx.1.1)
  have ho (M : Edges G) (hM : G.pathOutcome (G.free ∪ M)) :
      ∃ H, (G.completesPath K (G.free ∪ M) H ∧ G.purchase H) ∧
        (G.price H : ℝ) ≤ (G.price M : ℝ) + (6*κ*count M + R) := by
    let P := G.free ∪ M
    obtain ⟨C,Y,B,hC,hY,hB⟩ := hprep P hM
    let A := P ∪ Y ∪ B
    have hA : G.prepared K P A := ⟨C,Y,B,hC,hY,hB,rfl⟩
    obtain ⟨S,hS,hSp,hSf⟩ := hfinish P A hM hA
    let H := (A ∪ S) \ G.free
    have hfree : G.free ⊆ A ∪ S :=
      subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))
    have hfeas : G.feasible (G.free ∪ H) := by
      have he : G.free ∪ H = A ∪ S := union_sdiff_of_subset hfree
      exact he.symm ▸ hSf
    have hbuy : G.purchase H := ⟨fun e he => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp he).2⟩, hfeas⟩
    exact ⟨H,⟨⟨A,S,hA,hS,hSf,rfl⟩,hbuy⟩,complete_path_price G K x hx M Y B S C hM hC hY hB hSp⟩
  let H (M : Edges G) := if h : G.pathOutcome (G.free ∪ M) then (ho M h).choose else ∅
  have hd (a : Edges G × ℝ) (ha : a ∈ w) := (ho a.1 (hw.1 a ha).2.1).choose_spec
  have hd' (a : Edges G × ℝ) (ha : a ∈ w) :
      (G.completesPath K (G.free ∪ a.1) (H a.1) ∧ G.purchase (H a.1)) ∧
        (G.price (H a.1) : ℝ) ≤ (G.price a.1 : ℝ) + (6*κ*count a.1 + R) := by
    simpa only [H, dite_eq_left (hw.1 a ha).2.1] using hd a ha
  exact ⟨H,fun a ha => (hd' a ha).1,
    path_candidates_bound G K x hx w ⟨fun a ha => (hw.1 a ha).1,hw.2⟩ hc hp H (fun a ha => (hd' a ha).2)⟩

end BoundedWeights
