module

public import Model
import Solution.Graph.DegreeAccounting
import Solution.Paths.ChainCounting
import Solution.Paths.ResidualLocality
import Solution.Paths.TerminalLinks

/-! Bound residual prices by charging nonterminals and applying Cauchy–Schwarz to local links. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

lemma square_price_le_delta (G : Graph) (K : ℚ) (x : Point G) (hx : G.context K x)
    (E' : Edges G) (hE : E' ⊆ G.links) :
    (∑ e ∈ E', (G.c e : ℝ) * (x e)^2) ≤ G.delta x * G.z x := by
  classical
  have hcut := hx.2.2.2.2
  have hint : (∑ e ∈ G.links \ G.lo, (G.c e : ℝ) * (x e)^2) ≤ G.internalPrice x := by
    apply sum_le_sum
    intro e he
    obtain ⟨hx₀, hx₁⟩ := cut_box G hcut (mem_sdiff.mp he).1
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast G.nonneg e)
    nlinarith only [mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]
  have hsplit : (∑ e ∈ G.links \ G.lo, (G.c e : ℝ) * (x e)^2) +
      (∑ e ∈ G.lo, (G.c e : ℝ) * (x e)^2) = ∑ e ∈ G.links, (G.c e : ℝ) * (x e)^2 :=
    sum_sdiff (lo_subset_links G)
  obtain ⟨_, _, _, _, _, hk, hkx, hxz, _, _, _⟩ := degree_accounting G K x hx
  have hk' : (1 : ℝ) ≤ G.k := by exact_mod_cast hk
  have hz : 0 < G.z x := by linarith only [hk', hkx, hxz]
  rw [delta, div_mul_cancel₀ _ hz.ne']
  calc
    _ ≤ ∑ e ∈ G.links, (G.c e : ℝ) * (x e)^2 :=
      sum_le_sum_of_subset_of_nonneg hE fun e _ _ => mul_nonneg (by exact_mod_cast G.nonneg e) (sq_nonneg _)
    _ ≤ _ := by rw [← hsplit]; exact add_le_add_left hint _

private lemma sum_cost_bound (G : Graph) (K : ℚ) (hN : G.normal K) (E' : Edges G) (hE : E' ⊆ G.links) :
    (∑ e ∈ E', (G.c e : ℝ)) ≤ K * (E'.card : ℝ) := by
  calc
    _ ≤ ∑ _ ∈ E', (K : ℝ) := sum_le_sum fun e he => by exact_mod_cast (hN.2.2.2 e (hE he)).2
    _ = _ := by simp [mul_comm]

/-- lem:residual -/
theorem residual_price (G : Graph) (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    (P A : Edges G) (hp : G.pathOutcome P) (ha : G.prepared K P A) :
    G.spend x (G.residual A) ≤ 2*K*G.slack x +
      Real.sqrt (2*K*G.k*((layers K : ℝ)+1)*G.delta x*G.z x) := by
  classical
  obtain ⟨C,Y,B,hC,hY,hB,hA⟩ := ha
  let test (e : E G) := G.terminal (G.ends e).1 ∧ G.terminal (G.ends e).2
  let near := (G.residual A).filter test
  let far := (G.residual A).filter fun e => ¬ test e
  have hN := hx.1.2.2.1
  have hcut := hx.1.2.2.2.2
  have hres {e : E G} (he : e ∈ G.residual A) : e ∈ G.links := ((mem_residual G).mp he).1.1
  have hnear : near ⊆ G.links := fun _ he => hres (mem_filter.mp he).1
  have hfar : far ⊆ G.links := fun _ he => hres (mem_filter.mp he).1
  have hmass : ∑ e ∈ far, x e ≤ 2 * G.slack x := by
    apply nonterminal_mass_le G K x hx far hfar
    intro e he
    exact not_and_or.mp (mem_filter.mp he).2
  have hK : (0 : ℝ) ≤ K := by exact_mod_cast (zero_le_one.trans hx.1.1)
  have hfarprice : G.spend x far ≤ 2*K*G.slack x := by
    calc
      _ ≤ ∑ e ∈ far, (K : ℝ) * x e := sum_le_sum fun e he =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast (hN.2.2.2 e (hfar he)).2)
          (cut_box G hcut (hfar he)).1
      _ ≤ _ := by
        rw [← mul_sum]
        convert mul_le_mul_of_nonneg_left hmass hK using 1; ring
  have hcard : near.card ≤ 2 * G.k * (layers K + 1) := by
    apply card_local_terminal_links G hx hp hC near
    intro e he
    obtain ⟨her, ht⟩ := mem_filter.mp he
    exact ⟨ht.1,ht.2,residual_local G hN hx.1.2.2.2.1 hp hC hY hB hA her⟩
  have hcard' : (near.card : ℝ) ≤ 2 * G.k * ((layers K : ℝ) + 1) := by exact_mod_cast hcard
  have hmax : (∑ e ∈ near, (G.c e : ℝ)) ≤ 2*K*G.k*((layers K : ℝ)+1) := by
    apply (sum_cost_bound G K hN near hnear).trans
    convert mul_le_mul_of_nonneg_left hcard' hK using 1; ring
  have hquad := square_price_le_delta G K x hx.1 near hnear
  have hsq : (G.spend x near)^2 ≤
      (∑ e ∈ near, (G.c e : ℝ)) * (∑ e ∈ near, (G.c e : ℝ) * (x e)^2) := by
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul near (fun e _ => by exact_mod_cast G.nonneg e)
      (fun e _ => mul_nonneg (by exact_mod_cast G.nonneg e) (sq_nonneg (x e)))
      (fun e _ => le_of_eq (by ring))
  have hnearprice : G.spend x near ≤ Real.sqrt (2*K*G.k*((layers K : ℝ)+1)*G.delta x*G.z x) := by
    apply Real.le_sqrt_of_sq_le
    have hs : 0 ≤ ∑ e ∈ near, (G.c e : ℝ) * (x e)^2 :=
      sum_nonneg fun e _ => mul_nonneg (by exact_mod_cast G.nonneg e) (sq_nonneg (x e))
    have hu : 0 ≤ 2*K*G.k*((layers K : ℝ)+1) := by positivity
    have hb := mul_le_mul hmax hquad hs hu
    exact hsq.trans (hb.trans_eq (by ring))
  have hsplit : G.spend x near + G.spend x far = G.spend x (G.residual A) :=
    sum_filter_add_sum_filter_not _ test _
  linarith only [hsplit, hnearprice, hfarprice]

end BoundedWeights
