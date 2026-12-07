module

public import Model
public import Solution.Graph.GreedyPathTrim
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Paths.Promotion

/-! The path-reduction estimates and the lifting map. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph) {R : Edges G}

private lemma promote_link_sum (hr : R ⊆ G.free) (a b : E G → ℝ)
    (h₁ : ∀ e ∈ G.links, a e = b e) (h₂ : ∀ e ∈ R, a e = 1) :
    (∑ e ∈ ((G.promote R).links : Edges G), a e) = (∑ e ∈ G.links, b e) + R.card := by
  let A : Edges G := (G.promote R).links
  change (∑ e ∈ A, a e) = _
  have hset : A = G.links ∪ R := promote_links G R
  rw [hset, sum_union ((free_links_disjoint G).mono Subset.rfl hr), sum_congr rfl h₁]
  rw [sum_congr rfl h₂]
  simp

private lemma not_promoted (hr : R ⊆ G.free) {e : E G} (he : e ∈ G.links) : e ∉ R :=
  fun heR => disjoint_left.mp (free_links_disjoint G) he (hr heR)

lemma promote_z (hr : R ⊆ G.free) (x : Point G) :
    (G.promote R).z (G.extend R x) = G.z x + R.card := by
  change (∑ e ∈ ((G.promote R).links : Edges G), ((G.promote R).c e : ℝ) * G.extend R x e) = _
  apply promote_link_sum G hr
  · intro e he
    rw [promote_cost, extend_value, ite_eq_right (not_promoted G hr he), ite_eq_right (not_promoted G hr he)]
  · intro e he
    rw [promote_cost, extend_value, ite_eq_left he, ite_eq_left he, Rat.cast_one, mul_one]

lemma promote_k (hf : G.forest G.free) (hr : R ⊆ G.free) :
    (G.promote R).k = G.k + R.card := by
  have h₀ := forest_card G G.free hf
  have hf' : (G.promote R).forest (G.promote R).free := by
    rw [promote_free]
    exact forest_mono G hf sdiff_subset
  have h₁ := forest_card (G.promote R) (G.promote R).free hf'
  have hsub := card_le_card hr
  change G.free.card + G.k = G.n at h₀
  change (G.promote R).free.card + (G.promote R).k = G.n at h₁
  have hfree : (G.promote R).free.card = G.free.card - R.card :=
    (congrArg (@Finset.card (E G)) (promote_free G R)).trans (card_sdiff_of_subset hr)
  omega

lemma promote_slack (hf : G.forest G.free) (hr : R ⊆ G.free) (x : Point G) :
    (G.promote R).slack (G.extend R x) = G.slack x := by
  have hm : (∑ e ∈ ((G.promote R).links : Edges G), G.extend R x e) =
      (∑ e ∈ G.links, x e) + R.card :=
    promote_link_sum G hr (fun e => G.extend R x e) x
      (fun e he => (extend_value G R x e).trans (ite_eq_right (not_promoted G hr he)))
      (fun e he => (extend_value G R x e).trans (ite_eq_left he))
  have h := promote_k G hf hr
  unfold slack
  rw [h, Nat.cast_add]
  change (∑ e ∈ ((G.promote R).links : Edges G), G.extend R x e) - ((G.k:ℝ) + R.card) = _
  rw [hm]
  ring

private lemma lo_subset_promote_lo (e : E G) (he : e ∈ G.lo) : e ∈ (G.promote R).lo := by
  classical
  change e ∈ (G.promote R).exterior (G.promote R).free
  obtain ⟨hle, hext⟩ := (mem_filter.mp he)
  have hl : e ∈ (G.promote R).links := by
    rw [promote_links]
    exact mem_union_left _ hle
  refine mem_filter.mpr ⟨hl,fun h => hext ?_⟩
  rw [promote_free] at h
  exact joined_mono G sdiff_subset h

private lemma delta_sum (x : Point G) (hz : 0 < G.z x) :
    G.delta x * G.z x = ∑ e ∈ G.links, (G.c e : ℝ) * (if e ∈ G.lo then (x e)^2 else x e) := by
  classical
  rw [delta, div_mul_cancel₀ _ hz.ne']
  unfold internalPrice spend
  rw [← sum_sdiff (lo_subset_links G)]
  congr 1
  · exact sum_congr rfl fun e he => by simp [(mem_sdiff.mp he).2]
  · exact sum_congr rfl fun e he => by simp [he]

private lemma promote_delta_mul (hr : R ⊆ G.free) {x : Point G} (hx : G.cutFeasible x) (hz : 0 < G.z x) :
    (G.promote R).delta (G.extend R x) * (G.promote R).z (G.extend R x) ≤ G.delta x * G.z x + R.card := by
  let N := G.promote R
  have hz' : 0 < N.z (G.extend R x) := by
    change 0 < (G.promote R).z (G.extend R x)
    rw [promote_z G hr]
    positivity
  rw [delta_sum _ _ hz', delta_sum _ _ hz]
  let term (e : E N) : ℝ :=
    (N.c e : ℝ) * (if e ∈ N.lo then (G.extend R x e)^2 else G.extend R x e)
  let A : Edges G := N.links
  change (∑ e ∈ A, term e) ≤ _
  have hset : A = G.links ∪ R := promote_links G R
  rw [hset, sum_union ((free_links_disjoint G).mono Subset.rfl hr)]
  apply add_le_add
  · apply sum_le_sum
    intro e he
    have hn := not_promoted G hr he
    have hcost : N.c e = G.c e := (promote_cost G R e).trans (ite_eq_right hn)
    have hy : G.extend R x e = x e := (extend_value G R x e).trans (ite_eq_right hn)
    simp only [hcost,hy]
    by_cases hl : e ∈ G.lo
    · have hNl : @Membership.mem (E N) (Edges N) _ N.lo e := lo_subset_promote_lo G e hl
      simp only [ite_eq_left hl,ite_eq_left hNl,le_refl]
    · rw [ite_eq_right hl]
      apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast G.nonneg e)
      have hb := cut_box G hx he
      split
      · nlinarith only [mul_nonneg hb.1 (sub_nonneg.mpr hb.2)]
      · exact le_rfl
  · calc
      _ = ∑ _e ∈ R, (1:ℝ) := sum_congr rfl fun e he => by
        have hc : N.c e = 1 := (promote_cost G R e).trans (ite_eq_left he)
        have hy : G.extend R x e = 1 := (extend_value G R x e).trans (ite_eq_left he)
        simp [hc,hy]
      _ ≤ _ := by simp

/-- The degree scan gives the path-reduction witness. -/
theorem greedy_path_reduction (K : ℚ) (x : Point G) (hx : G.context K x)
    (hd : G.slack x/G.z x < gamma K) (hδ : G.delta x < gamma K) :
    let R := G.greedyPathTrim
    R ⊆ G.free ∧ (R.card : ℝ) ≤ 2*G.slack x ∧
      let N := G.promote R
      let y := G.extend R x
      N.pathContext K y ∧ N.k = G.k + R.card ∧ N.z y = G.z x + R.card ∧
      N.z y ≤ (1+2*gamma K)*G.z x ∧ N.slack y = G.slack x ∧
      ∀ H, N.purchase H → G.purchase (H ∩ G.links) ∧ G.price (H ∩ G.links) ≤ N.price H := by
  have hf := hx.2.2.1.1
  let R := G.greedyPathTrim
  obtain ⟨hr,hpaths,hcard⟩ := greedyPathTrim_spec G hf (fun e _ => hx.2.2.1.2.1 e)
  obtain ⟨_,_,_,_,hbranch,hk,hm,hz,_,_,hδrange⟩ := degree_accounting G K x hx
  rw [degreeExcess] at hcard
  have hcount : (R.card : ℝ) ≤ 2*G.slack x :=
    (show (R.card : ℝ) ≤ _ from by exact_mod_cast hcard) |>.trans hbranch
  have hzpos : 0 < G.z x := by
    have hk' : (1:ℝ) ≤ G.k := by exact_mod_cast hk
    linarith
  have hγ : 0 ≤ (gamma K : ℝ) := hδrange.1.trans hδ.le
  have hd' := (div_lt_iff₀ hzpos).mp hd
  have hδ' := mul_lt_mul_of_pos_right hδ hzpos
  have hN := promote_context G hx hr
  have hNpath : (G.promote R).paths (G.promote R).free := by
    rw [promote_free]
    exact hpaths
  have hNz := promote_z G hr x
  have hNd := promote_slack G hf hr x
  have hNzpos : 0 < (G.promote R).z (G.extend R x) := by rw [hNz]; positivity
  have hmul := promote_delta_mul G hr hx.2.2.2.2 hzpos
  have hbound : (G.promote R).delta (G.extend R x) ≤ 3 * (gamma K : ℝ) := by
    apply le_of_mul_le_mul_right _ hNzpos
    apply hmul.trans
    rw [hNz, mul_add]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hγ) (Nat.cast_nonneg (α := ℝ) R.card)]
  refine ⟨hr,hcount,⟨hN,hNpath,?_,?_,hbound⟩,promote_k G hf hr,hNz,?_,hNd,promote_purchase G hr⟩
  · rw [hNd,hNz,mul_add]
    linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) R.card)]
  · rw [delta,div_mul_cancel₀ _ hNzpos.ne']
    exact le_add_of_nonneg_right (sum_nonneg fun e _ =>
      mul_nonneg (by exact_mod_cast (G.promote R).nonneg e) (sq_nonneg _))
  · rw [hNz,add_mul,one_mul]
    linarith

theorem exists_path_reduction (K : ℚ) (x : Point G) (hx : G.context K x)
    (hd : G.slack x/G.z x < gamma K) (hδ : G.delta x < gamma K) :
    ∃ R ⊆ G.free, (R.card : ℝ) ≤ 2*G.slack x ∧
      let N := G.promote R
      let y := G.extend R x
      N.pathContext K y ∧ N.k = G.k + R.card ∧ N.z y = G.z x + R.card ∧
      N.z y ≤ (1+2*gamma K)*G.z x ∧ N.slack y = G.slack x ∧
      ∀ H, N.purchase H → G.purchase (H ∩ G.links) ∧ G.price (H ∩ G.links) ≤ N.price H :=
  ⟨G.greedyPathTrim,greedy_path_reduction G K x hx hd hδ⟩

end BoundedWeights
