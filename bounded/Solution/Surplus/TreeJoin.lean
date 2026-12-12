module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Graph.Parity
import Solution.Surplus.JoinCandidate
import Solution.Surplus.JoinDominant
import Solution.Surplus.TreeBackups
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Rat.Lemmas

/-! The tree-plus-join candidate with its temporary-price bound. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

lemma scale_to_even_weights (w : E G → ℚ) (hw : ∀ e, 0 ≤ w e) :
    ∃ (s : ℚ) (c : E G → ℕ), 0 < s ∧ (∀ e, (c e : ℚ) = s*w e) ∧ ∀ e, Even (c e) := by
  classical
  let d := ∏ e : E G, (w e).den
  have hd : 0 < d := prod_pos fun e _ => (w e).den_pos
  have hD (e : E G) : (w e).den ∣ d := dvd_prod_of_mem _ (mem_univ e)
  choose k hk using hD
  let c (e : E G) : ℕ := 2*(w e).num.natAbs*k e
  refine ⟨2*(d:ℚ),c,by positivity,?_,?_⟩
  · intro e
    have hnum : ((w e).num.natAbs : ℤ) = (w e).num :=
      Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hw e))
    have hnumQ : ((w e).num.natAbs : ℚ) = (w e).num := by
      calc
        _ = (((w e).num.natAbs : ℤ) : ℚ) := by rw [Int.cast_natCast]
        _ = _ := congrArg (fun z : ℤ => (z : ℚ)) hnum
    have hden : (d : ℚ) = ((w e).den : ℚ) * k e := by exact_mod_cast hk e
    have hq : w e * ((w e).den : ℚ) = (w e).num :=
      (eq_div_iff (by exact_mod_cast (w e).den_ne_zero)).mp (Rat.num_div_den (w e)).symm
    calc
      _ = 2*((w e).num:ℚ)*k e := by simp only [c,Nat.cast_mul,Nat.cast_ofNat,hnumQ]
      _ = _ := by rw [hden,← hq]; ring
  · intro e
    refine ⟨(w e).num.natAbs*k e,by simp only [c]; ring⟩

lemma temporary_le_half_fractional (hm : G.minCost = 1) (x : Point G) (hx : G.cutFeasible x)
    {B T J : Edges G} (hj : G.cheapestJoin B T J) : (G.temporary B J : ℝ) ≤ G.z x/2 := by
  classical
  let w (e : E G) := if e ∈ B then (1:ℚ) else G.c e
  have hc (e : E G) : 1 ≤ G.c e := hm ▸ minCost_le G e
  have hw (e : E G) : 0 ≤ w e := by
    unfold w
    split <;> first | exact zero_le_one | exact G.nonneg e
  have hle (e : E G) : w e ≤ G.c e := by unfold w; split <;> first | exact hc e | exact le_rfl
  have hfree : G.free = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
    have h := (mem_free_iff G e).mp he
    linarith [hc e]
  have hlinks : G.links = univ := by simp [links,hfree]
  have hxbox (e : E G) : 0 ≤ x e := (cut_box G hx (hlinks.symm ▸ mem_univ e)).1
  let q (e : E G) := x e/2
  have hq (S : Shore G) (hs : Odd (G.cut J S).card) : 1 ≤ ∑ e ∈ G.cut univ S, q e := by
    have hproper : G.proper S := by
      refine ⟨nonempty_iff_ne_empty.mpr (fun he => ?_),fun he => ?_⟩ <;>
        simp [he,cut] at hs
    have hcut := (cutFeasible_iff_capacity G x).mp hx |>.2 S hproper
    have hzero : G.cut G.free S = ∅ := by simp [hfree,cut]
    rw [hzero,hlinks,card_empty,Nat.cast_zero,zero_add] at hcut
    simp only [q,div_eq_mul_inv,← sum_mul] at *
    linarith
  obtain ⟨s,c,hs,hscale,heven⟩ := scale_to_even_weights G w hw
  have hW (A : Edges G) : ((G.joinWeight c A : ℕ) : ℚ) = s*G.temporary B A := by
    simp only [joinWeight,temporary,Nat.cast_sum,hscale,w,mul_sum]
  have hJ : G.minJoin univ (G.odd J) c J := by
    refine ⟨subset_univ J,rfl,fun D _ hD => ?_⟩
    have h := hj.2 D (hD.trans hj.1)
    have hm := mul_le_mul_of_nonneg_left h hs.le
    rw [← hW J, ← hW D] at hm
    exact_mod_cast hm
  have hEven (C : Edges G) : Even (G.joinWeight c C) := by
    have hSum : (∑ e ∈ C, c e) ≡ (∑ _e ∈ C, (0:ℕ)) [MOD 2] :=
      Nat.ModEq.sum fun e _ => by simpa only [Nat.ModEq,Nat.zero_mod] using Nat.even_iff.mp (heven e)
    simpa only [joinWeight,Nat.even_iff,sum_const_zero,Nat.ModEq,Nat.zero_mod] using hSum
  have hScaleReal (e : E G) : (c e : ℝ) = (s : ℝ) * (w e : ℝ) := by exact_mod_cast (hscale e)
  have hJReal : (G.joinWeight c J : ℝ) = (s : ℝ) * (G.temporary B J : ℝ) := by exact_mod_cast (hW J)
  have hh := minJoin_cost_le_fractional G c q hJ (fun C _ _ => hEven C) hq
    (fun e _ => div_nonneg (hxbox e) (by norm_num))
  have hSpend : (∑ e : E G, (w e:ℝ)*q e) ≤ G.z x/2 := by
    have hsum : (∑ e : E G, (w e:ℝ)*q e) ≤ ∑ e : E G, (G.c e:ℝ)*q e :=
      sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hle e) (div_nonneg (hxbox e) (by norm_num))
    apply hsum.trans_eq
    simp only [z,spend,hlinks,q,div_eq_mul_inv,← mul_assoc,← sum_mul]
  rw [hJReal] at hh
  simp_rw [hScaleReal,mul_assoc,← mul_sum] at hh
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  exact (le_of_mul_le_mul_left hh hs').trans hSpend

/-- lem:cand2 -/
theorem tree_plus_join (G N : Graph) (K : ℚ) (_hK : 1 ≤ K) (hn : 2 ≤ G.n)
    (hm : G.minCost = 1) (R : Reduction G.surplus N) (_hr : R.valid G.surplus) (_hN : N.normal K)
    (x : Point G) (y : Point N) (hxy : G.surplusPair R K x y)
    (B T J : Edges G) (a : E G → E G) (ht : G.backups B T a) (hj : G.cheapestJoin B T J) :
    let H := T ∪ (J \ T) ∪ (J ∩ T).image a
    G.feasible H ∧ (G.price H : ℝ) ≤ (G.n:ℝ)-1 + G.z x/2 + G.surplus.price B := by
  exact ⟨join_candidate_feasible G ht hj.1,
    join_candidate_price_of_temporary_bound G hn hm x ht
      (temporary_le_half_fractional G hm x hxy.1.1 hj)⟩

end BoundedWeights
