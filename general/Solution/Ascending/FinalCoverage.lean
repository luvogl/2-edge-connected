module

public import Solution.Ascending.LargeCertificates
public import Solution.Ascending.SmallCertificates
import Solution.Ascending.BandAccounting
import Solution.Ascending.ResetHistory
import Solution.Graph.Connectivity
import Solution.Graph.CutSums
import all Solution.Parameters
import Mathlib.Tactic

/-! At the last price level, every one-edge cut has at least rho reserve mass. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem ready_from_history {t : Trace G} {n i : ℕ} (ha : a.valid) (hPlan : a.plan t) (h : a.history t n)
    (hi : i < n) (hn : n ≤ a.p.count) : a.ready t i := by
  obtain ⟨hr,hp,hinv,hflag,_⟩ := h.2.2.2 i hi
  exact ⟨ha,hPlan,hi.trans_le hn,a.history_prefix h hi.le,hr,hp,hinv,hflag⟩

private theorem joined_of_final_parts {B : Edges G} (ha : a.valid) (hB : a.prefixOK a.p.count B) (u v : V G) : G.joined B u v := by
  have hRest := G.pending_final_empty ha.2.1 ha.2.2.1
  have hpart : G.component B u ∈ a.parts a.p.count := hB.2.2 ▸ (G.mem_components_iff _ _).mpr ⟨u,rfl⟩
  have hp : a.parts a.p.count = G.components univ := by
    change G.components (univ \ G.pending a.d a.p a.p.count) = _
    rw [hRest,sdiff_empty]
  rw [hp] at hpart
  obtain ⟨w,hw⟩ := (G.mem_components_iff _ _).mp hpart
  have hFull : G.component univ w = univ := by
    apply eq_univ_of_forall
    intro z
    apply (G.mem_component_iff _ _ _).mpr
    apply (G.joined_iff _ _ _).mpr
    intro S he
    by_contra hn
    have hp : G.proper S := by
      by_cases hwS : w ∈ S
      · have hzS : z ∉ S := fun hz => hn (iff_of_true hwS hz)
        exact ⟨⟨w,hwS⟩,fun h => hzS (h.symm ▸ mem_univ z)⟩
      · have hzS : z ∈ S := by by_contra hz; exact hn (iff_of_false hwS hz)
        exact ⟨⟨z,hzS⟩,fun h => hwS (h.symm ▸ mem_univ w)⟩
    have hb := ha.1.2.2.1 S hp
    rw [he,card_empty] at hb
    omega
  apply (G.mem_component_iff _ _ _).mp
  rw [← hw,hFull]
  exact mem_univ v

private theorem connected_cut_has_reserve {B : Edges G} {R : Edges G} {S : Shore G} {f : E G}
    (hConn : ∀ u v, G.joined B u v) (hs : G.cut B S = {f})
    (hSafe : ¬ G.exposed a.x B R S) : (rho : ℝ) ≤ G.mass a.x (G.cut R S) := by
  let u := (G.ends f).1
  let v := (G.ends f).2
  let D := G.component (B.erase f) u
  have hf := (G.mem_cut_iff _ _ _).mp (hs ▸ mem_singleton_self f)
  have hBridge : G.bridge B f := ⟨hf.1,fun h => hf.2 ((G.joined_erase_iff_of_singleton_cut hs (hConn u v)).mp h)⟩
  have hCut : G.cut R S = G.cut R D := by
    ext e
    have he (z : V G) : z ∈ D ↔ (u ∈ S ↔ z ∈ S) := (G.mem_component_iff _ _ _).trans
      (G.joined_erase_iff_of_singleton_cut hs (hConn u z))
    simp only [G.mem_cut_iff,he]
    by_cases h : u ∈ S <;> simp only [h,true_iff,false_iff] <;> tauto
  rw [hCut]
  apply le_of_not_gt
  intro h
  exact hSafe ⟨f,mem_filter.mpr ⟨hf.1,hBridge,h⟩,hs⟩

private theorem final_penalty_bound {j : ℕ} (hj : j ≤ periodB) (flag : Prop) :
    penaltyBound (j+1) flag < 1 := by
  have hA : (1 : ℝ) ≤ (growthA : ℝ) := Nat.one_le_cast.mpr growthA_pos
  have hAq : (1 : ℚ) ≤ (growthA : ℚ) := Nat.one_le_cast.mpr growthA_pos
  have hR : rho ≤ tinyT := by
    change tinyT / (10^55 * (growthA : ℚ)) ≤ tinyT
    exact div_le_self tinyT_pos.le (le_trans (by norm_num : (1 : ℚ) ≤ 10^55)
      (le_mul_of_one_le_right (by positivity) hAq))
  have hRt : (rho : ℝ) ≤ (tinyT : ℝ) := by exact_mod_cast hR
  have hT : (0 : ℝ) ≤ (tinyT : ℝ) := by exact_mod_cast tinyT_pos.le
  have hPower : (growthA : ℝ) = (1 + 4*(largeL : ℝ))^periodB := by
    have he : growthA = growthAt largeL := rfl
    rw [he,growthAt,Nat.cast_pow,Nat.cast_add,Nat.cast_mul]
    simp only [Nat.cast_one,Nat.cast_ofNat]
  have hCancel : (growthA : ℝ) * (tinyT : ℝ) = 1 / 10^50 := by
    have he : (growthA : ℚ) * tinyT = 1 / 10^50 := by
      change (growthA : ℚ) * (1 / (10^50 * (growthA : ℚ))) = _
      field_simp [show (growthA : ℚ) ≠ 0 from (zero_lt_one.trans_le hAq).ne']
    have hc := congrArg (fun q : ℚ => (q : ℝ)) he
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast] using hc
  have hB : penaltyBound periodB True ≤ 6 / 10^50 := by
    unfold penaltyBound
    rw [ite_true,← hPower]
    calc
      _ ≤ (growthA : ℝ) * (6 * (tinyT : ℝ)) := mul_le_mul_of_nonneg_left (by linarith only [hRt]) (zero_le_one.trans hA)
      _ = 6 / 10^50 := by rw [← mul_assoc,mul_comm (growthA : ℝ),mul_assoc,hCancel]; ring
  have hStep : penaltyBound (j+1) flag = (1+4*(largeL : ℝ)) * penaltyBound j flag := by
    unfold penaltyBound
    rw [pow_succ]
    ring
  rw [hStep]
  calc
    _ ≤ (1+4*(largeL : ℝ)) * (6 / 10^50) :=
      mul_le_mul_of_nonneg_left ((penalty_le_maximal hj flag).trans hB) (by positivity)
    _ < 1 := by norm_num [largeL]

theorem final_coverage {t : Trace G} (ha : a.valid) (hPlan : a.plan t) (h : a.history t a.p.count) :
    let B := t.bought a.p.count
    let R := a.reserve a.p.count B
    G.free ⊆ B ∧ Disjoint B R ∧ (∀ u v, G.joined B u v) ∧
      ∀ S f, G.cut B S = {f} → (rho : ℝ) ≤ G.mass a.x (G.cut R S) := by
  let B := t.bought a.p.count
  let R := a.reserve a.p.count B
  have hPre := a.history_bought_prefixOK ha h
  have hConn := a.joined_of_final_parts ha hPre
  refine ⟨hPre.1,disjoint_left.mpr ?_,hConn,?_⟩
  · intro e he hf
    exact (mem_sdiff.mp hf).2 he
  · intro S f hS
    apply a.connected_cut_has_reserve hConn hS
    intro hExposure
    have hpos : 0 < a.p.count := ha.2.2.1.2.2.1
    let i := a.p.count-1
    have hi : i < a.p.count := by dsimp [i]; omega
    have heq : i+1 = a.p.count := by dsimp [i]; omega
    have hR := a.ready_from_history ha hPlan h hi le_rfl
    have hs := (h.2.2.2 i hi).2.2.2.2
    have hC : univ ∈ a.parts (i+1) := by
      rw [heq,← hPre.2.2]
      have hn : 0 < G.n := by have := ha.1.1; omega
      let u : V G := ⟨0,hn⟩
      exact (G.mem_components_iff _ _).mpr ⟨u,eq_univ_of_forall (fun v => (G.mem_component_iff _ _ _).mpr (hConn u v))⟩
    have hInv : a.invariantAt (i+1) (t.bought (i+1)) univ (age t i + 1) (univ ∈ t.flags (i+1)) (a.postPenalty t i) := by
      by_cases hc : a.large i univ
      · exact (WeightedECSS.large_certificates G a t i hR hs univ hc).1
      · exact WeightedECSS.small_certificates G a t i hR hs univ hC (le_of_not_gt (fun hn => hc ⟨hC,hn⟩))
    have hCut : (G.cut (G.internal (t.bought (i+1)) univ) S).Nonempty := by
      rw [heq,show G.internal B univ = B by ext e; simp [Graph.internal]]
      exact hS.symm ▸ singleton_nonempty f
    obtain ⟨P,_,hCert⟩ := hInv S (heq.symm ▸ hExposure) hCut
    have hBound := hCert.2.1
    have hValid := hCert.2.2.1
    have hRest : a.rest (i+1) = ∅ := by
      rw [heq]
      exact G.pending_final_empty ha.2.1 ha.2.2.1
    have hMass : G.mass a.x (G.cut R S) < (rho : ℝ) := by
      obtain ⟨g,hg,hgS⟩ := hExposure
      have hgEq : g = f := mem_singleton.mp (hS ▸ hgS.symm ▸ mem_singleton_self g)
      subst g
      let D := G.component (B.erase f) (G.ends f).1
      have hD (z : V G) : z ∈ D ↔ ((G.ends f).1 ∈ S ↔ z ∈ S) :=
        (G.mem_component_iff _ _ _).trans (G.joined_erase_iff_of_singleton_cut hS (hConn _ _))
      have hEq : G.cut R S = G.cut R D := by
        ext e
        simp only [G.mem_cut_iff,hD]
        by_cases h : (G.ends f).1 ∈ S <;> simp only [h,true_iff,false_iff] <;> tauto
      exact hEq.symm ▸ (mem_filter.mp hg).2.2
    rw [hRest,union_empty,heq] at hValid
    have hAge : age t i ≤ periodB := age_le_period h.1 i
    have hMax := final_penalty_bound hAge (univ ∈ t.flags (i+1))
    linarith only [hBound,hValid,hMass,hMax]

end WeightedECSS.Graph.Climb
