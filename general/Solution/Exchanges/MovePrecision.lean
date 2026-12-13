module

public import Solution.Exchanges.MoveVertex
public import Solution.Flow.MixtureBounds
import Solution.Flow.PeelAmount
import Mathlib.Tactic

/-! The selected exchange has small denominators, so each peel adds only a bounded number of bits. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS.Flow

private theorem scale_mul_right {D : ℕ} (u : ℕ) {x : ℚ} (h : integralAtScale D x) :
    integralAtScale (D*u) x := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z*(u:ℤ),?_⟩
  rw [Int.cast_mul,Int.cast_natCast,hz,Nat.cast_mul]
  ring

private theorem scale_product {D E : ℕ} {x y : ℚ} (hx : integralAtScale D x) (hy : integralAtScale E y) :
    integralAtScale (D*E) (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a*b,?_⟩
  rw [Int.cast_mul,ha,hb,Nat.cast_mul]
  ring

theorem RootedCuts.peel_grid_product {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (N : RootedCuts V E) (D K : ℕ) (hK : 0 < K) {w : ℚ} {p y : E → ℚ}
    (hw : integralAtScale D w) (hp : ∀ a, integralAtScale D (p a))
    (hy : N.inFace w p y) (hyK : ∀ a, integralAtScale K (y a)) :
    let a := N.peelAmount w p y
    ∃ B, 0 < B ∧ B ≤ K*K*(Fintype.card E+1+N.demand.natAbs) ∧ integralAtScale (D*B) a ∧
      integralAtScale (D*B) (w-a) ∧ ∀ e, integralAtScale (D*B) (p e-a*y e) := by
  let a := N.peelAmount w p y
  have hOne : integralAtScale K 1 := ⟨K,by simp⟩
  obtain ⟨d,hd,hdMax,hA⟩ : ∃ d : ℕ, 0 < d ∧ d ≤ K*(Fintype.card E+1+N.demand.natAbs) ∧ integralAtScale (D*d) a := by
    rcases N.peelAmount_mem w p y with he | ⟨i,hi,he⟩
    · refine ⟨1,by decide,?_ ,by simpa only [a,he,Nat.mul_one] using hw⟩
      exact Nat.mul_pos hK (by omega)
    · obtain ⟨s,hs⟩ := N.slack_integralAtScale K hOne hyK i
      have hKq : (0 : ℚ) < K := by exact_mod_cast hK
      have hsPos : 0 < s := by exact_mod_cast (hs ▸ mul_pos hKq hi : 0 < (s:ℚ))
      let d := s.toNat
      have hd : 0 < d := by omega
      have hd' : (d:ℚ) = (K:ℚ) * N.slack 1 y i := by
        rw [← hs,← Int.cast_natCast,Int.toNat_of_nonneg hsPos.le]
      have hLe := mul_le_mul_of_nonneg_left (N.slack_unit_le hy.1 i) hKq.le
      have hDL : d ≤ K*(Fintype.card E+1+N.demand.natAbs) := by
        rw [← hd'] at hLe
        exact_mod_cast hLe
      obtain ⟨z,hz⟩ := N.slack_integralAtScale D hw hp i
      refine ⟨d,hd,hDL,z*(K:ℤ),?_⟩
      rw [Int.cast_mul,Int.cast_natCast,hz,show a = _ from he,Nat.cast_mul,hd']
      field_simp [hi.ne']
  let B := d*K
  have hqA : integralAtScale (D*B) a := by
    simpa only [B,Nat.mul_assoc] using scale_mul_right K hA
  refine ⟨B,Nat.mul_pos hd hK,?_,hqA,integral_at_scale_sub (scale_mul_right B hw) hqA,?_⟩
  · have h := Nat.mul_le_mul_right K hdMax
    simpa only [B,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  · intro e
    have H := scale_product hA (hyK e)
    exact integral_at_scale_sub (scale_mul_right B (hp e)) (by simpa only [B,Nat.mul_assoc] using H)

end WeightedECSS.Flow

namespace WeightedECSS.Graph

open Flow
variable (G : Graph)

theorem moveCandidate_grid (D N : Arcs G) (h : 0 < G.moveSize D N) (e : Fin (G.m+G.m)) :
    integralAtScale (2*G.moveSize D N) (G.moveCandidate D N e) := by
  have h0 : (0 : ℚ) < G.moveSize D N := by exact_mod_cast h
  let d : ℤ := if G.bidirectedArc e ∈ D then 1 else 0
  let a : ℤ := if G.bidirectedArc e ∈ N then 1 else 0
  have hd : (d : ℚ) = G.moveBase D e := by simp [d,moveBase,apply_ite]
  have ha : (a : ℚ) = G.moveBase N e := by simp [a,moveBase,apply_ite]
  refine ⟨2*(G.moveSize D N : ℤ)*d+(a-d),?_⟩
  push_cast
  rw [hd,ha,moveCandidate]
  field_simp

theorem move_peel_grid {r : V G} {D Y : Arcs G} (hD : G.packing r D) (hY : G.neighbor r D Y)
    (Q : ℕ) {w : ℚ} {p : Fin (G.m+G.m) → ℚ}
    (hw : integralAtScale Q w) (hp : ∀ e, integralAtScale Q (p e))
    (hy : (G.moveCuts r).inFace w p (G.moveCandidate D Y)) :
    let a := (G.moveCuts r).peelAmount w p (G.moveCandidate D Y)
    ∃ B, 0 < B ∧ B ≤ 2^(3*(G.m+G.m+3)) ∧ integralAtScale (Q*B) a ∧
      integralAtScale (Q*B) (w-a) ∧ ∀ e, integralAtScale (Q*B) (p e-a*G.moveCandidate D Y e) := by
  let m := G.m+G.m
  let K := 2*G.moveSize D Y
  have hPos := G.moveSize_pos hD hY.2.1 (Ne.symm hY.2.2.1)
  have hK : 0 < K := by dsimp only [K]; omega
  obtain ⟨B,hB,hBound,hA,hW,hP⟩ := (G.moveCuts r).peel_grid_product Q K hK hw hp hy
    (G.moveCandidate_grid D Y hPos)
  have hSize : G.moveSize D Y ≤ m := (card_le_univ (Y \ D)).trans_eq (by simp [m,Nat.mul_two])
  have hsmall : m+3 ≤ 2^(m+3) := Nat.lt_two_pow_self.le
  have hK' : K ≤ 2^(m+3) := by
    have h := Nat.lt_two_pow_self (n := m+2)
    have h₂ : m ≤ 2^(m+2) := by omega
    exact (Nat.mul_le_mul_left 2 (hSize.trans h₂)).trans_eq (pow_succ' 2 (m+2)).symm
  have hBound' : B ≤ K*K*(m+3) := by simpa only [Fintype.card_fin,moveCuts,show (2 : ℤ).natAbs = 2 from rfl, m] using hBound
  have hG := hBound'.trans (Nat.mul_le_mul (Nat.mul_le_mul hK' hK') hsmall)
  have he : 2^(m+3)*2^(m+3)*2^(m+3) = 2^(3*(m+3)) := by rw [← pow_add,← pow_add]; congr 1; omega
  exact ⟨B,hB,hG.trans_eq he,hA,hW,hP⟩

end WeightedECSS.Graph
