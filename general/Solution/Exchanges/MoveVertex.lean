module

public import Solution.Exchanges.MoveCapacities
public import Solution.Exchanges.ConvexFace
public import Solution.Exchanges.LexVertex
public import Solution.Flow.PeelRank
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! A lexicographic vertex in the active face gives a neighbor of the base packing. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

open Flow
variable (G : Graph)

@[expose] def moveBase (D : Arcs G) (e : Fin (G.m+G.m)) : ℚ := if G.bidirectedArc e ∈ D then 1 else 0

@[expose] def moveCandidate (D N : Arcs G) (e : Fin (G.m+G.m)) : ℚ :=
  G.moveBase D e+(G.moveBase N e-G.moveBase D e)/(2*(G.moveSize D N : ℚ))

private def moveAffine (D : Arcs G) : (Arc G → ℝ) ≃ᵃ[ℝ] (Fin (G.m+G.m) → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ G.bidirectedArc).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ _ (fun e => G.arcIndicator D (G.bidirectedArc e)))

private theorem moveCandidate_cast (D N : Arcs G) :
    (fun e => (G.moveCandidate D N e : ℝ)) = G.moveAffine D (G.movePoint D N) := by
  funext e
  change (G.moveCandidate D N e : ℝ) = G.arcIndicator D (G.bidirectedArc e) + G.movePoint D N (G.bidirectedArc e)
  simp only [moveCandidate,movePoint,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat]
  have he (A : Arcs G) : (G.moveBase A e : ℝ) = G.arcIndicator A (G.bidirectedArc e) := by
    unfold moveBase arcIndicator
    split <;> simp_all
  rw [he D,he N]

theorem moveCandidate_arcCast (D N : Arcs G) (a : Arc G) :
    (G.moveCandidate D N (G.bidirectedArc.symm a) : ℝ) = G.arcIndicator D a + G.movePoint D N a := by
  have h := congrFun (G.moveCandidate_cast D N) (G.bidirectedArc.symm a)
  change _ = G.arcIndicator D (G.bidirectedArc (G.bidirectedArc.symm a)) +
    G.movePoint D N (G.bidirectedArc (G.bidirectedArc.symm a)) at h
  simpa only [Equiv.apply_symm_apply] using h

private theorem moveAffine_capPoint (D : Arcs G) (p : Fin (G.m+G.m) → ℚ) :
    G.moveAffine D (G.moveCapPoint p - G.arcIndicator D) = (fun e => (p e : ℝ)) := by
  funext e
  change G.arcIndicator D (G.bidirectedArc e)+(G.moveCapPoint p-G.arcIndicator D) (G.bidirectedArc e) = _
  simp only [Pi.sub_apply,moveCapPoint,Equiv.symm_apply_apply]
  ring

theorem moveCandidate_feasible {r : V G} {D N : Arcs G} (hD : G.packing r D) (hN : G.packing r N) (hn : N ≠ D) :
    G.moveScaled r D 1 (G.moveCandidate D N) := by
  apply (G.moveScaled_one_iff hD _).mpr
  have he : G.moveCapPoint (G.moveCandidate D N) - G.arcIndicator D = G.movePoint D N := by
    apply (G.moveAffine D).injective
    rw [G.moveAffine_capPoint,G.moveCandidate_cast]
  rw [he]
  exact G.movePoint_mem hN hn

private def slackLinear (r : V G) (i : (G.moveCuts r).Row) : (Fin (G.m+G.m) → ℝ) →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ (fun e => ((G.moveCuts r).normal i e : ℝ))

private def slackRhs (r : V G) (i : (G.moveCuts r).Row) : ℝ :=
  -((G.moveCuts r).slack 1 (fun _ => 0) i : ℝ)

private theorem slack_cast (r : V G) (y : Fin (G.m+G.m) → ℚ) (i : (G.moveCuts r).Row) :
    ((G.moveCuts r).slack 1 y i : ℝ) = G.slackLinear r i (fun e => (y e : ℝ)) - G.slackRhs r i := by
  change ((G.moveCuts r).slack 1 y i : ℝ) =
    (∑ e, ((G.moveCuts r).normal i e : ℝ) * (y e : ℝ)) - G.slackRhs r i
  rcases i with (e | e) | S
  · simp [slackRhs,RootedCuts.normal,RootedCuts.slack,apply_ite,ite_mul]
  · simp [slackRhs,RootedCuts.normal,RootedCuts.slack,apply_ite,ite_mul]; ring
  · have hZero : directedCutValue (G.moveCuts r).tail (G.moveCuts r).head (fun _ => (0 : ℚ)) S.val = 0 := by
      unfold directedCutValue
      simp
    simp only [slackRhs,RootedCuts.slack,hZero,sub_eq_add_neg,zero_add,Rat.cast_add,Rat.cast_neg,neg_neg]
    unfold directedCutValue
    rw [Rat.cast_sum]
    congr 1
    apply sum_congr rfl
    intro e _
    unfold RootedCuts.normal
    split <;> simp_all

set_option maxHeartbeats 650000 in
theorem moveFace_lex_neighbor {r : V G} {D : Arcs G} (hD : G.packing r D)
    {w : ℚ} {p y : Fin (G.m+G.m) → ℚ}
    (hy : G.moveScaled r D 1 y) (hf : (G.moveCuts r).inFace w p y)
    (hlex : ∀ q, G.moveScaled r D 1 q → (G.moveCuts r).inFace w p q →
      ∀ e : Fin (G.m+G.m), (∀ j : Fin (G.m+G.m), j.val < e.val → q j = y j) → q e ≤ y e) :
    ∃ N, G.neighbor r D N ∧ y = G.moveCandidate D N := by
  let A := G.moveAffine D
  let S := A '' G.movePointSet r D
  let u := G.moveCapPoint y - G.arcIndicator D
  let x (e : Fin (G.m+G.m)) : ℝ := y e
  let I := {i : (G.moveCuts r).Row // (G.moveCuts r).slack w p i = 0}
  let L (i : I) := G.slackLinear r i.val
  let b (i : I) := G.slackRhs r i.val
  have hAffine : A u = x := G.moveAffine_capPoint D y
  have hu : u ∈ G.moveSlice r D := (G.moveScaled_one_iff hD y).mp hy
  have hHull : A '' G.moveSlice r D = convexHull ℝ S := A.toAffineMap.image_convexHull _
  have hx : x ∈ convexHull ℝ S := hHull ▸ ⟨u,hu,hAffine⟩
  have hgen : ∀ q ∈ S, ∃ N, G.packing r N ∧ N ≠ D ∧ (fun e => (G.moveCandidate D N e : ℝ)) = q := by
    rintro q ⟨_,⟨N,⟨hN,hne⟩,rfl⟩,rfl⟩
    exact ⟨N,hN,hne,G.moveCandidate_cast D N⟩
  have hGerow (q : Fin (G.m+G.m) → ℝ) (hq : q ∈ S) (i : I) : b i ≤ L i q := by
    obtain ⟨N,hN,hne,rfl⟩ := hgen q hq
    have hc := (G.moveCandidate_feasible hD hN hne).1.2 i.val
    have hc' : (0 : ℝ) ≤ (((G.moveCuts r).slack 1 (G.moveCandidate D N) i.val : ℚ) : ℝ) := by exact_mod_cast hc
    exact sub_nonneg.mp ((G.slack_cast r (G.moveCandidate D N) i.val) ▸ hc')
  have hRows (q : Fin (G.m+G.m) → ℝ) (hq : q ∈ convexHull ℝ S) (i : I) : b i ≤ L i q := by
    have hC : Convex ℝ {v | b i ≤ L i v} := by
      intro a ha c hc u v hu hv huv
      change b i ≤ L i (u • a + v • c)
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact (by rw [← add_mul,huv,one_mul] : b i = u*b i+v*b i) ▸
        add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hc hv)
    exact convexHull_min (fun q hq => hGerow q hq i) hC hq
  have hxT : ∀ i : I, L i x = b i := by
    intro i
    have hi := G.slack_cast r y i.val
    rw [hf.2 i.val i.property,Rat.cast_zero] at hi
    exact sub_eq_zero.mp hi.symm
  have hEq := convexHull_tight_rows S L b hGerow
  have hT : x ∈ convexHull ℝ {q ∈ S | ∀ i : I, L i q = b i} := hEq.symm ▸ ⟨hx,hxT⟩
  have hLex : ∀ q ∈ {q ∈ S | ∀ i : I, L i q = b i}, ∀ e,
      (∀ j : Fin (G.m+G.m), j.val < e.val → q j = x j) → q e ≤ x e := by
    intro q hq e hPrev
    obtain ⟨N,hN,hne,rfl⟩ := hgen q hq.1
    let z := G.moveCandidate D N
    have hz := G.moveCandidate_feasible hD hN hne
    have hFace : (G.moveCuts r).inFace w p z := by
      refine ⟨hz.1,fun i hi => ?_⟩
      have hh := hq.2 ⟨i,hi⟩
      have he := G.slack_cast r z i
      have hh' : G.slackLinear r i (fun e => (z e : ℝ)) = G.slackRhs r i := hh
      rw [hh',sub_self] at he
      exact_mod_cast he
    have hb := hlex z hz hFace e (fun j hj => by
      have h := hPrev j hj
      change (z j : ℝ) = (y j : ℝ) at h
      exact_mod_cast h)
    change (z e : ℝ) ≤ (y e : ℝ)
    exact_mod_cast hb
  have hXext := extreme_of_lex_generators hT hLex
  rw [hEq] at hXext
  have hv := extreme_of_tight_rows L b hRows hXext
  have huv : u ∈ (G.moveSlice r D).extremePoints ℝ := by
    refine mem_extremePoints.mpr ⟨hu,?_⟩
    intro a ha c hc hseg
    have hseg' : x ∈ openSegment ℝ (A a) (A c) := by
      rw [← hAffine]
      exact (image_openSegment ℝ A.toAffineMap a c) ▸ ⟨u,hseg,rfl⟩
    have h := (mem_extremePoints.mp hv).2 (A a) (hHull ▸ ⟨a,ha,rfl⟩) (A c) (hHull ▸ ⟨c,hc,rfl⟩) hseg'
    exact ⟨A.injective (h.1.trans hAffine.symm),A.injective (h.2.trans hAffine.symm)⟩
  obtain ⟨N,hN,hn,he⟩ := G.moveSlice_extreme_is_move huv
  have hNe := G.moveSlice_vertex_is_neighbor hD hN hn (he.symm ▸ huv)
  refine ⟨N,hNe,?_⟩
  have he' : (fun e => (G.moveCandidate D N e : ℝ)) = x := by rw [G.moveCandidate_cast,he]; exact hAffine
  funext e
  have h := congrFun he' e
  change (G.moveCandidate D N e : ℝ) = (y e : ℝ) at h
  exact_mod_cast h.symm

end WeightedECSS.Graph
