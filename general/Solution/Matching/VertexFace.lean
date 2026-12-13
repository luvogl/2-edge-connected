module

public import Solution.Matching.LineBoundary
import all Solution.Matching.LineBoundary
import all Solution.Matching.ResidualLine
import all Solution.Optimization.ExactLP.TerminalCover.ConePeeling
import all Solution.Optimization.ExactLP.TerminalCover.MatchingTightDirections
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionBoundary
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionBounds
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeelBounds
import Solution.Optimization.ExactLP.Imports

/-! Follow a normalized residual to a perfect matching within its original face. -/

public section
noncomputable section
set_option autoImplicit false
open Finset

namespace WeightedECSS.ExactLP

private abbrev FacePoint (m : ℕ) := Option (Fin m) → ℚ
private abbrev FaceRows (n m : ℕ) := List (MatchingConeRow (Fin n) (Fin m))

private def faceRank {n m : ℕ} (ends : Fin m → Fin n × Fin n) (p : FacePoint m)
    (known : FaceRows n m) : ℕ :=
  Module.finrank ℚ (matchingKnownDirections ends known) + matchingPeelDimension ends p

private theorem face_rank_le {n m : ℕ} (ends : Fin m → Fin n × Fin n) (p : FacePoint m)
    (known : FaceRows n m) : faceRank ends p known ≤ 2*(m+1) := by
  have h := Submodule.finrank_le (matchingKnownDirections ends known)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_option,Fintype.card_fin] at h
  have hr := matching_peel_dimension_le ends p
  rw [Fintype.card_fin] at hr
  unfold faceRank
  omega

private structure FacePointOK {n m : ℕ} (ends : Fin m → Fin n × Fin n) (start p : FacePoint m)
    (known : FaceRows n m) : Prop where
  feasible : ScaledPerfectMatching ends p
  unit : p none = 1
  tight : p ∈ coneTightSpace (matchingConeRows ends) start
  known : ∀ r ∈ known, matchingConeRows ends r p = 0

private theorem face_add_row {n m : ℕ} (ends : Fin m → Fin n × Fin n) (start p : FacePoint m)
    (known : FaceRows n m) (h : FacePointOK ends start p known) (r : MatchingConeRow (Fin n) (Fin m))
    (hr : MatchingProbeCertificate ends p 0 known (some r)) :
    FacePointOK ends start p (r::known) ∧ faceRank ends p (r::known) < faceRank ends p known := by
  refine ⟨⟨h.feasible,h.unit,h.tight,?_⟩,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hr.1
    · exact h.known _ hj
  · exact Nat.add_lt_add_right (Submodule.finrank_lt_finrank_of_lt hr.2) _

private theorem face_advance {n m : ℕ} (ends : Fin m → Fin n × Fin n) (start p d : FacePoint m)
    (known : FaceRows n m) (h : FacePointOK ends start p known)
    (hd : MatchingDegreeDirection ends d) (hTight : d ∈ coneTightSpace (matchingConeRows ends) p)
    (t : ℚ) (ht : MatchingDirectionBoundary ends p d t) :
    FacePointOK ends start (p+t • d) known ∧ faceRank ends (p+t • d) known < faceRank ends p known := by
  have hPres := matching_direction_keeps_tight_rows ends p d hTight t
  refine ⟨⟨(ht.maximal t ht.positive.le).mpr le_rfl,?_,?_,fun r hr => hPres r (h.known r hr)⟩,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hd.1,h.unit,mul_zero,add_zero]
  · exact (mem_cone_tight_space _ _ _).mpr fun r hr => hPres r ((mem_cone_tight_space _ _ _).mp h.tight r hr)
  · obtain ⟨r,hSlope,hRatio⟩ := ht.limiting
    have hu : matchingConeRows ends r p ≠ 0 := fun hRow =>
      hSlope.ne ((mem_cone_tight_space _ _ _).mp hTight r hRow)
    have hNext : matchingConeRows ends r (p+t • d) = 0 := by
      rw [matching_direction_row_eval,hRatio,div_mul_cancel₀ _ (neg_ne_zero.mpr hSlope.ne),sub_self]
    have hRank := Submodule.finrank_lt_finrank_of_lt
      (cone_tight_space_lt (matchingConeRows ends) p (p+t • d) hPres ⟨r,hu,hNext⟩)
    exact Nat.add_lt_add_left hRank _

private theorem face_edge_le_mass {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (hn : ∀ e, (ends e).1 ≠ (ends e).2) (p : FacePoint m) (hp : ScaledPerfectMatching ends p) (e : Fin m) :
    0 ≤ p (some e) ∧ p (some e) ≤ p none := by
  refine ⟨hp.nonneg (some (.inl e)),?_⟩
  rw [← hp.degree (ends e).1]
  exact single_le_sum (fun j _ => hp.nonneg (some (.inl j)))
    ((matchingCut_singleton_mem ends hn _ _).mpr (Or.inl rfl))

private theorem face_boundary_grid {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (p d : FacePoint m) (D K L : ℕ) (hGrid : ∀ i, OnRationalGrid D (p i))
    (hDir : MatchingDirectionGrid d L K) (t : ℚ) (ht : MatchingDirectionBoundary ends p d t) :
    ∃ b : ℕ, 0 < b ∧ b ≤ 2^(3*L) ∧ ∀ i, OnRationalGrid (D*b) ((p+t • d) i) := by
  obtain ⟨r,hSlope,hRatio⟩ := ht.limiting
  obtain ⟨b,hb,hbVal,_,hNew⟩ := matching_direction_boundary_on_grid ends p d D K hGrid hDir.grid
    r hSlope hDir.positive t hRatio
  refine ⟨b,hb,?_,hNew⟩
  have hk : (K:ℚ) ≤ (2:ℚ)^L := by exact_mod_cast hDir.denominator
  exact_mod_cast show (b:ℚ) ≤ (2:ℚ)^(3*L) by
    rw [hbVal,← abs_of_neg hSlope,show 3*L = L+2*L by omega,pow_add]
    exact mul_le_mul hk ((matching_cone_row_abs_le_direction_size ends d r).trans hDir.size)
      (abs_nonneg _) (by positivity)

end WeightedECSS.ExactLP
