module

public import Solution.Matching.VertexTick
public import Solution.Machines.UnaryPolynomial
import all Solution.Matching.VertexTick
import all Solution.Matching.VertexEncoding
import all Solution.Matching.VertexFace
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionLPEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingResidualEncoding
import all Solution.Optimization.ExactLP.TerminalCover.MatchingDirectionBounds
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeelBounds
import all Solution.Optimization.ExactLP.TerminalCover.MatchingPeeling
import all Solution.Optimization.ExactLP.Slack.LPCertificate
import all Solution.Optimization.ExactLP.WordEncoding
import all Solution.Optimization.ExactLP.Machines.Composition
import Solution.Machines.Framing
import Mathlib.Tactic

/-! Dimension and bit budgets for the encoded vertex walk. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS
open Polynomial
open Finset

namespace WeightedECSS.ExactLP

private def faceSteps : Polynomial ℕ := 2*X+3
private def faceKnownWidth : Polynomial ℕ := faceSteps*(10*X+7)
private def faceDirectionBound : Polynomial ℕ :=
  (polyMachineOutputBound matchingDirectionSearchMachine).comp (2*X+1+faceKnownWidth)+5
private def faceGridBound : Polynomial ℕ := X+3*faceDirectionBound*faceSteps
private def faceRationalWidth : Polynomial ℕ := 4*faceGridBound+7
private def faceResidualWidth : Polynomial ℕ := 2*X+2+(X+2)*faceRationalWidth
private def faceWidth : Polynomial ℕ := 2*faceResidualWidth+1+faceKnownWidth

private theorem residual_packet_sizes (G : Instance) (p : FacePoint G.m) :
    let l := (matchingResidualInputWord G p).length
    G.n ≤ l ∧ G.m ≤ l ∧ (graphWord G).length ≤ l ∧ (∑ i, (ratWord (p i)).length) ≤ l := by
  let l := (matchingResidualInputWord G p).length
  have hw : l = 2*(graphWord G).length+1 +
      (2*(ratWord (p none)).length+1+(pointWord (G := G) (fun e => p (some e))).length) := by
    simp only [l,matchingResidualInputWord,slack_context_word_length]
  have hGraph : (graphWord G).length ≤ l := by omega
  obtain ⟨hn,_,hm⟩ := enough_bits_for_graph_sizes G
  refine ⟨hn.trans hGraph,hm.trans hGraph,hGraph,?_⟩
  change (∑ i, (ratWord (p i)).length) ≤ l
  rw [Fintype.sum_option,hw,matching_point_wire_length]
  omega

private theorem face_steps_eval (l : ℕ) : faceSteps.eval l = 2*l+3 := by
  simp [faceSteps]

private theorem face_known_width_eval (l : ℕ) : faceKnownWidth.eval l = faceSteps.eval l*(10*l+7) := by
  simp [faceKnownWidth]

private theorem face_direction_bound_eval (l : ℕ) :
    faceDirectionBound.eval l = (polyMachineOutputBound matchingDirectionSearchMachine).eval
      (2*l+1+faceKnownWidth.eval l)+5 := by
  simp [faceDirectionBound,Polynomial.eval_comp]

private theorem face_grid_bound_eval (l : ℕ) :
    faceGridBound.eval l = l+3*faceDirectionBound.eval l*faceSteps.eval l := by
  simp [faceGridBound]

private theorem face_width_eval (l : ℕ) :
    faceWidth.eval l = 2*(2*l+2+(l+2)*(4*faceGridBound.eval l+7))+1+faceKnownWidth.eval l := by
  simp [faceWidth,faceResidualWidth,faceRationalWidth]

private theorem face_known_word_bound (G : Instance) (known : FaceRows G.n G.m)
    (l : ℕ) (hn : G.n ≤ l) (hm : G.m ≤ l) (hRows : known.length ≤ faceSteps.eval l) :
    (matchingDirectionKnownRowsWord G known).length ≤ faceKnownWidth.eval l := by
  have h := matching_direction_search_word_length G known
  rw [matchingDirectionSearchWord,slack_context_word_length] at h
  have hh : (matchingDirectionKnownRowsWord G known).length ≤ known.length*(6*G.n+4*G.m.size+7) := by omega
  have hSize : G.m.size ≤ l := Nat.size_le.mpr (hm.trans_lt Nat.lt_two_pow_self)
  rw [face_known_width_eval]
  exact hh.trans (Nat.mul_le_mul hRows (by omega))

private theorem face_len_direction_bound (G : Instance) (known : FaceRows G.n G.m)
    (l : ℕ) (hn : G.n ≤ l) (hm : G.m ≤ l) (hg : (graphWord G).length ≤ l)
    (hRows : known.length ≤ faceSteps.eval l) : DirectionLength G known ≤ faceDirectionBound.eval l := by
  rw [DirectionLength,face_direction_bound_eval]
  apply Nat.add_le_add_right
  apply serial_polynomial_mono
  rw [matchingDirectionSearchWord,slack_context_word_length]
  have hh := face_known_word_bound G known l hn hm hRows
  omega

private theorem rational_grid_word_length (D B : ℕ) (hD : 0 < D) (hB : D ≤ 2^B) (q : ℚ)
    (hq : OnRationalGrid D q) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (ratWord q).length ≤ 4*B+7 := by
  obtain ⟨hDen,hNum⟩ := rational_grid_unit_bits hD hq h0 h1
  have he := Nat.size_le_size (hDen.trans hB)
  have hn := Nat.size_le_size (hNum.trans hB)
  rw [Nat.size_pow] at he hn
  rw [rat_word_length]
  omega

private theorem grid_residual_word_length (G : Instance) (p : FacePoint G.m) (l D B : ℕ)
    (hg : (graphWord G).length ≤ l) (hm : G.m ≤ l)
    (hD : 0 < D) (hB : D ≤ 2^B) (hGrid : ∀ i, OnRationalGrid D (p i))
    (hFeas : ScaledPerfectMatching G.link p) (hMass : p none ≤ 1) :
    (matchingResidualInputWord G p).length ≤ 2*l+2+(l+2)*(4*B+7) := by
  let width := 4*B+7
  have hMassW : (ratWord (p none)).length ≤ width :=
    rational_grid_word_length D B hD hB _ (hGrid none) (hFeas.nonneg none) hMass
  have hp (e : Fin G.m) : (ratWord (p (some e))).length ≤ width := by
    obtain ⟨h0,h1⟩ := face_edge_le_mass G.link G.link_loopless p hFeas e
    exact rational_grid_word_length D B hD hB _ (hGrid (some e)) h0 (h1.trans hMass)
  have hPoint : (pointWord (G := G) (fun e => p (some e))).length ≤ l*width := by
    rw [matching_point_wire_length]
    calc
      _ ≤ ∑ _e : Fin G.m, width := sum_le_sum fun e _ => hp e
      _ = G.m*width := by simp
      _ ≤ l*width := Nat.mul_le_mul_right _ hm
  rw [matchingResidualInputWord,slack_context_word_length,slack_context_word_length]
  change 2*(graphWord G).length+1+(2*(ratWord (p none)).length+1+_) ≤ 2*l+2+(l+2)*width
  rw [Nat.add_mul]
  omega

private theorem face_state_length (G : Instance) (p : FacePoint G.m) (known : FaceRows G.n G.m)
    (l D : ℕ) (hg : (graphWord G).length ≤ l) (hn : G.n ≤ l) (hm : G.m ≤ l)
    (hRows : known.length ≤ faceSteps.eval l)
    (hD : 0 < D) (hB : D ≤ 2^faceGridBound.eval l) (hGrid : ∀ i, OnRationalGrid D (p i))
    (hFeas : ScaledPerfectMatching G.link p) (hMass : p none ≤ 1) :
    (faceStateWord G p known).length ≤ faceWidth.eval l := by
  have hr := grid_residual_word_length G p l D (faceGridBound.eval l) hg hm hD hB hGrid hFeas hMass
  have hk := face_known_word_bound G known l hn hm hRows
  rw [faceStateWord,frameWord_length,face_width_eval]
  omega

end WeightedECSS.ExactLP
