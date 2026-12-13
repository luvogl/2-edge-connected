module

public import Solution.Rounding.GuideSearchOracle
public import Solution.Rounding.SearchParameters
import all Solution.Rounding.EllipsoidSearch
import all Solution.Rounding.SearchRegion
import all Solution.Rounding.SearchParameters
import all Solution.Optimization.ExactLP.Slack.EllipsoidProgress
import Mathlib.Tactic

/-! Specialize the ellipsoid loop to the graph rounding oracle.
A purchase produces an objective cut and updates the incumbent. -/

public section
noncomputable section
open Finset
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Rounding
open Graph ExactLP

@[expose] def GuideOracleCorrect (oracle assembly : Machine) : Prop :=
  ∀ (G : Graph) (g : Guide G), G.context (realPoint g) →
    (∃ H, oracle.runs (graphWord G ++ guideWord g) (false :: setWord H) ∧ G.feasible H ∧
      (G.price H : ℝ) ≤ oracleFactor * G.z (realPoint g)) ∨
    ∃ w, oracle.runs (graphWord G ++ guideWord g) (true :: w) ∧ G.separatesDiamond assembly (realPoint g) w

structure SearchInstance where
  G : Graph
  normal : G.normal
  feasible : G.feasible univ
  notFree : ¬ G.feasible G.free
  flexible : G.fixedEdges ≠ univ

namespace SearchInstance

variable (a : SearchInstance)

lemma two_vertices : 2 ≤ a.G.n := by
  by_contra! h
  apply a.notFree
  intro S hS
  have hp := card_pos.mpr hS.1
  have hc : S.card < a.G.n := by
    simpa only [card_univ,Fintype.card_fin] using
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hS.2⟩)
  omega

lemma left_has_positive_price : ∃ e : E a.G, e ∉ a.G.fixedEdges ∧ 0 < a.G.c e := by
  obtain ⟨e,he⟩ := not_forall.mp (fun h => a.flexible (eq_univ_of_forall h))
  have hFree : e ∉ a.G.free := fun hf => he ((a.G.mem_fixedEdges e).mpr (Or.inl hf))
  exact ⟨e,he,lt_of_le_of_ne (a.G.nonneg e) (fun h => hFree ((a.G.mem_free_iff e).mpr h.symm))⟩

@[reducible, expose] def probe (c : Fin (Dimension a.G) → ℚ) : GuideProbe := ⟨a.G,project a.G c⟩

variable {oracle assembly : Machine} (ho : GuideOracleCorrect oracle assembly)
  (ha : assembles assembly qGrid largeL)

include ho in
lemma probe_exists (c : Fin (Dimension a.G) → ℚ) :
    ∃ r : ProbeAnswer a.G,(GuideProbe.query oracle).runs (a.probe c).word r.word ∧ r.valid assembly (a.probe c).g :=
  GuideProbe.query_runs oracle assembly ho (a.probe c) a.two_vertices a.normal a.feasible a.notFree
    (fun e he => if_pos ((a.G.mem_fixedEdges e).mpr (Or.inl he)))

def answer (c : Fin (Dimension a.G) → ℚ) : ProbeAnswer a.G :=
  (a.probe_exists ho c).choose

lemma answer_run (c : Fin (Dimension a.G) → ℚ) :
    (GuideProbe.query oracle).runs (a.probe c).word (a.answer ho c).word :=
  (a.probe_exists ho c).choose_spec.1

lemma answer_valid (c : Fin (Dimension a.G) → ℚ) :
    (a.answer ho c).valid assembly (a.probe c).g :=
  (a.probe_exists ho c).choose_spec.2

private lemma all_one_project : project a.G (fun _ : Fin (Dimension a.G) => (1 : ℝ)) = a.G.incidence univ := by
  funext e
  simp [project,incidence]

include ha in
lemma nonzero (c : Fin (Dimension a.G) → ℚ) :
    liftNormal a.G (a.answer ho c).normal ≠ 0 := by
  let r := a.answer ho c
  have hv := a.answer_valid ho c
  change r.valid assembly (a.probe c).g at hv
  cases hBuy : r.buy with
  | none =>
    have hh := (relaxation_valid assembly ha a.G (by have := a.two_vertices; omega) a.normal a.feasible).1
      univ ⟨a.feasible,subset_univ _⟩
    have hu := a.all_one_project
    unfold ProbeAnswer.valid at hv
    rw [hBuy] at hv
    have hlt := hv _ hh
    change a.G.dot r.normal (a.G.incidence univ) < a.G.dot r.normal (realPoint (project a.G c)) at hlt
    rw [real_project,← hu] at hlt
    exact normal_nonzero a.G (liftNormal_lt a.G hlt)
  | some H =>
    unfold ProbeAnswer.valid at hv
    rw [hBuy] at hv
    obtain ⟨e,he,hp⟩ := a.left_has_positive_price
    intro hz
    have h := congrFun hz (Fin.castAdd 2 e)
    have h' : (a.G.c e : ℚ) = 0 := by
      have hN : (a.answer ho c).normal = a.G.c := hv.1
      simpa only [liftNormal,Fin.addCases_left,hN,he,ite_false,Pi.zero_apply] using h
    exact hp.ne' h'

lemma purchase_valid (c : Fin (Dimension a.G) → ℚ) (H : Edges a.G) (h : H ∈ (a.answer ho c).buy) :
    a.G.feasible H := by
  have hv := a.answer_valid ho c
  unfold ProbeAnswer.valid at hv
  rw [show (a.answer ho c).buy = some H from h] at hv
  exact hv.2.1

lemma side (c : Fin (Dimension a.G) → ℚ)
    (hBad : ∀ H ∈ (a.answer ho c).buy,targetFactor*a.G.zDiamond assembly < (a.G.price H : ℝ))
    (y : Fin (Dimension a.G) → ℝ) (hy : y ∈ region a.G assembly) :
    dotAt a.G (liftNormal a.G (a.answer ho c).normal) y ≤
      dotAt a.G (liftNormal a.G (a.answer ho c).normal) (fun i => (c i : ℝ)) := by
  let r := a.answer ho c
  have hv := a.answer_valid ho c
  change r.valid assembly (a.probe c).g at hv
  unfold ProbeAnswer.valid at hv
  apply liftNormal_le
  cases hBuy : r.buy with
  | none =>
    rw [hBuy] at hv
    have hh := hv (project a.G y) hy.2.1
    change a.G.dot r.normal (project a.G y) < a.G.dot r.normal (realPoint (project a.G c)) at hh
    rw [real_project] at hh
    exact hh.le
  | some H =>
    rw [hBuy] at hv
    have h1 := hBad H hBuy
    have hb := hy.2.2.trans_lt (h1.trans_le hv.2.2)
    have hz := le_of_lt (lt_of_mul_lt_mul_left hb oracleFactor_pos.le)
    change a.G.z (project a.G y) ≤ a.G.z (realPoint (project a.G c)) at hz
    rw [real_project,Graph.z_eq_dot,Graph.z_eq_dot] at hz
    change a.G.dot r.normal _ ≤ a.G.dot r.normal _
    rwa [hv.1]

@[expose] def plan : CutPlan (Dimension a.G) (Edges a.G) where
  feasible := a.G.feasible
  cost := fun H => (a.G.price H : ℝ)
  start := univ
  start_ok := a.feasible
  goal := targetFactor*a.G.zDiamond assembly
  region := region a.G assembly
  trial := fun c => ⟨liftNormal a.G (a.answer ho c).normal,(a.answer ho c).buy⟩
  nonzero := a.nonzero ho ha
  buy_ok := a.purchase_valid ho
  bad_side := a.side ho

private theorem plan_correct :
    let L := precisionLength a.G
    let H := ((a.plan ho ha).run L (CutPlan.steps (n := Dimension a.G) L)).2
    a.G.feasible H ∧ (a.G.price H : ℝ) ≤ targetFactor*a.G.zDiamond assembly := by
  have hn : 2 ≤ Dimension a.G := by unfold Dimension; omega
  have hn' : 1 ≤ a.G.n := by have := a.two_vertices; omega
  let L := precisionLength a.G
  have hb := region_ball a.G assembly ha hn' a.normal a.feasible a.notFree L
    (lpEllipsoidInnerExponent L (Dimension a.G)) (paid_price a.G) (full_price_bound a.G) (inner_large a.G)
  exact (a.plan ho ha).search_correct L hn (fun _ hy => hy.1) hb

end SearchInstance
end WeightedECSS.Rounding
