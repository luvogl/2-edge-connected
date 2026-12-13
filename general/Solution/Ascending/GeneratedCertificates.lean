module

public import Solution.Terminal.FreshRows
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic

/-! Generated rows are valid on ordinary points. A penalty with proper
recorded shores contributes an integer on every feasible incidence vector. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem generated_nonneg {x : Point G} (hx : G.ordinary x) {f : Point G → ℝ}
    (hf : G.generated 2 f) : 0 ≤ f x := by
  obtain ⟨rows,hr,he⟩ := hf
  have hrow (row : OrdinaryRow G) (h : G.allowed row) : 0 ≤ G.rowSlack x row := by
    cases row with
    | lower e => exact (hx.1.1 e).1
    | upper e => exact sub_nonneg.mpr (hx.1.1 e).2
    | installed e => exact sub_nonneg.mpr (hx.2 e h).ge
    | cut S => exact sub_nonneg.mpr (hx.1.2 S h)
  have h : 0 ≤ (rows.map (G.rowSlack x)).sum := by
    apply List.sum_nonneg
    intro a ha
    obtain ⟨row,hrow',rfl⟩ := List.mem_map.mp ha
    exact hrow row (hr row hrow')
  have he' := he x
  push_cast at he'
  linarith only [h,he']

private theorem natural_sum {α : Type} (f : α → ℝ) (s : List α)
    (h : ∀ a ∈ s, ∃ n : ℕ, f a = n) : ∃ n : ℕ, (s.map f).sum = n := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons a s ih =>
    obtain ⟨n,hn⟩ := h a List.mem_cons_self
    obtain ⟨m,hm⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact ⟨n+m,by simp only [List.map_cons,List.sum_cons,hn,hm,Nat.cast_add]⟩

theorem evalPenalty_integral (P : Penalty G) {O : Edges G} (hO : G.integral O)
    (hP : ∀ S ∈ P.cuts, G.proper S) : ∃ n : ℕ, G.evalPenalty P (G.incidence O) = n := by
  obtain ⟨n,hn⟩ := natural_sum (G.incidence O) P.coords (fun e _ => by
    by_cases h : e ∈ O
    · exact ⟨1,by simp [incidence,h]⟩
    · exact ⟨0,by simp [incidence,h]⟩)
  obtain ⟨m,hm⟩ := natural_sum (fun S => G.mass (G.incidence O) (G.cut univ S) - 2) P.cuts (fun S h => by
    refine ⟨(G.cut O S).card - 2,?_⟩
    rw [G.mass_cut_incidence,Nat.cast_sub (hO.1 S (hP S h)),Nat.cast_ofNat])
  exact ⟨n+m,by simp only [evalPenalty,hn,hm,Nat.cast_add]⟩

theorem Climb.cert_of_generated {a : Climb G} (ha : a.valid) {i : ℕ} {A : Edges G} {S : Shore G}
    {b : ℝ} {P : Penalty G} (hP : ∀ S ∈ P.cuts, G.proper S) (hle : G.evalPenalty P a.x ≤ b)
    (h : G.generated 2 (fun x => G.mass x (G.cut (a.reserve i A ∪ a.rest i) S) + G.evalPenalty P x - 1)) :
    a.cert i A S b P := by
  have hmul := G.generated_nonneg ha.1.2.2.2.1 h
  refine ⟨hP,hle,by linarith only [hmul],?_⟩
  intro O ho
  have h := G.generated_nonneg (G.ordinary_incidence ho) h
  exact ⟨by linarith only [h],G.evalPenalty_integral P ho hP⟩

end WeightedECSS.Graph
