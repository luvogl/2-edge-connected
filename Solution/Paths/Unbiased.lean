module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
public import Solution.Paths.LayerStates
import Solution.Paths.Ports
import Solution.Paths.TerminalLinks
import Solution.Probability.Expectation

/-! The layered matching weights have the intended arc marginals. -/

public section
noncomputable section
open Finset hiding expect
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph

private lemma nextLayer_not_two_cycle {l : ℕ} (hl : 3 ≤ l) (i j : Fin l) :
    ¬ (j = nextLayer i ∧ i = nextLayer j) := by
  rintro ⟨hij, hji⟩
  have hi := i.isLt
  have hj := j.isLt
  have h₁ := congrArg Fin.val hij
  have h₂ := congrArg Fin.val hji
  rw [nextLayer_val] at h₁ h₂
  split at h₁ <;> split at h₂ <;> omega

private lemma layerPair_sum {l : ℕ} (m : ℝ) (f g : Bool → ℝ)
    (hf : f true + f false = 1) (hg : g true + g false = 1) :
    (∑ p : Fin l × Bool, ∑ q : Fin l × Bool,
      if q.1 = nextLayer p.1 then m * f p.2 * g q.2 else 0) = (l : ℝ) * m := by
  have hinner (p : Fin l × Bool) :
      (∑ q : Fin l × Bool, if q.1 = nextLayer p.1 then m * f p.2 * g q.2 else 0) = m * f p.2 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i : Fin l, if i = nextLayer p.1 then (m * f p.2) * (g true + g false) else 0 := by
        apply sum_congr rfl
        intro i _
        rw [Fintype.sum_bool]
        by_cases hi : i = nextLayer p.1 <;> simp [hi, mul_add]
      _ = _ := by simp [hg]
  simp only [hinner, Fintype.sum_prod_type, Fintype.sum_bool, ← mul_add, hf, mul_one,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma arc_components_ne (G : Graph) (a : Arc G) (ha : a.1 ∈ G.terminalLinks) :
    G.comp (G.arcEnds a).1 ≠ G.comp (G.arcEnds a).2 := by
  obtain ⟨e, b⟩ := a
  have hlo := (terminalLinks_spec G).mp ha |>.1
  have hj : ¬ G.joined G.free (G.ends e).1 (G.ends e).2 := by
    classical
    exact (mem_filter.mp hlo).2
  have hne : G.comp (G.ends e).1 ≠ G.comp (G.ends e).2 := by
    intro h
    exact hj ((component_eq_iff G _ _ _).mp (congrArg Subtype.val h))
  cases b
  · simpa [arcEnds] using hne
  · simpa [arcEnds] using Ne.symm hne

private lemma arc_expect (G : Graph) {l : ℕ} (hl : 0 < l) (x : Point G)
    (w : List (G.levelState l × ℝ)) (hw : G.admissible w) (a : Arc G) :
    expect w (fun s => G.y s x a) = if a.1 ∈ G.terminalLinks then x a.1 / 2 else 0 := by
  classical
  by_cases ha : a.1 ∈ G.terminalLinks
  · let u := (G.arcEnds a).1
    let v := (G.arcEnds a).2
    let f (p q : Fin l × Bool) : ℝ :=
      if q.1 = nextLayer p.1 then 2 * (l : ℝ) * x a.1 * portValue G u true p.2 * portValue G v false q.2 else 0
    have hy (s : G.levelState l) : G.y s x a = f (s (G.comp u)) (s (G.comp v)) := by
      unfold y
      change (if a.1 ∈ G.terminalLinks ∧ (s (G.comp v)).1.val = ((s (G.comp u)).1.val + 1) % l then
        2 * (l : ℝ) * x a.1 * G.port s u true * G.port s v false else 0) = _
      simp only [ha, true_and, f, Fin.ext_iff, nextLayer, portValue_eq]
    simp only [hy, ite_eq_left ha]
    rw [admissible_pair_expect G w hw (arc_components_ne G a ha)]
    rw [layerPair_sum _ _ _ (portValue_sum G u true) (portValue_sum G v false)]
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    field_simp
  · simp [expect, y, ha]

lemma advance_of_y_pos (G : Graph) {l : ℕ} (s : G.levelState l) (x : Point G)
    (a : Arc G) (h : 0 < G.y s x a) :
    (s (G.comp (G.arcEnds a).2)).1 = nextLayer (s (G.comp (G.arcEnds a).1)).1 := by
  classical
  unfold y at h
  change 0 < (if a.1 ∈ G.terminalLinks ∧
      (s (G.comp (G.arcEnds a).2)).1.val = ((s (G.comp (G.arcEnds a).1)).1.val + 1) % l then
    2 * (l : ℝ) * x a.1 * G.port s (G.arcEnds a).1 true * G.port s (G.arcEnds a).2 false else 0) at h
  split at h
  · rename_i hc
    exact Fin.ext hc.2
  · exact (lt_irrefl _ h).elim

lemma no_opposite_arc (G : Graph) {l : ℕ} (hl : 3 ≤ l) (s : G.levelState l) (x : Point G)
    (e : E G) : ¬ (0 < G.y s x (e,true) ∧ 0 < G.y s x (e,false)) := by
  rintro ⟨h₁, h₂⟩
  have ha := advance_of_y_pos G s x _ h₁
  have hb := advance_of_y_pos G s x _ h₂
  simp only [arcEnds, ite_true, Prod.fst_swap, Prod.snd_swap] at ha
  simp only [arcEnds, Bool.false_eq_true, ite_false] at hb
  exact nextLayer_not_two_cycle hl _ _ ⟨ha, hb⟩

private lemma expect_arc_sum (G : Graph) {l : ℕ} (hl : 0 < l) (x : Point G)
    (w : List (G.levelState l × ℝ)) (hw : G.admissible w) (c : E G → ℝ) :
    expect w (fun s => ∑ a : Arc G, c a.1 * G.y s x a) = ∑ e ∈ G.terminalLinks, c e * x e := by
  classical
  simp only [expect_finset_sum, expect_mul_left, arc_expect G hl x w hw]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  calc
    _ = ∑ e : E G, if e ∈ G.terminalLinks then c e * x e else 0 := by
      apply sum_congr rfl
      intro e _
      by_cases he : e ∈ G.terminalLinks
      · simp [he]; ring
      · simp [he]
    _ = _ := by
      rw [← sum_filter]
      simp

/-- lem:unbiased -/
theorem unbiased (G : Graph) (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    (w : List (G.levelState (layers K) × ℝ)) (hw : G.admissible w) :
    (∀ e ∈ G.terminalLinks, ∀ b : Bool, expect w (fun s => G.y s x (e,b)) = x e/2) ∧
    (∀ s : G.levelState (layers K), ∀ e, ¬ (0 < G.y s x (e,true) ∧ 0 < G.y s x (e,false))) ∧
    expect w (fun s => ∑ a : Arc G, G.y s x a) = (∑ e ∈ G.terminalLinks, x e) ∧
    expect w (fun s => ∑ a : Arc G, G.c a.1 * G.y s x a) ≤ G.spend x G.terminalLinks ∧
    G.spend x G.terminalLinks ≤ G.z x := by
  have hl := layers_at_least_three hx.1.1
  have hl' : 0 < layers K := by omega
  refine ⟨?_, fun s e => no_opposite_arc G hl s x e, ?_, ?_, ?_⟩
  · intro e he b
    simpa only [ite_eq_left he] using arc_expect G hl' x w hw (e,b)
  · simpa only [one_mul] using expect_arc_sum G hl' x w hw (fun _ => 1)
  · exact (expect_arc_sum G hl' x w hw (fun e => (G.c e : ℝ))).le
  · exact spend_le_z G hx.1.2.2.2.2 ((terminalLinks_subset G).trans (lo_subset_links G))

end BoundedWeights
