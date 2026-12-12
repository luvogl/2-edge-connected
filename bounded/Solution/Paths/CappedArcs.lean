module

public import Solution.Paths.LoadBanks
public import Solution.Paths.MatchingLoads
import Solution.Graph.DegreeAccounting
import Solution.Paths.TerminalLinks

/-! Capping rational layer weights preserves support and loses at most the overload. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

@[expose] def guidePort {l : ℕ} (s : G.levelState l) (v : V G) (b : Bool) : ℚ := by
  classical
  exact if G.degree G.free v = 0 then 1/2 else
    let first := ∀ u ∈ G.terminals (G.component G.free v), v ≤ u
    if decide first == ((s (G.comp v)).2 == b) then 1 else 0

private lemma cast_guidePort {l : ℕ} (s : G.levelState l) (v : V G) (b : Bool) :
    (guidePort G s v b : ℝ) = G.port s v b := by
  classical
  by_cases h : G.degree G.free v = 0
  · norm_num [port,guidePort,h]
  · simp only [port,guidePort,ite_eq_right h]
    split <;> norm_num

@[expose] def guideArcWeight {l : ℕ} (s : G.levelState l) (g : Guide G) (a : Arc G) : ℚ := by
  classical
  let (v,w) := G.arcEnds a
  exact if a.1 ∈ G.terminalLinks ∧ (s (G.comp w)).1.val = ((s (G.comp v)).1.val + 1) % l then
    2*l*g a.1*guidePort G s v true*guidePort G s w false else 0

private lemma cast_guideArcWeight {l : ℕ} (s : G.levelState l) (g : Guide G) (a : Arc G) :
    (guideArcWeight G s g a : ℝ) = G.y s (realPoint g) a := by
  classical
  by_cases h : a.1 ∈ G.terminalLinks ∧
      (s (G.comp (G.arcEnds a).2)).1.val = ((s (G.comp (G.arcEnds a).1)).1.val + 1) % l
  · simp [guideArcWeight,y,h,cast_guidePort,realPoint]
  · simp [guideArcWeight,y,h]

lemma layer_weights_nonneg (K : ℚ) {x : Point G} (hx : G.pathContext K x)
    (s : G.levelState (layers K)) (a : Arc G) : 0 ≤ G.y s x a := by
  classical
  unfold y
  change 0 ≤ (if a.1 ∈ G.terminalLinks ∧ _ then
    2*(layers K:ℝ)*x a.1*G.port s (G.arcEnds a).1 true*G.port s (G.arcEnds a).2 false else 0)
  split
  · rename_i h
    have heL : a.1 ∈ G.links := lo_subset_links G ((terminalLinks_spec G).mp h.1).1
    have hx₀ := (cut_box G hx.1.2.2.2.2 heL).1
    have hp₁ : 0 ≤ G.port s (G.arcEnds a).1 true := by rw [portValue_eq]; exact (portValue_nonneg_le_one G _ _ _).1
    have hp₂ : 0 ≤ G.port s (G.arcEnds a).2 false := by rw [portValue_eq]; exact (portValue_nonneg_le_one G _ _ _).1
    positivity
  · exact le_rfl

private lemma cast_guideLoad {l : ℕ} (s : G.levelState l) (g : Guide G) (C : FreeComponent G) (b : Bool) :
    (matchingLoad (𝕜 := ℚ) (fun a => G.comp (nearEndpoint G b a)) (guideArcWeight G s g) C : ℝ) =
      G.load s (realPoint g) C.val b := by
  classical
  unfold matchingLoad load
  rw [Rat.cast_sum,sum_filter]
  apply sum_congr rfl
  intro a _
  simp only [nearEndpoint,vertex_mem_freeComponent G,cast_guideArcWeight]

@[expose] def cappedGuide {l : ℕ} (g : Guide G) (s : G.levelState l) : Arc G → ℚ :=
  capSide (fun a => G.comp (nearEndpoint G false a))
    (capSide (fun a => G.comp (nearEndpoint G true a)) (guideArcWeight G s g))

theorem capped_layer_weights_spec (K : ℚ) (g : Guide G) (h : G.pathContext K (realPoint g))
    (s : G.levelState (layers K)) :
    let u := cappedGuide G g s
    (∀ a, 0 ≤ u a ∧ (u a : ℝ) ≤ G.y s (realPoint g) a) ∧
      (∀ C, matchingLoad (fun a => G.comp (G.arcEnds a).1) u C ≤ 1) ∧
      (∀ C, matchingLoad (fun a => G.comp (G.arcEnds a).2) u C ≤ 1) ∧
      (∑ a : Arc G, G.y s (realPoint g) a) - (∑ a : Arc G, (u a : ℝ)) ≤ G.overload s (realPoint g) := by
  classical
  have hw (a : Arc G) : 0 ≤ guideArcWeight G s g a := by
    exact_mod_cast (show (0:ℝ) ≤ (guideArcWeight G s g a : ℝ) by
      rw [cast_guideArcWeight]
      exact layer_weights_nonneg G K h s a)
  let u := cappedGuide G g s
  obtain ⟨hu,hout,hin,hloss⟩ := capped_matching_weights_spec
    (fun a => G.comp (nearEndpoint G true a)) (fun a => G.comp (nearEndpoint G false a))
    (guideArcWeight G s g) hw
  refine ⟨fun a => ⟨(hu a).1,?_⟩,hout,hin,?_⟩
  · rw [← cast_guideArcWeight G s g a]
    exact_mod_cast (hu a).2
  · have hl : (((∑ a, guideArcWeight G s g a) - (∑ a, u a) : ℚ) : ℝ) ≤
        (((∑ C, max 0 (matchingLoad (fun a => G.comp (nearEndpoint G true a)) (guideArcWeight G s g) C - 1)) +
          ∑ C, max 0 (matchingLoad (fun a => G.comp (nearEndpoint G false a)) (guideArcWeight G s g) C - 1) : ℚ) : ℝ) := by
      exact_mod_cast hloss
    simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_max,Rat.cast_zero,Rat.cast_one,Rat.cast_sum,
      cast_guideLoad,cast_guideArcWeight,← sum_add_distrib] at hl
    have ho : (∑ C : FreeComponent G,
        (max 0 (G.load s (realPoint g) C.val true-1) + max 0 (G.load s (realPoint g) C.val false-1))) =
        G.overload s (realPoint g) :=
      sum_coe_sort (G.components G.free) (fun C => max 0 (G.load s (realPoint g) C true-1)
        + max 0 (G.load s (realPoint g) C false-1))
    exact hl.trans_eq ho

theorem exists_capped_layer_weights (K : ℚ) (g : Guide G) (h : G.pathContext K (realPoint g))
    (s : G.levelState (layers K)) :
    ∃ u : Arc G → ℚ, (∀ a, 0 ≤ u a ∧ (u a : ℝ) ≤ G.y s (realPoint g) a) ∧
      (∀ C, matchingLoad (fun a => G.comp (G.arcEnds a).1) u C ≤ 1) ∧
      (∀ C, matchingLoad (fun a => G.comp (G.arcEnds a).2) u C ≤ 1) ∧
      (∑ a : Arc G, G.y s (realPoint g) a) - (∑ a : Arc G, (u a : ℝ)) ≤ G.overload s (realPoint g) :=
  ⟨cappedGuide G g s,capped_layer_weights_spec G K g h s⟩

end BoundedWeights
