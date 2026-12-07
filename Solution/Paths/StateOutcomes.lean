module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Paths.CappedArcs
import Solution.Paths.LayerCycleTrim
import Solution.Paths.LayerStates
import Solution.Paths.LayeredMatching
import Solution.Paths.MatchingLaw
import Solution.Paths.TerminalLinks
import Solution.Probability.FiniteMean

/-! The conditional outcome mixture for one layer assignment. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

lemma trimmed_price_and_components {l : ℕ} {s : G.levelState l} {x : Point G} {M : Arcs G}
    {A : Edges G} (hM : G.matching s x M) (hP : G.paths G.free) (hA : G.trimmed M A)
    (hsize : (M.card : ℝ) ≤ A.card + G.k/(l:ℝ)) :
    (G.price A : ℝ) ≤ ∑ a ∈ M, (G.c a.1 : ℝ) ∧
      ((G.components (G.free ∪ A)).card : ℝ) ≤ G.k + G.k/(l:ℝ) - M.card := by
  classical
  have hL : A ⊆ G.links := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hA.1 he)
    exact lo_subset_links G ((terminalLinks_spec G).mp (positiveArc G a (hM.1 a ha)).1).1
  have hdisj : Disjoint G.free A := disjoint_left.mpr fun e he hf => (mem_sdiff.mp (hL hf)).2 he
  have hcard := forest_card G (G.free ∪ A) hA.2.1.1
  rw [card_union_of_disjoint hdisj] at hcard
  have hF := forest_card G G.free hP.1
  change G.free.card + G.k = G.n at hF
  have hEq : (A.card:ℝ) + ((G.components (G.free ∪ A)).card:ℝ) = G.k := by
    exact_mod_cast (show A.card + (G.components (G.free ∪ A)).card = G.k by omega)
  refine ⟨?_,by linarith⟩
  calc
    _ = ∑ e ∈ A, (G.c e:ℝ) := by simp [price]
    _ ≤ ∑ e ∈ M.image Prod.fst, (G.c e:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hA.1 fun e _ _ => by exact_mod_cast G.nonneg e
    _ ≤ _ := sum_image_le_of_nonneg fun e _ => by exact_mod_cast G.nonneg e

lemma exists_state_outcomes (K : ℚ) (g : Guide G) (hx : G.pathContext K (realPoint g))
    (s : G.levelState (layers K)) :
    ∃ w : Mix (Outcome G), distribution w ∧
      (∀ o ∈ w, G.matching s (realPoint g) o.1.1 ∧ G.trimmed o.1.1 o.1.2 ∧
        G.pathOutcome (G.free ∪ o.1.2)) ∧
      mean w (fun o => G.price o.2) ≤ ∑ a : Arc G, G.c a.1 * G.y s (realPoint g) a ∧
      mean w (fun o => (G.components (G.free ∪ o.2)).card) ≤
        G.k + G.k/(layers K:ℝ) - (∑ a : Arc G, G.y s (realPoint g) a) + G.overload s (realPoint g) := by
  classical
  let x := realPoint g
  let l := layers K
  obtain ⟨u,hu,hout,hin,hloss⟩ := exists_capped_layer_weights G K g hx s
  obtain ⟨v,hv,hvM,hm⟩ := exists_matching_law G u hu hout hin
  let valid (M : Arcs G) (A : Edges G) : Prop :=
    G.trimmed M A ∧ G.pathOutcome (G.free ∪ A) ∧ (M.card:ℝ) ≤ A.card + G.k/(l:ℝ)
  let pick (M : Arcs G) : Edges G := if h : ∃ A, valid M A then h.choose else ∅
  let wrap (M : Arcs G) : Outcome G := (M,pick M)
  have hp (d : Arcs G × ℚ) (hd : d ∈ v) : valid d.1 (pick d.1) := by
    have h : ∃ A, valid d.1 A := exists_sparse_cycle_trim G (layers_at_least_three hx.1.1) hx.2.1 (hvM d hd)
    simpa only [pick,dite_eq_left h] using h.choose_spec
  let w : Mix (Outcome G) := v.map fun d => (wrap d.1,d.2)
  have hmean (f : Outcome G → ℝ) : mean w f = mean v (fun M => f (wrap M)) := by
    simp only [mean,w,List.map_map,Function.comp_def]
  refine ⟨w,⟨?_,?_⟩,?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hv.1 b hb
  · simpa only [w,List.map_map,Function.comp_def] using hv.2
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨hvM b hb,(hp b hb).1,(hp b hb).2.1⟩
  · rw [hmean]
    calc
      _ ≤ mean v (fun M => ∑ a ∈ M, (G.c a.1 : ℝ)) := mean_mono v hv.1 fun d hd =>
        (trimmed_price_and_components G (hvM d hd) hx.2.1 (hp d hd).1 (hp d hd).2.2).1
      _ = ∑ a : Arc G, (G.c a.1 : ℝ) * u a := mean_matching_weight G hm _
      _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hu a).2 (by exact_mod_cast G.nonneg a.1)
  · rw [hmean]
    have hsize : mean v (fun M => (M.card : ℝ)) = ∑ a : Arc G, (u a : ℝ) := by
      simpa only [sum_const,nsmul_eq_mul,mul_one,one_mul] using mean_matching_weight G hm (fun _ => (1:ℝ))
    have hpoint : mean v (fun M => ((G.components (G.free ∪ (wrap M).2)).card : ℝ)) ≤
        mean v (fun M => G.k + G.k/(l:ℝ) - (M.card:ℝ)) :=
      mean_mono v hv.1 fun d hd =>
        (trimmed_price_and_components G (hvM d hd) hx.2.1 (hp d hd).1 (hp d hd).2.2).2
    rw [mean_sub,mean_const v hv,hsize] at hpoint
    exact hpoint.trans (by change _ ≤ (G.k:ℝ) + G.k/(l:ℝ) - _ + _; linarith)

end BoundedWeights
