module

public import Solution.Packing.MinimumPacking
import Solution.Exchanges.InitialPacking
import Solution.Graph.Connectivity
import Solution.Graph.FreeEncoding
import Solution.Graph.QueryOperations
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.FiniteLookup
import Solution.Machines.MaskOperations
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Buy a feasible subgraph for at most twice the cost of any boxed cut
vector. The algorithm sees the priced graph and includes all free labels. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

variable {G : Graph}

theorem feasible_of_boxed {x : Point G} (h : G.boxed x) : G.feasible univ := by
  intro S hS
  have hLe : G.mass x (G.cut univ S) ≤ ((G.cut univ S).card : ℝ) := by
    change (∑ e ∈ G.cut univ S,x e) ≤ _
    exact (sum_le_sum (g := fun _ => (1:ℝ)) fun e _ => (h.1 e).2).trans_eq (by simp)
  exact_mod_cast (h.2 S hS).trans hLe

private def installGuideFree (g : Guide G) : Guide G := fun e => if e ∈ G.free then 1 else g e

private lemma installGuideFree_ordinary {g : Guide G} (h : G.boxed (realPoint g)) :
    G.ordinary (realPoint (installGuideFree g)) := by
  refine ⟨⟨fun e => ?_,fun S hS => ?_⟩,fun e he => ?_⟩
  · by_cases hf : e ∈ G.free
    · simp [realPoint,installGuideFree,hf]
    · simpa only [realPoint,installGuideFree,ite_eq_right hf] using h.1 e
  · apply (h.2 S hS).trans
    apply sum_le_sum
    intro e _
    by_cases hf : e ∈ G.free
    · simpa only [realPoint,installGuideFree,ite_eq_left hf,Rat.cast_one] using (h.1 e).2
    · simp only [realPoint,installGuideFree,ite_eq_right hf,le_refl]
  · simp [realPoint,installGuideFree,he]

private lemma installGuideFree_cost (g : Guide G) : G.z (realPoint (installGuideFree g)) = G.z (realPoint g) := by
  unfold z spend
  apply sum_congr rfl
  intro e _
  by_cases hf : e ∈ G.free
  · have he := (G.mem_free_iff e).mp hf
    simp [he]
  · simp [realPoint,installGuideFree,hf]

private lemma add_free_price (H : Edges G) : G.price (G.free ∪ H) = G.price H := by
  have h₀ (A : Edges G) (hA : A ⊆ G.free) : G.price A = 0 := sum_eq_zero fun e he => (G.mem_free_iff e).mp (hA he)
  have he := sum_union_inter (s₁ := G.free) (s₂ := H) (f := G.c)
  change G.price (G.free ∪ H) + G.price (G.free ∩ H) = G.price G.free + G.price H at he
  rwa [h₀ _ inter_subset_left,h₀ _ Subset.rfl,add_zero,zero_add] at he

def MachineBoxed : Machine :=
  let input := Machine.identityWord.pairOutput (Machine.constantWord (natWord 0))
  let purchase := input.compose Machine.minimumPacking
  let projection := (Machine.edgeCount.pairOutput purchase).compose Machine.projectArcs
  (Machine.graphFreeMask.pairOutput projection).compose (Machine.zipMasks (· || ·))

theorem boxed_purchase (G : Graph) (g : Guide G) (hn : 0 < G.n) (hg : G.boxed (realPoint g)) :
    ∃ B, MachineBoxed.runs (graphWord G) (setWord B) ∧ G.integral B ∧ (G.price B : ℝ) ≤ 2*G.z (realPoint g) := by
  let r : V G := ⟨0,hn⟩
  obtain ⟨D,hD,hP,hMin⟩ := Machine.runs_minimumPacking (G := G) r (feasible_of_boxed hg)
  let p := installGuideFree g
  obtain ⟨w,_,hDom,_⟩ := Machine.runs_arcPacking G p r (installGuideFree_ordinary hg)
  let B := G.free ∪ G.proj D
  have hInit := Machine.runs_pairOutput _ _ (graphWord G) _ _ (Machine.runs_identityWord (graphWord G))
    (Machine.runs_constantWord (graphWord G) (natWord 0))
  have hM := Machine.runs_compose _ _ _ _ _ hInit hD
  have hWidth : Machine.edgeCount.runs (graphWord G) (List.replicate G.m true) := by
    simpa only [List.append_nil] using Machine.runs_edgeCount G []
  have hProject := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hWidth hM)
    (Machine.runs_projectArcs G D)
  have hFree : Machine.graphFreeMask.runs (graphWord G) (setWord G.free) := by
    simpa only [List.append_nil] using Machine.runs_graphFreeMask G []
  have hUnion := Machine.runs_zipMasks (· || ·) (setWord G.free) (setWord (G.proj D)) (by simp [setWord])
  rw [zipMasks_setWord _ _ _ B (fun _ => by simp [Bool.decide_or,B])] at hUnion
  refine ⟨B,Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hFree hProject) hUnion,
    ⟨fun S hS => (G.packing_projection_feasible hP S hS).trans (card_le_card (G.cut_mono subset_union_right S)),subset_union_left⟩,?_⟩
  rw [add_free_price]
  exact (G.projection_price_le D).trans ((G.minimumPacking_cost_le hDom hMin).trans_eq
    (congrArg (fun z : ℝ => 2*z) (installGuideFree_cost g)))

end WeightedECSS.Frontier
