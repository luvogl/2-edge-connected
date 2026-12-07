module

public import Solution.Graph.SpanningForest
import Solution.Graph.Connectivity

/-! Scan allowed edges and keep an edge when it joins two current components. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

@[expose] def forestScanStep (S A : Edges G) (e : E G) : Edges G :=
  if e ∈ S ∧ ¬ G.joined A (G.ends e).1 (G.ends e).2 then insert e A else A

lemma forestScanStep_spec (S A : Edges G) (e : E G) (h : G.forest A) :
    A ⊆ G.forestScanStep S A e ∧ G.forestScanStep S A e ⊆ A ∪ S ∧
      G.forest (G.forestScanStep S A e) ∧
      (e ∈ S → G.joined (G.forestScanStep S A e) (G.ends e).1 (G.ends e).2) := by
  unfold forestScanStep
  split
  · rename_i he
    exact ⟨subset_insert _ _,insert_subset (mem_union_right _ he.1) subset_union_left,
      G.forest_insert h he.2,fun _ => joined_of_mem G (mem_insert_self _ _)⟩
  · rename_i he
    exact ⟨Subset.rfl,subset_union_left,h,fun hS => not_not.mp (fun hJ => he ⟨hS,hJ⟩)⟩

lemma forestScan_list (S A : Edges G) (es : List (E G)) (h : G.forest A) :
    let B := es.foldl (G.forestScanStep S) A
    A ⊆ B ∧ B ⊆ A ∪ S ∧ G.forest B ∧ ∀ e ∈ es, e ∈ S → G.joined B (G.ends e).1 (G.ends e).2 := by
  induction es generalizing A with
  | nil => exact ⟨Subset.rfl,subset_union_left,h,by simp⟩
  | cons e es ih =>
    let A' := G.forestScanStep S A e
    obtain ⟨hA,hSub,hForest,hE⟩ := G.forestScanStep_spec S A e h
    obtain ⟨hA',hSub',hForest',hPrev⟩ := ih A' hForest
    refine ⟨hA.trans hA',hSub'.trans ?_,hForest',?_⟩
    · exact union_subset hSub subset_union_right
    · intro j hj hjS
      rcases List.mem_cons.mp hj with rfl | hj
      · exact joined_mono G hA' (hE hjS)
      · exact hPrev j hj hjS

@[expose] def forestScan (S A : Edges G) : Edges G :=
  (List.finRange G.m).foldl (G.forestScanStep S) A

lemma forestScan_spec (S A : Edges G) (h : G.forest A) :
    let B := G.forestScan S A
    A ⊆ B ∧ B ⊆ A ∪ S ∧ G.forest B ∧
      ∀ e ∈ S, G.joined B (G.ends e).1 (G.ends e).2 := by
  obtain ⟨hA,hSub,hB,hSpan⟩ := G.forestScan_list S A (List.finRange G.m) h
  exact ⟨hA,hSub,hB,fun e he => hSpan e (List.mem_finRange _) he⟩

lemma joined_of_spans {A S : Edges G} (h : ∀ e ∈ S, G.joined A (G.ends e).1 (G.ends e).2)
    {u v : V G} (hS : G.joined S u v) : G.joined A u v := by
  apply (joined_iff G _ _ _).mpr
  intro C hc
  have hcut : G.cut S C = ∅ := (cut_eq_empty_iff G S C).mpr fun e he => (joined_iff G _ _ _).mp (h e he) C hc
  exact (joined_iff G _ _ _).mp hS C hcut

lemma forest_card_of_spans {A B S : Edges G} (hA : G.forest A) (hB : G.forest B)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hAspan : ∀ e ∈ S, G.joined A (G.ends e).1 (G.ends e).2)
    (hBspan : ∀ e ∈ S, G.joined B (G.ends e).1 (G.ends e).2) : A.card = B.card := by
  have hEq (v : V G) : G.component A v = G.component B v := by
    ext u
    simp only [mem_component_iff]
    exact ⟨fun h => G.joined_of_spans hBspan (joined_mono G hAS h),
      fun h => G.joined_of_spans hAspan (joined_mono G hBS h)⟩
  have hComps : G.components A = G.components B := by simp only [components,funext hEq]
  have hAc := forest_card G A hA
  have hBc := forest_card G B hB
  rw [hComps] at hAc
  omega

end BoundedWeights.Graph
