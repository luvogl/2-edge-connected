module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.RobustConnectivity

/-! Remove at most one edge per unit of degree above two. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

@[expose] def degreeExcess (A : Edges G) : ℕ := ∑ v : V G, (G.degree A v - 2)

private lemma degree_erase_le (A : Edges G) (e : E G) (v : V G) :
    G.degree (A.erase e) v ≤ G.degree A v :=
  card_le_card (cut_mono G (erase_subset _ _) _)

private lemma degreeExcess_erase_add_one_le {A : Edges G} {e : E G} {v : V G}
    (he : e ∈ G.cut A {v}) (hv : 2 < G.degree A v) :
    G.degreeExcess (A.erase e) + 1 ≤ G.degreeExcess A := by
  classical
  have heq : G.degree (A.erase e) v + 1 = G.degree A v := by
    unfold degree
    rw [cut_erase, card_erase_add_one he]
  have hdrop : (G.degree (A.erase e) v - 2) + 1 = G.degree A v - 2 := by omega
  unfold degreeExcess
  rw [← sum_erase_add _ _ (mem_univ v), ← sum_erase_add (f := fun w => G.degree A w - 2) _ (mem_univ v)]
  have hsum : (∑ w ∈ (univ : Shore G).erase v, (G.degree (A.erase e) w - 2)) ≤
      ∑ w ∈ (univ : Shore G).erase v, (G.degree A w - 2) :=
    sum_le_sum fun w _ => Nat.sub_le_sub_right (degree_erase_le G A e w) 2
  omega

theorem exists_path_trim (A : Edges G) (hA : G.forest A) :
    ∃ R ⊆ A, G.paths (A \ R) ∧ R.card ≤ G.degreeExcess A := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases h : ∀ v, G.degree A v ≤ 2
    · exact ⟨∅, empty_subset _, by simpa only [sdiff_empty] using (show G.paths A from ⟨hA,h⟩), by simp⟩
    · obtain ⟨v,hv⟩ := not_forall.mp h
      have hv : 2 < G.degree A v := lt_of_not_ge hv
      obtain ⟨e,he⟩ := card_pos.mp (show 0 < (G.cut A {v}).card from by
        exact lt_trans (by decide : 0 < 2) hv)
      have heA := (mem_cut_iff G A {v} e).mp he |>.1
      obtain ⟨U,hU,hpaths,hsize⟩ := ih (A.erase e) (erase_ssubset heA) (forest_mono G hA (erase_subset _ _))
      have heU : e ∉ U := fun hu => (notMem_erase e A) (hU hu)
      refine ⟨insert e U, insert_subset heA (hU.trans (erase_subset _ _)), ?_, ?_⟩
      · have hset : A \ insert e U = A.erase e \ U := by
          ext f
          simp only [mem_sdiff, mem_insert, mem_erase]
          tauto
        rwa [hset]
      · rw [card_insert_of_notMem heU]
        exact (Nat.add_le_add_right hsize 1).trans (degreeExcess_erase_add_one_le G he hv)

end BoundedWeights.Graph
