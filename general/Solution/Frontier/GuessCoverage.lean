module

public import Solution.Frontier.CatalogueWire
public import Solution.Frontier.ComparisonFrontierRoute
public import Solution.Frontier.RouteAnswer
import Mathlib.Tactic

/-! Every comparison frontier has one compatible guess in the finite
catalogue search. The route optimizer succeeds for that guess. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput
open Graph

variable (a : FrontierInput)

lemma guessAt_exists {F : Shore a.Expanded} (hF : F ∈ a.possible) :
    ∃ i : a.GuessIndex, a.guessAt i = some F := by
  obtain ⟨c,hc,_,he⟩ := a.possible_from_catalogue.mp hF
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hc
  refine ⟨i.castSucc,?_⟩
  rw [guessAt,Fin.lastCases_castSucc,hi,he]

lemma guess_pair_exists (B : Finset (Shore a.Expanded)) (h : B ⊆ a.possible) (hc : B.card ≤ 2) :
    ∃ i j : a.GuessIndex, (⟨a,i,j⟩ : GuessJob).guess = B := by
  rcases Nat.eq_zero_or_pos B.card with h0 | hp
  · have hb := card_eq_zero.mp h0
    exact ⟨Fin.last _,Fin.last _,by simp [GuessJob.guess,guessAt,hb]⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp) with h1 | h2
  · obtain ⟨F,hF⟩ := card_eq_one.mp h1.symm
    obtain ⟨i,hi⟩ := a.guessAt_exists (h (hF.symm ▸ mem_singleton_self F))
    refine ⟨i,Fin.last _,?_⟩
    unfold GuessJob.guess
    rw [hi]
    simpa [guessAt] using hF.symm
  · obtain ⟨F,D,_,hF⟩ := card_eq_two.mp (show B.card = 2 by omega)
    obtain ⟨i,hi⟩ := a.guessAt_exists (h (hF.symm ▸ mem_insert_self F {D}))
    obtain ⟨j,hj⟩ := a.guessAt_exists (h (hF.symm ▸ mem_insert_of_mem (mem_singleton_self D)))
    refine ⟨i,j,?_⟩
    unfold GuessJob.guess
    rw [hi,hj]
    simpa using hF.symm

lemma comparison_guess {F : Finset (Shore a.G)} (hF : a.G.frontier a.d a.C a.X a.table F) (B : Edges a.G) :
    ∃ i j : a.GuessIndex,
      expandedMembers a.G a.heavyLabels a.C F ⊆ a.allowed (⟨a,i,j⟩ : GuessJob).guess := by
  let f : ChosenFrontier := ⟨a,F,hF,B⟩
  obtain ⟨D,hP,hC,hA⟩ := a.guess_for_partition f.all_expanded_possible
    (expanded_partition f.partition a.heavy_inside)
  obtain ⟨i,j,hij⟩ := a.guess_pair_exists D hP hC
  exact ⟨i,j,hij.symm ▸ hA⟩

end WeightedECSS.Frontier.FrontierInput
