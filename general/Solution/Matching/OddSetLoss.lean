module

public import Solution.Matching.CappedMatching
public import Solution.Matching.MirrorProjection
public import Solution.Matching.LossBound
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Mathlib.Tactic

/-! Decompose a capped guide and account for its total loss by disjoint odd sets. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

private def nonemptyMatchingInput : Machine :=
  let graph := Machine.graphPrefix
  let framed := graph.pairOutput Machine.dropGraph
  let cap := framed.compose Machine.cappedMatching
  (graph.pairOutput cap).compose Machine.matchingMixture

private def emptyMixtureWord : Word := mixWord (setWord (n := 0)) [(∅,1)]

private def oddLossMachine : Machine :=
  Machine.firstBit.chooseQuery nonemptyMatchingInput (Machine.constantWord emptyMixtureWord)

set_option maxHeartbeats 950000 in
theorem odd_set_loss : ∃ M : Machine, ∀ (G : Graph) (y : Guide G),
    let x := realPoint y
    (∀ e, (G.ends e).1 ≠ (G.ends e).2) → (∀ e, 0 ≤ x e) →
    (∀ v, G.mass x (G.cut univ {v}) ≤ 1) →
    ∃ w : Mix (Edges G), M.runs (graphWord G ++ guideWord y) (mixWord setWord w) ∧
      distribution w ∧ (∀ a ∈ w, ∀ v, G.degree a.1 v ≤ 1) ∧
      (∀ e, mean w (fun H => G.incidence H e) ≤ x e) ∧
      ∀ err : V G → ℝ, (∀ v, 0 ≤ err v) →
        (∀ S : Shore G, Odd S.card → 2 * G.mass x (G.internal univ S) ≤
          (S.card : ℝ) - 1 + ∑ v ∈ S, err v) →
        G.mass x univ - (∑ v, err v) / 2 ≤ mean w (fun H => H.card) := by
  refine ⟨oddLossMachine,?_⟩
  intro G y x hEnds hx hDegree
  let input := graphWord G ++ guideWord y
  by_cases hn : 0 < G.n
  · have hHeader : ∃ tail, input = true :: tail := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp only [input,graphWord,hk,List.replicate_succ,List.cons_append]
      exact ⟨_,rfl⟩
    obtain ⟨tail,ht⟩ := hHeader
    have hRun := ht.symm ▸ Machine.runs_firstBit true tail
    obtain ⟨p,hp,hDone,hCap⟩ := Machine.runs_cappedMatching G y hn hEnds
      (fun e => (Rat.cast_nonneg (K := ℝ)).mp (hx e)) hDegree
    obtain ⟨w,hMix,hDist,hDegree',hMarg⟩ := Machine.runs_matchingMixture G p hn hEnds hp.1
    have hGraph := Machine.runs_graphPrefix G (guideWord y)
    have hGuide := Machine.runs_dropGraph G (guideWord y)
    have hWire : vectorWord y = guideWord y := by
      simp only [vectorWord,guideWord,List.flatMap_def,List.map_ofFn,Function.comp_def]
    rw [hWire] at hCap
    have hPrepare := Machine.runs_pairOutput _ _ input _ _ hGraph hGuide
    have hCap' := Machine.runs_compose _ _ _ _ _ hPrepare hCap
    have hEmit := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hGraph hCap') hMix
    refine ⟨w,Machine.runs_chooseQuery _ _ _ hRun (fun _ => hEmit) (by simp),hDist,hDegree',?_,?_⟩
    · intro e
      rw [hMarg]
      exact (Rat.cast_le (K := ℝ)).mpr (hp.2 e)
    · intro err hErr hOdd
      have hCover (e : E G) (he : realPoint p e < x e) :
          ∃ S, G.tightOdd (realPoint p) S ∧ e ∈ G.internal univ S := by
        rcases hDone e with hh | hh
        · have hf : realPoint p e = x e := by simp only [x,realPoint,hh]
          exact (he.ne hf).elim
        · exact hh
      have hLoss := G.odd_guide_loss x (realPoint p) hp.1 (fun e => (Rat.cast_le (K := ℝ)).mpr (hp.2 e))
        hDegree hEnds hCover err hErr hOdd
      rw [G.matching_mean_card]
      simp_rw [hMarg]
      exact hLoss
  · have hn0 : G.n = 0 := by omega
    have hFalseV (v : V G) : False := by have hv := v.isLt; omega
    have hFalseE (e : E G) : False := hFalseV (G.ends e).1
    have hm : G.m = 0 := by
      by_contra hh
      exact hFalseE ⟨0,Nat.pos_of_ne_zero hh⟩
    let w : Mix (Edges G) := [(∅,1)]
    have hEmpty : mixWord setWord w = emptyMixtureWord := by
      simp only [w,emptyMixtureWord,mixWord,listWord,List.length_cons,List.length_nil,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,setWord,hm,List.ofFn_zero]
    have hHeader : ∃ tail, input = false :: tail := by
      simp only [input,graphWord,hn0,List.replicate_zero,List.nil_append,List.singleton_append,List.cons_append]
      exact ⟨_,rfl⟩
    obtain ⟨tail,ht⟩ := hHeader
    have hRun := ht.symm ▸ Machine.runs_firstBit false tail
    refine ⟨w,?_,by norm_num [w,distribution],fun a ha v => (hFalseV v).elim,fun e => (hFalseE e).elim,?_⟩
    · rw [hEmpty]
      exact Machine.runs_chooseQuery _ _ _ hRun (by simp) (fun _ => Machine.runs_constantWord input emptyMixtureWord)
    · intro err _ _
      have hx0 : G.mass x univ = 0 := sum_eq_zero fun e _ => (hFalseE e).elim
      have herr : ∑ v, err v = 0 := sum_eq_zero fun v _ => (hFalseV v).elim
      rw [hx0,herr]
      norm_num [mean,w]

end WeightedECSS
