module

public import Solution.Exchanges.MoveLoop
import Solution.Machines.BatchLength
import Solution.Machines.Composition
import Solution.Machines.RecordProducts
import Solution.Optimization.Mean
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic

/-! Convert a convex combination in the slice to a conical combination of moves. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

@[expose] def moveWeight (G : Graph) (D Y : Arcs G) (a : Arcs G × ℚ) : ℚ :=
  a.2*(G.moveSize D Y : ℚ)/(G.moveSize D a.1 : ℚ)

@[expose] def scaledMoves (G : Graph) (D Y : Arcs G) (xs : Mix (Arcs G)) : Mix (Arcs G) :=
  xs.map (fun a => (a.1,moveWeight G D Y a))

private theorem sum_coefficients_le (G : Graph) (D Y : Arcs G) (xs : Mix (Arcs G))
    (h : ∀ a ∈ xs, 0 ≤ a.2 ∧ 0 < G.moveSize D a.1) :
    (xs.map (moveWeight G D Y)).sum ≤ (xs.map Prod.snd).sum*(G.moveSize D Y : ℚ) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨h0,hk⟩ := h a List.mem_cons_self
    have hk' : (1 : ℚ) ≤ G.moveSize D a.1 := by exact_mod_cast hk
    have hw : moveWeight G D Y a ≤ a.2*(G.moveSize D Y : ℚ) :=
      div_le_self (mul_nonneg h0 (Nat.cast_nonneg _)) hk'
    simp only [List.map_cons,List.sum_cons,add_mul]
    exact add_le_add hw (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem scaledMoves_valid (G : Graph) (r : V G) (D Y : Arcs G) (hn : 0 < G.moveSize D Y) (xs : Mix (Arcs G))
    (h : validMoveTrace G r D xs 1 (G.moveCandidate D Y)) : G.moveList r D Y (scaledMoves G D Y xs) := by
  have hSize (a : Arcs G × ℚ) (ha : a ∈ xs) : 0 < G.moveSize D a.1 := by
    have hn' := (h.1 a ha).2
    exact G.moveSize_pos hn'.1 hn'.2.1 (Ne.symm hn'.2.2.1)
  have hBudget := sum_coefficients_le G D Y xs (fun a ha => ⟨(h.1 a ha).1.le,hSize a ha⟩)
  rw [h.2.1,one_mul] at hBudget
  refine ⟨?_,?_,?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact ⟨(h.1 a ha).2,div_nonneg (mul_nonneg (h.1 a ha).1.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)⟩
  · intro e
    let j := G.bidirectedArc.symm e
    let delta (N : Arcs G) : ℝ := G.arcIndicator N e - G.arcIndicator D e
    let z := G.arcIndicator D e
    let K : ℝ := 2*(G.moveSize D Y : ℝ)
    have hK : 0 < K := by
      have hR : (0 : ℝ) < G.moveSize D Y := by exact_mod_cast hn
      dsimp [K]
      positivity
    have hc : mean xs (fun N => (G.moveCandidate D N j : ℝ)) = (G.moveCandidate D Y j : ℝ) := by
      have hp := congrArg (fun q : ℚ => (q : ℝ)) (h.2.2 j)
      simpa only [Rat.cast_list_sum,List.map_map,Function.comp_def,Rat.cast_mul,mean] using hp
    simp only [j,Graph.moveCandidate_arcCast] at hc
    change mean xs (fun N => z + G.movePoint D N e) = z + G.movePoint D Y e at hc
    rw [mean_add xs (fun _ => z) (fun N => G.movePoint D N e),mean_const,h.2.1,Rat.cast_one,one_mul] at hc
    have he : mean xs (fun N => G.movePoint D N e) = G.movePoint D Y e := add_left_cancel hc
    have hw : mean (scaledMoves G D Y xs) delta = mean xs (fun N => K*G.movePoint D N e) := by
      simp only [mean,scaledMoves,List.map_map,Function.comp_def]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a ha
      have hs : (0 : ℝ) < G.moveSize D a.1 := by exact_mod_cast hSize a ha
      simp only [moveWeight,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Graph.movePoint,K,delta]
      field_simp
    change delta Y = mean (scaledMoves G D Y xs) delta
    rw [hw,mean_scale,he]
    change delta Y = K*(delta Y/K)
    field_simp
  · change (List.map Prod.snd (scaledMoves G D Y xs)).sum ≤ (G.moveSize D Y : ℚ)
    simpa only [scaledMoves,List.map_map,Function.comp_def] using hBudget

private def natAsRat : WordQuery natWord (fun k : ℕ => ratWord (k : ℚ)) :=
  (WordQuery.id natWord).ratNaturals

private def scaleItem : Machine :=
  let item := Machine.keepFrameContext
  let endpoint := item.compose Machine.keepFrameContext
  let weight := item.compose Machine.takeFramePayload
  let context := Machine.takeFramePayload
  let base := context.compose Machine.keepFrameContext
  let k := context.compose Machine.takeFramePayload
  let d := (endpoint.pairOutput base).compose (Machine.moveSize.compose natAsRat.machine)
  let numerator := (weight.pairOutput k).compose Machine.multiplyRat
  endpoint.concatOutput ((numerator.pairOutput d).compose Machine.divideRat)

private theorem runs_scaleItem (G : Graph) (D Y : Arcs G) (a : Arcs G × ℚ) (hn : 0 < G.moveSize D a.1) :
    scaleItem.runs (frameWord (moveItem G a) (frameWord (G.arcsWord D) (ratWord (G.moveSize D Y : ℚ))))
      (G.arcsWord a.1 ++ ratWord (moveWeight G D Y a)) := by
  let k : ℚ := G.moveSize D Y
  let d : ℚ := G.moveSize D a.1
  let context := frameWord (G.arcsWord D) (ratWord k)
  let item := moveItem G a
  let input := frameWord item context
  have hi := Machine.runs_keepFrameContext item context
  have hc := Machine.runs_takeFramePayload item context
  have hEndpoint := Machine.runs_compose _ _ _ _ _ hi (Machine.runs_keepFrameContext (G.arcsWord a.1) (ratWord a.2))
  have hWeight := Machine.runs_compose _ _ _ _ _ hi (Machine.runs_takeFramePayload (G.arcsWord a.1) (ratWord a.2))
  have hBase := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_keepFrameContext (G.arcsWord D) (ratWord k))
  have hk := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_takeFramePayload (G.arcsWord D) (ratWord k))
  have hd := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hEndpoint hBase)
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_moveSize G D a.1) (natAsRat.runs (G.moveSize D a.1)))
  have hNum := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hWeight hk)
    (Machine.runs_multiplyRat a.2 k)
  have hdne : d ≠ 0 := by
    change (G.moveSize D a.1 : ℚ) ≠ 0
    exact_mod_cast Nat.ne_of_gt hn
  have hw := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hNum hd)
    (Machine.runs_divideRat (a.2*k) d hdne)
  exact Machine.runs_concatOutput _ _ input _ _ hEndpoint hw

def Machine.scaleMoves : Machine :=
  (Machine.takeFramePayload.compose Machine.batchLength).concatOutput (Machine.mapSharedRecords scaleItem)

theorem Machine.runs_scaleMoves (G : Graph) (D Y : Arcs G) (xs : Mix (Arcs G))
    (hn : ∀ a ∈ xs, 0 < G.moveSize D a.1) :
    Machine.scaleMoves.runs (frameWord (frameWord (G.arcsWord D) (ratWord (G.moveSize D Y : ℚ)))
      (wordBatch (xs.map (moveItem G)))) (mixWord G.arcsWord (scaledMoves G D Y xs)) := by
  let context := frameWord (G.arcsWord D) (ratWord (G.moveSize D Y : ℚ))
  let table := wordBatch (xs.map (moveItem G))
  have hCount := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload context table)
    (Machine.runs_batchLength (xs.map (moveItem G)))
  have hRows := Machine.runs_mapSharedRecords scaleItem context xs (moveItem G)
    (fun a => G.arcsWord a.1 ++ ratWord (moveWeight G D Y a)) (fun a ha => runs_scaleItem G D Y a (hn a ha))
  simpa only [Machine.scaleMoves,mixWord,listWord,scaledMoves,List.length_map,List.flatMap_map,Function.comp_def] using
    Machine.runs_concatOutput _ _ _ _ _ hCount hRows

end WeightedECSS
