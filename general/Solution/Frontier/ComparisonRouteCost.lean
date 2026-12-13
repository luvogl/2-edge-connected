module

public import Solution.Frontier.SegmentRouteComparison
import Mathlib.Tactic

/-! Assign the bypass blocks to their stops, and charge each comparison
label only once when building the comparison route. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3000000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.SegmentRoutes

variable (a : SegmentRoutes)

private lemma repeated_cost (n : ℕ) (e : a.Memory) (L : List a.Memory) :
    a.changeCost e (List.replicate n e ++ L) = a.changeCost e L := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,changeCost,ite_true,zero_add,ih]

private lemma block_charge (blocks : List (a.Memory × List a.StopId)) (prev : a.Memory) :
    a.changeCost prev (blocks.flatMap (fun x => x.2.map fun _ => x.1)) ≤
      2500 * (blocks.map (a.label ∘ Prod.fst)).sum := by
  induction blocks generalizing prev with
  | nil => simp [changeCost]
  | cons h t ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,mul_add]
    change a.changeCost prev (h.2.map (Function.const _ h.1) ++ _) ≤ _
    rw [List.map_const]
    let L := t.flatMap (fun x => x.2.map fun _ => x.1)
    cases hN : h.2.length with
    | zero =>
      rw [List.replicate_zero,List.nil_append]
      exact (ih prev).trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (a.label_nonneg _)))
    | succ n =>
      rw [List.replicate_succ,List.cons_append,changeCost,a.repeated_cost]
      refine add_le_add ?_ (ih h.1)
      split
      · exact mul_nonneg (by norm_num) (a.label_nonneg _)
      · exact le_rfl

theorem comparison_from_blocks (l : List a.StopId)
    (hWalk : SegmentWalk (fun i => (a.start i).val) (fun i => (a.finish i).val) 0 a.width l)
    (hAllow : ∀ i ∈ l, a.available i = true)
    (B : Finset a.Memory) (P : BypassCover (fun e i => a.works i e = true) B (l.filter a.demand)) :
    ∃ U L, a.fallback ∉ U ∧ a.network.Walk U a.source a.sink L ∧ (∀ j ∈ U, a.network.enabled j = true) ∧
      (∑ j ∈ U,a.network.spend j) ≤ (l.map a.base).sum + 2500*(∑ e ∈ B,a.label e) := by
  let assigned := P.blocks.flatMap (fun x => x.2.map fun i => (i,x.1))
  have hC : assigned.map Prod.fst = l.filter a.demand := by
    dsimp only [assigned]
    rw [List.map_flatMap]
    have hId (b : a.Memory × List a.StopId) : (b.2.map fun i => Prod.fst (i,b.1)) = b.2 := List.map_id b.2
    simpa only [List.map_map,Function.comp_def,hId] using P.covers
  have hWorks (x : a.StopId × a.Memory) (hx : x ∈ assigned) : a.works x.1 x.2 = true := by
    obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact P.applies b hb i hi
  obtain ⟨U,L,hNo,hW,hOn,hCost⟩ := a.comparison_route l hWalk hAllow assigned hC hWorks
  refine ⟨U,L,hNo,hW,hOn,hCost.trans (add_le_add (le_refl _) ?_)⟩
  have hEq : assigned.map Prod.snd = P.blocks.flatMap (fun x => x.2.map fun _ => x.1) := by
    simp only [assigned,List.map_flatMap,List.map_map,Function.comp_def]
  rw [hEq]
  exact (a.block_charge P.blocks (Fin.last a.labels)).trans
    (mul_le_mul_of_nonneg_left (P.cost a.label a.label_nonneg) (by norm_num))

end WeightedECSS.Frontier.SegmentRoutes
