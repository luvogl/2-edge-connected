module

public import Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Residual reachability and shortest labelled augmenting walks.

Adapted from `forest-augmentation/Solution/Flow/Residual.lean` at revision `ff10561`.
-/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights.Flow

open Finset

@[expose] def directedCutValue {V E : Type*} [DecidableEq V] [Fintype E]
    (tail head : E → V) (w : E → ℚ) (U : Finset V) : ℚ :=
  ∑ e, if tail e ∉ U ∧ head e ∈ U then w e else 0

private theorem inflationary_finset_iteration_fixed {V : Type*} [Fintype V] [DecidableEq V]
    (step : Finset V → Finset V) (hstep : ∀ A, A ⊆ step A)
    (fuel : ℕ) (A : Finset V) (hfuel : Fintype.card V ≤ A.card + fuel) :
    step (step^[fuel] A) = step^[fuel] A := by
  induction fuel generalizing A with
  | zero =>
    change step A = A
    exact (eq_of_subset_of_card_le (hstep A) ((card_le_univ _).trans (by simpa using hfuel))).symm
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    by_cases he : step A = A
    · have hiter (k : ℕ) : step^[k] A = A := by
        induction k with
        | zero => rfl
        | succ k ih => simpa only [Function.iterate_succ_apply, he] using ih
      rw [he, hiter, he]
    · have hstrict := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hstep A, Ne.symm he⟩)
      exact ih _ (by omega)

@[expose] def flowDivergence {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℚ) (v : V) : ℚ :=
  (∑ a, if v = tail a then f a else 0) - ∑ a, if v = head a then f a else 0

@[expose] def FeasibleArcFlow {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (source sink : V) : Prop :=
  (∀ a, 0 ≤ f a ∧ f a ≤ c a) ∧
    ∀ v, v ≠ source → v ≠ sink → flowDivergence tail head f v = 0

@[expose] def residualTail {V E : Type*} (tail head : E → V) (a : E × Bool) : V :=
  if a.2 then head a.1 else tail a.1

@[expose] def residualHead {V E : Type*} (tail head : E → V) (a : E × Bool) : V :=
  if a.2 then tail a.1 else head a.1

@[expose] def residualCapacity {E : Type*} (c f : E → ℚ) (a : E × Bool) : ℚ :=
  if a.2 then f a.1 else c a.1 - f a.1

theorem residual_capacity_nonneg {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (s t : V)
    (h : FeasibleArcFlow tail head c f s t) (a : E × Bool) :
    0 ≤ residualCapacity c f a := by
  rcases a with ⟨a, b⟩
  cases b
  · exact sub_nonneg.mpr (h.1 a).2
  · exact (h.1 a).1

private theorem flow_divergence_sum_cut {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℚ) (U : Finset V) :
    (∑ v ∈ U, flowDivergence tail head f v) =
      directedCutValue head tail f U - directedCutValue tail head f U := by
  simp only [flowDivergence, sum_sub_distrib, directedCutValue]
  rw [sum_comm (s := U), sum_comm (s := U), ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  by_cases htail : tail a ∈ U <;> by_cases hhead : head a ∈ U <;>
    simp [Finset.sum_ite_eq', htail, hhead]

private theorem directed_cut_complement {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℚ) (U : Finset V) :
    directedCutValue tail head f (univ \ U) = directedCutValue head tail f U := by
  unfold directedCutValue
  apply sum_congr rfl
  intro a _
  by_cases htail : tail a ∈ U <;> by_cases hhead : head a ∈ U <;> simp [htail, hhead]

private theorem residual_cut_gap {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (s t : V)
    (h : FeasibleArcFlow tail head c f s t) (U : Finset V) (ht : t ∈ U) (hs : s ∉ U) :
    directedCutValue (residualTail tail head) (residualHead tail head) (residualCapacity c f) U =
      directedCutValue tail head c U - flowDivergence tail head f s := by
  have hflow : (∑ v ∈ univ \ U, flowDivergence tail head f v) =
      flowDivergence tail head f s := by
    rw [sum_eq_single s]
    · intro b hb hne
      exact h.2 b hne (fun he => (mem_sdiff.mp hb).2 (he.symm ▸ ht))
    · exact fun hn => (hn (mem_sdiff.mpr ⟨mem_univ _, hs⟩)).elim
  rw [flow_divergence_sum_cut, directed_cut_complement, directed_cut_complement] at hflow
  rw [← hflow]
  simp only [directedCutValue, Fintype.sum_prod_type, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [show (univ : Finset Bool) = {false, true} by decide]
  by_cases htail : tail a ∈ U <;> by_cases hhead : head a ∈ U <;>
    simp [residualTail, residualHead, residualCapacity, htail, hhead]

/-- Add the tails of all positive residual arcs whose heads already reach the sink. -/
@[expose] def extendResidualShore {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (w : E → ℚ) (U : Finset V) : Finset V :=
  U ∪ (univ.filter fun a => 0 < w a ∧ head a ∈ U).image tail

private theorem extend_residual_shore_closed {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (w : E → ℚ) (U : Finset V)
    (h : extendResidualShore tail head w U = U) {a : E}
    (hw : 0 < w a) (hU : head a ∈ U) : tail a ∈ U := by
  rw [← h]
  exact mem_union_right _ (mem_image_of_mem tail (mem_filter.mpr ⟨mem_univ _, hw, hU⟩))

private theorem grow_residual_shore_subset {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (w : E → ℚ) (U : Finset V)
    (h : ∀ a, 0 < w a → head a ∈ U → tail a ∈ U) (S : Finset V) (hS : S ⊆ U) :
    extendResidualShore tail head w S ⊆ U := by
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · exact hS hv
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    obtain ⟨haw, hah⟩ := (mem_filter.mp ha).2
    exact h a haw (hS hah)

@[expose] def leastResidualShore {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (sink : V) : Finset V :=
  (extendResidualShore (residualTail tail head) (residualHead tail head)
    (residualCapacity c f))^[Fintype.card V] {sink}

/-- A feasible flow with no residual path from source to sink certifies
the minimum cut. Growing backwards from the sink yields the least side
among all minimum cuts that contain the sink. -/
theorem least_residual_shore_cut_certificate {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (source sink : V)
    (hFlow : FeasibleArcFlow tail head c f source sink)
    (hsource : source ∉ leastResidualShore tail head c f sink) :
    let M := leastResidualShore tail head c f sink
    let cost := directedCutValue tail head c
    sink ∈ M ∧ source ∉ M ∧ cost M = flowDivergence tail head f source ∧
      ∀ U : Finset V, sink ∈ U → source ∉ U → cost M ≤ cost U ∧ (cost U = cost M → M ⊆ U) := by
  intro M cost
  let rt := residualTail tail head
  let rh := residualHead tail head
  let w := residualCapacity c f
  let step := extendResidualShore rt rh w
  let residualCut := directedCutValue rt rh w
  let value := flowDivergence tail head f source
  have hsub (S : Finset V) : S ⊆ step S := subset_union_left
  have hfixed : step M = M := inflationary_finset_iteration_fixed step hsub _ _ (by omega)
  have hsink_iter (n : ℕ) : sink ∈ step^[n] {sink} := by
    induction n with
    | zero => exact mem_singleton_self _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hsub _ ih
  have hsink : sink ∈ M := hsink_iter _
  have hw (a : E × Bool) : 0 ≤ w a := residual_capacity_nonneg tail head c f source sink hFlow a
  have hterm (U : Finset V) (a : E × Bool) :
      0 ≤ (if rt a ∉ U ∧ rh a ∈ U then w a else 0) := by
    split
    · exact hw a
    · exact le_rfl
  have hN (U : Finset V) : 0 ≤ residualCut U := sum_nonneg fun a _ => hterm U a
  have hMzero : residualCut M = 0 := by
    apply sum_eq_zero
    intro a _
    by_cases ha : rt a ∉ M ∧ rh a ∈ M
    · rw [ite_eq_left ha]
      refine le_antisymm (le_of_not_gt ?_) (hw a)
      exact fun hw => ha.1 (extend_residual_shore_closed rt rh w M hfixed hw ha.2)
    · exact ite_eq_right ha
  have hgapM : residualCut M = cost M - value := residual_cut_gap tail head c f source sink hFlow M hsink hsource
  have hcost : cost M = value := by linarith only [hMzero, hgapM]
  refine ⟨hsink, hsource, hcost, fun U hUi hUo => ?_⟩
  have hgap : residualCut U = cost U - value := residual_cut_gap tail head c f source sink hFlow U hUi hUo
  refine ⟨by linarith only [hgap, hcost, hN U], fun he => ?_⟩
  have hUzero : residualCut U = 0 := by linarith only [hgap, hcost, he]
  have hUclosed (a : E × Bool) (hpos : 0 < w a) (hhead : rh a ∈ U) : rt a ∈ U := by
    by_contra htail
    have hone : (if rt a ∉ U ∧ rh a ∈ U then w a else 0) ≤ residualCut U := by
      unfold residualCut directedCutValue
      exact single_le_sum (fun b _ => hterm U b) (mem_univ a)
    rw [ite_eq_left ⟨htail, hhead⟩, hUzero] at hone
    exact (not_lt_of_ge hone) hpos
  have hiter (n : ℕ) : step^[n] {sink} ⊆ U := by
    induction n with
    | zero => exact singleton_subset_iff.mpr hUi
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact grow_residual_shore_subset rt rh w U hUclosed _ ih
  exact hiter _

inductive ResidualWalk {V E : Type*} (tail head : E → V) (c f : E → ℚ) (d : ℚ) :
    V → V → List (E × Bool) → Prop
  | nil (v : V) : ResidualWalk tail head c f d v v []
  | cons (a : E × Bool) {sink : V} {rest : List (E × Bool)}
      (hcap : d ≤ residualCapacity c f a)
      (walk : ResidualWalk tail head c f d (residualHead tail head a) sink rest) :
      ResidualWalk tail head c f d (residualTail tail head a) sink (a :: rest)

@[expose] def residualArcDelta {E : Type*} [DecidableEq E] (d : ℚ) (a : E × Bool) (e : E) : ℚ :=
  if e = a.1 then (if a.2 then -d else d) else 0

@[expose] def residualWalkDelta {E : Type*} [DecidableEq E]
    (d : ℚ) : List (E × Bool) → E → ℚ
  | [], _ => 0
  | a :: rest, e => residualArcDelta d a e + residualWalkDelta d rest e

private theorem flow_divergence_add {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f g : E → ℚ) (v : V) :
    flowDivergence tail head (fun e => f e + g e) v =
      flowDivergence tail head f v + flowDivergence tail head g v := by
  have h (ends : E → V) : (∑ a, if v = ends a then f a + g a else 0) =
      (∑ a, if v = ends a then f a else 0) + ∑ a, if v = ends a then g a else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    split <;> simp_all
  simp only [flowDivergence, h]
  ring

private theorem residual_arc_delta_divergence {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (d : ℚ) (a : E × Bool) (v : V) :
    flowDivergence tail head (residualArcDelta d a) v =
      (if v = residualTail tail head a then d else 0) -
        (if v = residualHead tail head a then d else 0) := by
  have h (ends : E → V) : (∑ e, if v = ends e then residualArcDelta d a e else 0) =
      if v = ends a.1 then (if a.2 then -d else d) else 0 := by
    rw [sum_eq_single a.1]
    · simp [residualArcDelta]
    · intro b _ hb
      simp [residualArcDelta, hb]
    · simp
  rw [flowDivergence, h tail, h head]
  rcases a with ⟨a, b⟩
  cases b
  · rfl
  · change (if v = tail a then -d else 0) - (if v = head a then -d else 0) =
      (if v = head a then d else 0) - (if v = tail a then d else 0)
    split_ifs <;> ring

private theorem residual_walk_delta_divergence {V E : Type*}
    [Fintype E] [DecidableEq V] [DecidableEq E] (tail head : E → V) (c f : E → ℚ) (d : ℚ)
    (source sink : V) (path : List (E × Bool)) (hpath : ResidualWalk tail head c f d source sink path)
    (v : V) :
    flowDivergence tail head (residualWalkDelta d path) v =
      (if v = source then d else 0) - (if v = sink then d else 0) := by
  induction hpath with
  | nil s => simp [flowDivergence, residualWalkDelta]
  | cons a hcap walk ih =>
    simp only [residualWalkDelta, flow_divergence_add, residual_arc_delta_divergence, ih]
    ring

private theorem residual_walk_delta_on_label {E : Type*} [DecidableEq E]
    (d : ℚ) (path : List (E × Bool)) (hpath : (path.map Prod.fst).Nodup) (e : E) :
    residualWalkDelta d path e =
      if (e, false) ∈ path then d else if (e, true) ∈ path then -d else 0 := by
  induction path with
  | nil => simp [residualWalkDelta]
  | cons a path ih =>
    rw [List.map_cons, List.nodup_cons] at hpath
    rcases a with ⟨a, b⟩
    by_cases h : e = a
    · subst e
      have hf : (a, false) ∉ path := fun ha =>
        hpath.1 (List.mem_map.mpr ⟨(a, false), ha, rfl⟩)
      have ht : (a, true) ∉ path := fun ha =>
        hpath.1 (List.mem_map.mpr ⟨(a, true), ha, rfl⟩)
      cases b <;> simp [residualWalkDelta, residualArcDelta, ih hpath.2, List.mem_cons, hf, ht]
    · simp [residualWalkDelta, residualArcDelta, ih hpath.2, List.mem_cons, h]

private theorem residual_walk_has_room {V E : Type*}
    (tail head : E → V) (c f : E → ℚ) (d : ℚ) (source sink : V)
    (path : List (E × Bool)) (hpath : ResidualWalk tail head c f d source sink path) :
    ∀ a ∈ path, d ≤ residualCapacity c f a := by
  induction hpath with
  | nil => simp
  | cons b hb walk ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hb
    · exact ih a ha

/-- A residual walk using each original label at most once raises the
flow by its positive augmentation without exceeding any capacity. -/
private theorem augment_along_residual_walk {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (c f : E → ℚ) (d : ℚ) (hd : 0 < d)
    (source sink : V) (hne : source ≠ sink) (hf : FeasibleArcFlow tail head c f source sink)
    (path : List (E × Bool)) (hpath : ResidualWalk tail head c f d source sink path)
    (hlabels : (path.map Prod.fst).Nodup) :
    let g := fun e => f e + residualWalkDelta d path e
    FeasibleArcFlow tail head c g source sink ∧
      flowDivergence tail head g source = flowDivergence tail head f source + d := by
  intro g
  have hcap := residual_walk_has_room tail head c f d source sink path hpath
  have hdiv (v : V) :
      flowDivergence tail head g v = flowDivergence tail head f v +
        ((if v = source then d else 0) - (if v = sink then d else 0)) := by
    dsimp only [g]
    rw [flow_divergence_add, residual_walk_delta_divergence tail head c f d source sink path hpath]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e
    dsimp only [g]
    rw [residual_walk_delta_on_label d path hlabels]
    by_cases hforward : (e, false) ∈ path
    · rw [ite_eq_left hforward]
      have h := hcap (e, false) hforward
      change d ≤ c e - f e at h
      exact ⟨by linarith only [(hf.1 e).1, hd], by linarith only [h]⟩
    · rw [ite_eq_right hforward]
      by_cases hreverse : (e, true) ∈ path
      · rw [ite_eq_left hreverse]
        have h := hcap (e, true) hreverse
        change d ≤ f e at h
        exact ⟨by linarith only [h], by linarith only [(hf.1 e).2, hd]⟩
      · simpa only [ite_eq_right hreverse, add_zero] using hf.1 e
  · intro v hvs hvt
    simp [hdiv, hvs, hvt, hf.2 v hvs hvt]
  · simp [hdiv, hne]

/-- Reuse the previous search layer when possible. Otherwise follow the first
positive arc into the previous layer in the supplied label order. -/
@[expose] def findResidualWalk {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (arcs : List (E × Bool)) (sink : V) :
    ℕ → V → Option (List (E × Bool))
  | 0, v => if v = sink then some [] else none
  | n + 1, v =>
    let earlier := (extendResidualShore (residualTail tail head) (residualHead tail head)
      (residualCapacity c f))^[n] {sink}
    if v ∈ earlier then findResidualWalk tail head c f arcs sink n v
    else
      (arcs.find? fun a => decide (residualTail tail head a = v ∧ 0 < residualCapacity c f a ∧
        residualHead tail head a ∈ earlier)).bind fun a =>
        (findResidualWalk tail head c f arcs sink n (residualHead tail head a)).map (List.cons a)

private theorem residual_walk_weaken {V E : Type*}
    (tail head : E → V) (c f : E → ℚ) (d e : ℚ) (hde : d ≤ e)
    (v sink : V) (P : List (E × Bool)) (hP : ResidualWalk tail head c f e v sink P) :
    ResidualWalk tail head c f d v sink P := by
  induction hP with
  | nil v => exact .nil v
  | cons a ha hP ih => exact .cons a (hde.trans ha) ih

private theorem residual_tail_mem_of_same_label {V E : Type*} (tail head : E → V)
    (a b : E × Bool) (A : Finset V) (he : a.1 = b.1)
    (hTail : residualTail tail head b ∈ A) (hHead : residualHead tail head b ∈ A) :
    residualTail tail head a ∈ A := by
  rcases a with ⟨a, i⟩
  rcases b with ⟨b, j⟩
  dsimp only at he
  subst b
  cases i <;> cases j <;> first | exact hTail | exact hHead

private theorem residual_search_layers_mono {V : Type*} [DecidableEq V]
    (step : Finset V → Finset V) (hincl : ∀ A, A ⊆ step A)
    (U : Finset V) {k n : ℕ} (h : k ≤ n) :
    step^[k] U ⊆ step^[n] U := by
  induction n with
  | zero =>
    have he : k = 0 := Nat.eq_zero_of_le_zero h
    subst k
    exact Subset.rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with he | hlt
    · rw [he]
    · rw [Function.iterate_succ_apply']
      exact (ih (Nat.le_of_lt_succ hlt)).trans (hincl _)

theorem find_residual_walk_spec {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (arcs : List (E × Bool)) (hall : ∀ a, a ∈ arcs) (sink : V) :
    let rt := residualTail tail head
    let rh := residualHead tail head
    let w := residualCapacity c f
    let step := extendResidualShore rt rh w
    ∀ (n : ℕ) (v : V), v ∈ step^[n] {sink} →
      ∃ P, findResidualWalk tail head c f arcs sink n v = some P ∧
        (P.map Prod.fst).Nodup ∧ P.length ≤ n ∧
        (∀ k < P.length, v ∉ step^[k] {sink}) ∧
        (∀ a ∈ P, rt a ∈ step^[n] {sink} ∧ rh a ∈ step^[n] {sink}) ∧
        ∃ d : ℚ, 0 < d ∧ ResidualWalk tail head c f d v sink P := by
  intro rt rh w step n
  induction n with
  | zero =>
    intro v hv
    have he : v = sink := mem_singleton.mp hv
    subst v
    exact ⟨[], by simp [findResidualWalk], by simp, by simp, by simp, by simp, 1, zero_lt_one, .nil sink⟩
  | succ n ih =>
    intro v hv
    let earlier := step^[n] {sink}
    have hsub : earlier ⊆ step earlier := subset_union_left
    rw [Function.iterate_succ_apply'] at hv
    change v ∈ step earlier at hv
    by_cases hold : v ∈ earlier
    · obtain ⟨P, hfind, hlabels, hlen, hshort, hends, d, hd, hwalk⟩ := ih v hold
      refine ⟨P, ?_, hlabels, hlen.trans (Nat.le_succ _), hshort, ?_, d, hd, hwalk⟩
      · change (if v ∈ earlier then findResidualWalk tail head c f arcs sink n v else _) = _
        rw [ite_eq_left hold]
        exact hfind
      · intro a ha
        rw [Function.iterate_succ_apply']
        exact ⟨hsub (hends a ha).1, hsub (hends a ha).2⟩
    · have hnew := (mem_union.mp hv).resolve_left hold
      obtain ⟨b, hb, htail⟩ := mem_image.mp hnew
      obtain ⟨hbpos, hbhead⟩ := (mem_filter.mp hb).2
      let acceptable (a : E × Bool) : Bool := decide (rt a = v ∧ 0 < w a ∧ rh a ∈ earlier)
      have hsome : (arcs.find? acceptable).isSome := List.find?_isSome.mpr
        ⟨b, hall b, decide_eq_true ⟨htail, hbpos, hbhead⟩⟩
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
      have hOk : acceptable a = true := List.find?_some ha
      obtain ⟨hat, hapos, hah⟩ : rt a = v ∧ 0 < w a ∧ rh a ∈ earlier :=
        of_decide_eq_true hOk
      obtain ⟨P, hfind, hlabels, hlen, hshort, hends, d, hd, hwalk⟩ := ih (rh a) hah
      refine ⟨a :: P, ?_, ?_, by simpa using Nat.succ_le_succ hlen, ?_, ?_, min (w a) d,
        lt_min hapos hd, ?_⟩
      · change (if v ∈ earlier then _ else (arcs.find? acceptable).bind _) = _
        rw [ite_eq_right hold, ha]
        change (findResidualWalk tail head c f arcs sink n (rh a)).map (List.cons a) = _
        rw [hfind]
        rfl
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => hold ?_, hlabels⟩
        obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
        exact hat ▸ residual_tail_mem_of_same_label tail head a r earlier he.symm
          (hends r hr).1 (hends r hr).2
      · intro k hk hmem
        have hkn : k ≤ n := by
          simp only [List.length_cons] at hk
          omega
        exact hold (residual_search_layers_mono step (fun _ => subset_union_left)
          {sink} hkn hmem)
      · intro r hr
        rw [Function.iterate_succ_apply']
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨hat.symm ▸ hv, hsub hah⟩
        · exact ⟨hsub (hends r hr).1, hsub (hends r hr).2⟩
      · rw [← hat]
        exact ResidualWalk.cons a (min_le_left _ _)
          (residual_walk_weaken tail head c f _ d (min_le_right _ _) (rh a) sink P hwalk)

private theorem residual_walk_reaches_by_length {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (d : ℚ) (hd : 0 < d)
    (source sink : V) (P : List (E × Bool)) (hP : ResidualWalk tail head c f d source sink P) :
    let step := extendResidualShore (residualTail tail head) (residualHead tail head) (residualCapacity c f)
    source ∈ step^[P.length] {sink} := by
  intro step
  induction hP with
  | nil v => exact mem_singleton_self v
  | cons a ha walk ih =>
    rw [List.length_cons, Function.iterate_succ_apply']
    exact mem_union_right _ (mem_image_of_mem (residualTail tail head)
      (mem_filter.mpr ⟨mem_univ a, hd.trans_le ha, ih⟩))

private theorem residual_walk_reset_amount {V E : Type*}
    (tail head : E → V) (c f : E → ℚ) (d amount : ℚ)
    (source sink : V) (P : List (E × Bool)) (hP : ResidualWalk tail head c f d source sink P)
    (hbound : ∀ a ∈ P, amount ≤ residualCapacity c f a) :
    ResidualWalk tail head c f amount source sink P := by
  induction hP with
  | nil v => exact .nil v
  | cons a ha walk ih =>
    exact .cons a (hbound a (List.mem_cons_self)) (ih (fun b hb => hbound b (List.mem_cons_of_mem _ hb)))

@[expose] def reverseResidualArc {E : Type*} (a : E × Bool) : E × Bool := (a.1, !a.2)

private theorem residual_path_at_most_one_orientation {E : Type*}
    (P : List (E × Bool)) (hLabels : (P.map Prod.fst).Nodup) (e : E) :
    ¬ ((e, false) ∈ P ∧ (e, true) ∈ P) := by
  induction P with
  | nil => simp
  | cons a P ih =>
    rw [List.map_cons, List.nodup_cons] at hLabels
    rintro ⟨hf, ht⟩
    rcases List.mem_cons.mp hf with hf | hf
    · rcases List.mem_cons.mp ht with ht | ht
      · exact Bool.noConfusion (congrArg Prod.snd (hf.trans ht.symm))
      · have he : e = a.1 := congrArg Prod.fst hf
        exact hLabels.1 (List.mem_map.mpr ⟨_, ht, he⟩)
    · rcases List.mem_cons.mp ht with ht | ht
      · have he : e = a.1 := congrArg Prod.fst ht
        exact hLabels.1 (List.mem_map.mpr ⟨_, hf, he⟩)
      · exact ih hLabels.2 ⟨hf, ht⟩

end BoundedWeights.Flow
