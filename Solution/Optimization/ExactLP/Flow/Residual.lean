module

public import Solution.Optimization.ExactLP.Flow.DirectedCuts
public import Solution.Optimization.ExactLP.WordEncoding
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Flow.DirectedCuts
import all Solution.Optimization.ExactLP.WordEncoding

/-! # Residual reachability, augmenting flows, and rational capacity bounds -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def flowDivergence {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℚ) (v : V) : ℚ :=
  (∑ a, if v = tail a then f a else 0) - ∑ a, if v = head a then f a else 0

private def FeasibleArcFlow {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (source sink : V) : Prop :=
  (∀ a, 0 ≤ f a ∧ f a ≤ c a) ∧
    ∀ v, v ≠ source → v ≠ sink → flowDivergence tail head f v = 0

private def residualTail {V E : Type*} (tail head : E → V) (a : E × Bool) : V :=
  if a.2 then head a.1 else tail a.1

private def residualHead {V E : Type*} (tail head : E → V) (a : E × Bool) : V :=
  if a.2 then tail a.1 else head a.1

private def residualCapacity {E : Type*} (c f : E → ℚ) (a : E × Bool) : ℚ :=
  if a.2 then f a.1 else c a.1 - f a.1

private theorem residual_capacity_nonneg {V E : Type*} [Fintype E] [DecidableEq V]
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
private def extendResidualShore {V E : Type*} [Fintype E] [DecidableEq V]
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

private def leastResidualShore {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (sink : V) : Finset V :=
  (extendResidualShore (residualTail tail head) (residualHead tail head)
    (residualCapacity c f))^[Fintype.card V] {sink}

/-- A feasible flow with no residual path from source to sink certifies
the minimum cut. Growing backwards from the sink yields the least side
among all minimum cuts that contain the sink. -/
private theorem least_residual_shore_cut_certificate {V E : Type*}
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

private inductive ResidualWalk {V E : Type*} (tail head : E → V) (c f : E → ℚ) (d : ℚ) :
    V → V → List (E × Bool) → Prop
  | nil (v : V) : ResidualWalk tail head c f d v v []
  | cons (a : E × Bool) {sink : V} {rest : List (E × Bool)}
      (hcap : d ≤ residualCapacity c f a)
      (walk : ResidualWalk tail head c f d (residualHead tail head a) sink rest) :
      ResidualWalk tail head c f d (residualTail tail head a) sink (a :: rest)

private def residualArcDelta {E : Type*} [DecidableEq E] (d : ℚ) (a : E × Bool) (e : E) : ℚ :=
  if e = a.1 then (if a.2 then -d else d) else 0

private def residualWalkDelta {E : Type*} [DecidableEq E]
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
private def findResidualWalk {V E : Type*} [Fintype E] [DecidableEq V]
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

private theorem find_residual_walk_spec {V E : Type*} [Fintype E] [DecidableEq V]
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

private def reverseResidualArc {E : Type*} (a : E × Bool) : E × Bool := (a.1, !a.2)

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

/-- After augmenting, the residual capacity decreases on each used arc
and increases on its reverse. Every other residual capacity is unchanged. -/
private theorem residual_capacity_after_augmentation {E : Type*} [DecidableEq E]
    (c f : E → ℚ) (d : ℚ) (P : List (E × Bool)) (hLabels : (P.map Prod.fst).Nodup)
    (a : E × Bool) :
    let g (e : E) := f e + residualWalkDelta d P e
    residualCapacity c g a =
      if a ∈ P then residualCapacity c f a - d
      else if reverseResidualArc a ∈ P then residualCapacity c f a + d
      else residualCapacity c f a := by
  intro g
  rcases a with ⟨e, b⟩
  have hdelta := residual_walk_delta_on_label d P hLabels e
  have he := residual_path_at_most_one_orientation P hLabels e
  cases b
  · change c e - (f e + residualWalkDelta d P e) =
      if (e, false) ∈ P then c e - f e - d
      else if (e, true) ∈ P then c e - f e + d else c e - f e
    rw [hdelta]
    split_ifs <;> ring
  · change f e + residualWalkDelta d P e =
      if (e, true) ∈ P then f e - d else if (e, false) ∈ P then f e + d else f e
    rw [hdelta]
    by_cases hf : (e, false) ∈ P <;> by_cases ht : (e, true) ∈ P
    · exact (he ⟨hf, ht⟩).elim
    · rw [ite_eq_left hf, ite_eq_right ht, ite_eq_left hf]
    · rw [ite_eq_right hf, ite_eq_left ht, ite_eq_left ht]
      ring
    · simp [hf, ht]

/-- One shortest residual augmentation with its exact bottleneck. The
label order determines which shortest walk is chosen. -/
private def residualFlowStep {V E : Type*} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (c f : E → ℚ) (arcs : List (E × Bool)) (source sink : V) :
    Option (List (E × Bool) × ℚ × (E → ℚ)) :=
  if source ∈ leastResidualShore tail head c f sink then
    (findResidualWalk tail head c f arcs sink (Fintype.card V) source).bind fun P =>
      (P.map (residualCapacity c f)).min?.map fun d => (P, d, fun e => f e + residualWalkDelta d P e)
  else none

private theorem residual_flow_step_augments {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (c f : E → ℚ) (arcs : List (E × Bool)) (hall : ∀ a, a ∈ arcs)
    (source sink : V) (hne : source ≠ sink)
    (hf : FeasibleArcFlow tail head c f source sink)
    (hsource : source ∈ leastResidualShore tail head c f sink) :
    ∃ (P : List (E × Bool)) (d : ℚ) (g : E → ℚ),
      residualFlowStep tail head c f arcs source sink = some (P, d, g) ∧
      0 < d ∧ (P.map Prod.fst).Nodup ∧ ResidualWalk tail head c f d source sink P ∧
      (∃ a ∈ P, residualCapacity c f a = d ∧ residualCapacity c g a = 0) ∧
      (∀ Q e, 0 < e → ResidualWalk tail head c f e source sink Q → P.length ≤ Q.length) ∧
      (∀ a, residualCapacity c g a =
        if a ∈ P then residualCapacity c f a - d
        else if reverseResidualArc a ∈ P then residualCapacity c f a + d
        else residualCapacity c f a) ∧
      FeasibleArcFlow tail head c g source sink ∧
      flowDivergence tail head g source = flowDivergence tail head f source + d := by
  obtain ⟨P, hfind, hlabels, _, hshort, _, d₀, hd₀, hwalk⟩ :=
    find_residual_walk_spec tail head c f arcs hall sink (Fintype.card V) source hsource
  have hP : P ≠ [] := by
    intro h
    subst P
    cases hwalk
    exact hne rfl
  have hsome : ∃ d, (P.map (residualCapacity c f)).min? = some d := by
    cases hm : (P.map (residualCapacity c f)).min? with
    | none => exact (hP (by simpa using List.min?_eq_none_iff.mp hm)).elim
    | some d => exact ⟨d, rfl⟩
  obtain ⟨d, hd⟩ := hsome
  obtain ⟨hm, hleast⟩ := List.min?_eq_some_iff.mp hd
  obtain ⟨a, ha, had⟩ := List.mem_map.mp hm
  have hpos : 0 < d := had ▸ hd₀.trans_le (residual_walk_has_room tail head c f d₀ source sink P hwalk a ha)
  have hbound (b : E × Bool) (hb : b ∈ P) : d ≤ residualCapacity c f b :=
    hleast _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
  have hwalk' := residual_walk_reset_amount tail head c f d₀ d source sink P hwalk hbound
  let g (e : E) := f e + residualWalkDelta d P e
  obtain ⟨hg, hvalue⟩ := augment_along_residual_walk tail head c f d hpos source sink hne hf P hwalk' hlabels
  have hcapacity := residual_capacity_after_augmentation c f d P hlabels
  have hzero : residualCapacity c g a = 0 := by
    change residualCapacity c (fun e => f e + residualWalkDelta d P e) a = 0
    rw [hcapacity a, ite_eq_left ha, had, sub_self]
  refine ⟨P, d, g, ?_, hpos, hlabels, hwalk', ⟨a, ha, had, hzero⟩, ?_, hcapacity, hg, hvalue⟩
  · rw [residualFlowStep, ite_eq_left hsource, hfind]
    change (P.map (residualCapacity c f)).min?.map (fun e => (P, e, _)) = _
    rw [hd]
    rfl
  · intro Q e he hQ
    by_contra! h
    exact hshort Q.length h (residual_walk_reaches_by_length tail head c f e he source sink Q hQ)

private theorem shortest_residual_walk_tail {V E : Type*}
    (tail head : E → V) (c f : E → ℚ) (d : ℚ) (hd : 0 < d)
    (a : E × Bool) (ha : d ≤ residualCapacity c f a)
    (sink : V) (P : List (E × Bool))
    (hshort : ∀ Q e, 0 < e → ResidualWalk tail head c f e (residualTail tail head a) sink Q →
      (a :: P).length ≤ Q.length) :
    ∀ Q e, 0 < e → ResidualWalk tail head c f e (residualHead tail head a) sink Q →
      P.length ≤ Q.length := by
  intro Q e he hQ
  let b := min d e
  have hb : 0 < b := lt_min hd he
  have hQ' := residual_walk_weaken tail head c f b e (min_le_right _ _) _ _ Q hQ
  have h := hshort (a :: Q) b hb (.cons a ((min_le_left _ _).trans ha) hQ')
  simp only [List.length_cons] at h
  omega

/-- Every arc of a shortest residual walk decreases distance to the sink
by one. The distances are represented by their first search layers. -/
private theorem shortest_residual_arcs_descend {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (arcs : List (E × Bool)) (hall : ∀ a, a ∈ arcs)
    (d : ℚ) (hd : 0 < d) (source sink : V) (P : List (E × Bool))
    (hP : ResidualWalk tail head c f d source sink P)
    (hshort : ∀ Q e, 0 < e → ResidualWalk tail head c f e source sink Q → P.length ≤ Q.length) :
    let rt := residualTail tail head
    let rh := residualHead tail head
    let step := extendResidualShore rt rh (residualCapacity c f)
    ∀ a ∈ P, ∃ n : ℕ, n < P.length ∧ rt a ∈ step^[n + 1] {sink} ∧ rh a ∈ step^[n] {sink} ∧
      (∀ k < n + 1, rt a ∉ step^[k] {sink}) ∧ (∀ k < n, rh a ∉ step^[k] {sink}) := by
  intro rt rh step
  have hmin {v : V} {R : List (E × Bool)}
      (hR : ∀ Q e, 0 < e → ResidualWalk tail head c f e v sink Q → R.length ≤ Q.length)
      (k : ℕ) (hk : k < R.length) (hmem : v ∈ step^[k] {sink}) : False := by
    obtain ⟨Q, _, _, hlen, _, _, e, he, hwalk⟩ := find_residual_walk_spec tail head c f arcs hall sink k v hmem
    have h := hR Q e he hwalk
    omega
  induction hP with
  | nil => simp
  | @cons a s rest ha hWalk ih =>
    intro b hb
    have htail := shortest_residual_walk_tail tail head c f d hd a ha s rest hshort
    rcases List.mem_cons.mp hb with rfl | hrest
    · refine ⟨rest.length, by simp, ?_, ?_, hmin hshort, hmin htail⟩
      · exact residual_walk_reaches_by_length tail head c f d hd _ _ (b :: rest) (.cons b ha hWalk)
      · exact residual_walk_reaches_by_length tail head c f d hd _ _ rest hWalk
    · obtain ⟨n, hn, ht, hh, hnt, hnh⟩ := ih htail hmin b hrest
      exact ⟨n, hn.trans (by simp), ht, hh, hnt, hnh⟩

private def residualLayer {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (sink : V) (k : ℕ) : Finset V :=
  (extendResidualShore (residualTail tail head) (residualHead tail head)
    (residualCapacity c f))^[k] {sink}

private theorem residual_layer_mono {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (sink : V) {k n : ℕ} (h : k ≤ n) :
    residualLayer tail head c f sink k ⊆ residualLayer tail head c f sink n :=
  residual_search_layers_mono _ (fun _ => subset_union_left) _ h

private theorem residual_layer_succ {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (sink : V) (k : ℕ) :
    residualLayer tail head c f sink (k + 1) =
      extendResidualShore (residualTail tail head) (residualHead tail head) (residualCapacity c f)
        (residualLayer tail head c f sink k) :=
  Function.iterate_succ_apply' _ _ _

private theorem residual_tail_reverse {V E : Type*} (tail head : E → V) (a : E × Bool) :
    residualTail tail head (reverseResidualArc a) = residualHead tail head a := by
  rcases a with ⟨e, b⟩
  cases b <;> rfl

private theorem residual_head_reverse {V E : Type*} (tail head : E → V) (a : E × Bool) :
    residualHead tail head (reverseResidualArc a) = residualTail tail head a := by
  rcases a with ⟨e, b⟩
  cases b <;> rfl

private theorem new_positive_residual_arc {E : Type*} [DecidableEq E]
    (c f g : E → ℚ) (d : ℚ) (hd : 0 < d) (P : List (E × Bool))
    (hupdate : ∀ a, residualCapacity c g a =
      if a ∈ P then residualCapacity c f a - d
      else if reverseResidualArc a ∈ P then residualCapacity c f a + d
      else residualCapacity c f a)
    (a : E × Bool) (hnew : 0 < residualCapacity c g a) (hold : ¬ 0 < residualCapacity c f a) :
    reverseResidualArc a ∈ P := by
  by_contra hrev
  have h := hupdate a
  by_cases ha : a ∈ P
  · rw [ite_eq_left ha] at h
    linarith only [h, hnew, hd, le_of_not_gt hold]
  · rw [ite_eq_right ha, ite_eq_right hrev] at h
    exact hold (h ▸ hnew)

private theorem new_residual_arc_stays_in_layer {V E : Type*}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (c f g : E → ℚ) (sink : V)
    (d : ℚ) (hd : 0 < d) (P : List (E × Bool))
    (hupdate : ∀ a, residualCapacity c g a =
      if a ∈ P then residualCapacity c f a - d
      else if reverseResidualArc a ∈ P then residualCapacity c f a + d
      else residualCapacity c f a)
    (hdesc : ∀ a ∈ P, ∃ n : ℕ, n < P.length ∧
      residualTail tail head a ∈ residualLayer tail head c f sink (n + 1) ∧
      residualHead tail head a ∈ residualLayer tail head c f sink n ∧
      (∀ k < n + 1, residualTail tail head a ∉ residualLayer tail head c f sink k) ∧
      (∀ k < n, residualHead tail head a ∉ residualLayer tail head c f sink k))
    (a : E × Bool) (hnew : 0 < residualCapacity c g a) (hold : ¬ 0 < residualCapacity c f a)
    (k : ℕ) (hh : residualHead tail head a ∈ residualLayer tail head c f sink k) :
    residualTail tail head a ∈ residualLayer tail head c f sink k := by
  have hrev := new_positive_residual_arc c f g d hd P hupdate a hnew hold
  obtain ⟨n, _, _, ht, he, _⟩ := hdesc (reverseResidualArc a) hrev
  rw [residual_head_reverse] at ht
  simp only [residual_tail_reverse] at he
  have hn : n ≤ k := by
    by_contra! hn
    exact he k (by omega) hh
  exact residual_layer_mono tail head c f sink hn ht

/-- Every backward search layer after an augmentation is contained in its
previous layer of the same index. New residual arcs reverse arcs of the
chosen path and hence stay inside the old layer that contains their head. -/
private theorem residual_layers_shrink {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f g : E → ℚ) (sink : V)
    (hnew : ∀ a, 0 < residualCapacity c g a → ¬ 0 < residualCapacity c f a →
      ∀ k, residualHead tail head a ∈ residualLayer tail head c f sink k →
        residualTail tail head a ∈ residualLayer tail head c f sink k) :
    ∀ k, residualLayer tail head c g sink k ⊆ residualLayer tail head c f sink k := by
  intro k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [residual_layer_succ tail head c g sink]
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact residual_layer_mono tail head c f sink (Nat.le_succ k) (ih hv)
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
      obtain ⟨hpos, hhead⟩ := (mem_filter.mp ha).2
      have hh := ih hhead
      by_cases hf : 0 < residualCapacity c f a
      · rw [residual_layer_succ tail head c f sink]
        exact mem_union_right _ (mem_image_of_mem (residualTail tail head)
          (mem_filter.mpr ⟨mem_univ a, hf, hh⟩))
      · exact residual_layer_mono tail head c f sink (Nat.le_succ k) (hnew a hpos hf k hh)

private def advancingResidualArcs {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V) (c f : E → ℚ) (sink : V) :
    Finset (E × Bool) :=
  univ.filter fun a => 0 < residualCapacity c f a ∧ ∃ k : Fin (Fintype.card V),
    residualHead tail head a ∈ residualLayer tail head c f sink k.val ∧
    residualTail tail head a ∉ residualLayer tail head c f sink k.val ∧
    residualTail tail head a ∈ residualLayer tail head c f sink (k.val + 1)

private def residualLayerCount {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (sink : V) : ℕ :=
  ∑ k ∈ range (Fintype.card V + 1), (residualLayer tail head c f sink k).card

private def residualFlowBudget {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V) (c f : E → ℚ) (sink : V) : ℕ :=
  (Fintype.card (E × Bool) + 1) * residualLayerCount tail head c f sink +
    (advancingResidualArcs tail head c f sink).card

private def residualFlowFuel (n m : ℕ) : ℕ := (2 * m + 1) * ((n + 1) * n) + 2 * m

private theorem residual_flow_budget_bound {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V) (c f : E → ℚ) (sink : V) :
    residualFlowBudget tail head c f sink ≤ residualFlowFuel (Fintype.card V) (Fintype.card E) := by
  have hlayers : residualLayerCount tail head c f sink ≤ (Fintype.card V + 1) * Fintype.card V := by
    calc
      residualLayerCount tail head c f sink ≤
          ∑ _ ∈ range (Fintype.card V + 1), Fintype.card V := sum_le_sum (fun _ _ => card_le_univ _)
      _ = _ := by simp
  have hArcs := card_le_univ (advancingResidualArcs tail head c f sink)
  have h := Nat.add_le_add (Nat.mul_le_mul_left (Fintype.card (E × Bool) + 1) hlayers) hArcs
  simpa [residualFlowBudget, residualFlowFuel, Fintype.card_prod, Nat.mul_comm (Fintype.card E) 2] using h

private theorem advancing_arcs_shrink_with_fixed_layers {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V) (c f g : E → ℚ) (sink : V)
    (hsame : ∀ k ≤ Fintype.card V, residualLayer tail head c g sink k = residualLayer tail head c f sink k)
    (hnew : ∀ a, 0 < residualCapacity c g a → ¬ 0 < residualCapacity c f a →
      ∀ k, residualHead tail head a ∈ residualLayer tail head c f sink k →
        residualTail tail head a ∈ residualLayer tail head c f sink k) :
    advancingResidualArcs tail head c g sink ⊆ advancingResidualArcs tail head c f sink := by
  intro a ha
  obtain ⟨hpos, k, hhead, hnot, htail⟩ := (mem_filter.mp ha).2
  rw [hsame _ k.isLt.le] at hhead hnot
  rw [hsame _ (Nat.succ_le_of_lt k.isLt)] at htail
  have hp : 0 < residualCapacity c f a := by
    by_contra hn
    exact hnot (hnew a hpos hn k.val hhead)
  exact mem_filter.mpr ⟨mem_univ _, hp, k, hhead, hnot, htail⟩

/-- A successful step either makes a backward layer strictly smaller or
removes an advancing arc while keeping all layers fixed. -/
private theorem residual_flow_step_decreases_budget {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (c f : E → ℚ) (arcs : List (E × Bool)) (hall : ∀ a, a ∈ arcs)
    (source sink : V) (hne : source ≠ sink) (hf : FeasibleArcFlow tail head c f source sink)
    (hsource : source ∈ leastResidualShore tail head c f sink) :
    ∃ P d g, residualFlowStep tail head c f arcs source sink = some (P, d, g) ∧
      FeasibleArcFlow tail head c g source sink ∧
      residualFlowBudget tail head c g sink < residualFlowBudget tail head c f sink := by
  classical
  obtain ⟨P, d, g, hstep, hd, _, hP, hsat, hshort, hupdate, hfg, _⟩ :=
    residual_flow_step_augments tail head c f arcs hall source sink hne hf hsource
  obtain ⟨Q, _, _, hlenQ, _, _, e, he, hQ⟩ :=
    find_residual_walk_spec tail head c f arcs hall sink (Fintype.card V) source hsource
  have hlen := (hshort Q e he hQ).trans hlenQ
  have hdesc := shortest_residual_arcs_descend tail head c f arcs hall d hd source sink P hP hshort
  have hnew := new_residual_arc_stays_in_layer tail head c f g sink d hd P hupdate hdesc
  have hlayer := residual_layers_shrink tail head c f g sink hnew
  refine ⟨P, d, g, hstep, hfg, ?_⟩
  by_cases hsame : ∀ k ≤ Fintype.card V, residualLayer tail head c g sink k = residualLayer tail head c f sink k
  · have hcount : residualLayerCount tail head c g sink = residualLayerCount tail head c f sink := by
      apply sum_congr rfl
      intro k hk
      rw [hsame k (Nat.le_of_lt_succ (mem_range.mp hk))]
    obtain ⟨a, haP, had, haz⟩ := hsat
    obtain ⟨k, hk, ht, hh, htn, _⟩ := hdesc a haP
    have haOld : a ∈ advancingResidualArcs tail head c f sink :=
      mem_filter.mpr ⟨mem_univ _, had.symm ▸ hd, ⟨k, hk.trans_le hlen⟩, hh, htn k (by omega), ht⟩
    have haNew : a ∉ advancingResidualArcs tail head c g sink := by
      intro h
      have hpos := (mem_filter.mp h).2.1
      rw [haz] at hpos
      exact (lt_irrefl _) hpos
    have hproper : advancingResidualArcs tail head c g sink ⊂ advancingResidualArcs tail head c f sink :=
      Finset.ssubset_iff_subset_ne.mpr ⟨advancing_arcs_shrink_with_fixed_layers tail head c f g sink hsame hnew,
        fun h => haNew (h.symm ▸ haOld)⟩
    unfold residualFlowBudget
    rw [hcount]
    exact Nat.add_lt_add_left (card_lt_card hproper) _
  · push Not at hsame
    obtain ⟨k, hk, hne⟩ := hsame
    have hcount : residualLayerCount tail head c g sink < residualLayerCount tail head c f sink := by
      apply sum_lt_sum (fun i _ => card_le_card (hlayer i))
      exact ⟨k, mem_range.mpr (Nat.lt_succ_of_le hk),
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hlayer k, hne⟩)⟩
    have hArcs := card_le_univ (advancingResidualArcs tail head c g sink)
    have hCountMul := Nat.mul_le_mul_left (Fintype.card (E × Bool) + 1) (Nat.succ_le_of_lt hcount)
    rw [Nat.mul_succ] at hCountMul
    unfold residualFlowBudget
    omega

private def runResidualFlows {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (c : E → ℚ) (arcs : List (E × Bool)) (source sink : V) :
    ℕ → (E → ℚ) → (E → ℚ)
  | 0, f => f
  | n + 1, f =>
    match residualFlowStep tail head c f arcs source sink with
    | none => f
    | some (_, _, g) => runResidualFlows tail head c arcs source sink n g

private theorem run_residual_flows_correct {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (c : E → ℚ) (arcs : List (E × Bool)) (hall : ∀ a, a ∈ arcs)
    (source sink : V) (hne : source ≠ sink) (fuel : ℕ) (f : E → ℚ)
    (hf : FeasibleArcFlow tail head c f source sink)
    (hbound : residualFlowBudget tail head c f sink ≤ fuel) :
    let g := runResidualFlows tail head c arcs source sink fuel f
    FeasibleArcFlow tail head c g source sink ∧ source ∉ leastResidualShore tail head c g sink := by
  induction fuel generalizing f with
  | zero =>
    refine ⟨hf, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, hdec⟩ :=
      residual_flow_step_decreases_budget tail head c f arcs hall source sink hne hf h
    omega
  | succ fuel ih =>
    by_cases h : source ∈ leastResidualShore tail head c f sink
    · obtain ⟨P, d, g, hstep, hg, hdec⟩ :=
        residual_flow_step_decreases_budget tail head c f arcs hall source sink hne hf h
      simp only [runResidualFlows, hstep]
      exact ih g hg (by omega)
    · have hstep : residualFlowStep tail head c f arcs source sink = none := by
        rw [residualFlowStep, ite_eq_right h]
      simp only [runResidualFlows, hstep]
      exact ⟨hf, h⟩

/-- Run shortest augmentations with a polynomial bound on the number of
successful steps. The count depends only on the vertices and arc labels. -/
private def shortestAugmentingFlow {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (c : E → ℚ) (arcs : List (E × Bool)) (source sink : V) : E → ℚ :=
  runResidualFlows tail head c arcs source sink
    (residualFlowFuel (Fintype.card V) (Fintype.card E)) fun _ => 0

private theorem shortest_augmenting_flow_saturated {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (c : E → ℚ) (hc : ∀ a, 0 ≤ c a)
    (arcs : List (E × Bool)) (hall : ∀ a, a ∈ arcs) (source sink : V) (hne : source ≠ sink) :
    let f := shortestAugmentingFlow tail head c arcs source sink
    FeasibleArcFlow tail head c f source sink ∧ source ∉ leastResidualShore tail head c f sink := by
  have hzero : FeasibleArcFlow tail head c (fun _ => 0) source sink := by
    exact ⟨fun a => ⟨le_rfl, hc a⟩, fun v _ _ => by simp [flowDivergence]⟩
  exact run_residual_flows_correct tail head c arcs hall source sink hne _ _ hzero
    (residual_flow_budget_bound tail head c (fun _ => 0) sink)

private theorem flow_value_le_cut {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (s t : V)
    (hf : FeasibleArcFlow tail head c f s t) (U : Finset V) (htU : t ∈ U) (hsU : s ∉ U) :
    flowDivergence tail head f s ≤ directedCutValue tail head c U := by
  rw [← sub_nonneg, ← residual_cut_gap tail head c f s t hf U htU hsU]
  apply sum_nonneg
  intro a _
  split
  · exact residual_capacity_nonneg tail head c f s t hf a
  · exact le_rfl

private theorem shortest_augmenting_flow_optimal {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (c : E → ℚ) (hc : ∀ a, 0 ≤ c a)
    (arcs : List (E × Bool)) (hall : ∀ a, a ∈ arcs) (source sink : V) (hne : source ≠ sink) :
    let f := shortestAugmentingFlow tail head c arcs source sink
    FeasibleArcFlow tail head c f source sink ∧
      ∀ g, FeasibleArcFlow tail head c g source sink →
        flowDivergence tail head g source ≤ flowDivergence tail head f source := by
  intro f
  obtain ⟨hf, hsource⟩ := shortest_augmenting_flow_saturated tail head c hc arcs hall source sink hne
  obtain ⟨hsink, hsource, hcost, _⟩ := least_residual_shore_cut_certificate tail head c f source sink hf hsource
  refine ⟨hf, fun g hg => ?_⟩
  rw [← hcost]
  exact flow_value_le_cut tail head c g source sink hg _ hsink hsource

private theorem integral_at_scale_zero (D : ℕ) : integralAtScale D 0 :=
  ⟨0, by simp⟩

private theorem integral_at_scale_add {D : ℕ} {a b : ℚ}
    (ha : integralAtScale D a) (hb : integralAtScale D b) : integralAtScale D (a + b) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  exact ⟨u + v, by rw [Int.cast_add, hu, hv, mul_add]⟩

private theorem integral_at_scale_sub {D : ℕ} {a b : ℚ}
    (ha : integralAtScale D a) (hb : integralAtScale D b) : integralAtScale D (a - b) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  exact ⟨u - v, by rw [Int.cast_sub, hu, hv, mul_sub]⟩

private theorem residual_capacity_integral_at_scale {E : Type*}
    (D : ℕ) (c f : E → ℚ) (hc : ∀ e, integralAtScale D (c e))
    (hf : ∀ e, integralAtScale D (f e)) (a : E × Bool) :
    integralAtScale D (residualCapacity c f a) := by
  rcases a with ⟨e, b⟩
  cases b
  · exact integral_at_scale_sub (hc e) (hf e)
  · exact hf e

/-- Augmentations do not introduce denominators beyond a common scale for
the original capacities. The bottleneck is itself a residual capacity. -/
private theorem residual_augmentation_preserves_scale {E : Type*} [DecidableEq E]
    (D : ℕ) (c f g : E → ℚ) (hc : ∀ e, integralAtScale D (c e))
    (hf : ∀ e, integralAtScale D (f e)) (P : List (E × Bool)) (d : ℚ)
    (hcrit : ∃ a ∈ P, residualCapacity c f a = d)
    (hupdate : ∀ a, residualCapacity c g a =
      if a ∈ P then residualCapacity c f a - d
      else if reverseResidualArc a ∈ P then residualCapacity c f a + d
      else residualCapacity c f a) :
    ∀ e, integralAtScale D (g e) := by
  obtain ⟨a, _, ha⟩ := hcrit
  have hold := residual_capacity_integral_at_scale D c f hc hf
  have hd : integralAtScale D d := ha ▸ hold a
  intro e
  change integralAtScale D (residualCapacity c g (e, true))
  rw [hupdate]
  split
  · exact integral_at_scale_sub (hold _) hd
  · split
    · exact integral_at_scale_add (hold _) hd
    · exact hold _

private theorem run_residual_flows_preserves_scale {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (c : E → ℚ) (arcs : List (E × Bool)) (hall : ∀ a, a ∈ arcs)
    (source sink : V) (hne : source ≠ sink) (fuel D : ℕ)
    (hc : ∀ e, integralAtScale D (c e)) (f : E → ℚ)
    (hf : FeasibleArcFlow tail head c f source sink)
    (hGrid : ∀ e, integralAtScale D (f e)) :
    let g := runResidualFlows tail head c arcs source sink fuel f
    FeasibleArcFlow tail head c g source sink ∧ ∀ e, integralAtScale D (g e) := by
  induction fuel generalizing f with
  | zero => exact ⟨hf, hGrid⟩
  | succ fuel ih =>
    by_cases h : source ∈ leastResidualShore tail head c f sink
    · obtain ⟨P, d, g, hstep, _, _, _, ⟨a, ha, hcrit, _⟩, _, hupdate, hg, _⟩ :=
        residual_flow_step_augments tail head c f arcs hall source sink hne hf h
      simp only [runResidualFlows, hstep]
      exact ih g hg (residual_augmentation_preserves_scale D c f g hc hGrid P d ⟨a, ha, hcrit⟩ hupdate)
    · have hstep : residualFlowStep tail head c f arcs source sink = none := by
        rw [residualFlowStep, ite_eq_right h]
      simp only [runResidualFlows, hstep]
      exact ⟨hf, hGrid⟩

private def capacityScale {E : Type*} [Fintype E] (c : E → ℚ) : ℕ := ∏ e, (c e).den

private theorem capacity_integral_at_scale {E : Type*} [Fintype E] (c : E → ℚ) (e : E) :
    integralAtScale (capacityScale c) (c e) :=
  integral_at_scale_of_den_dvd _ _ (dvd_prod_of_mem (fun e => (c e).den) (mem_univ e))

private theorem word_length_on_capacity_scale {E : Type*} [Fintype E] (c : E → ℚ) (e : E) (q : ℚ)
    (hq : 0 ≤ q) (hle : q ≤ c e) (hGrid : integralAtScale (capacityScale c) q) :
    (ratWord q).length ≤ 6 * (∑ e, (ratWord (c e)).length) + 7 := by
  let D := capacityScale c
  let b := ∑ e, (c e).den.size
  let bits := ∑ e, (ratWord (c e)).length
  have hD : 0 < D := prod_pos (fun e _ => (c e).pos)
  have hDCast : (0 : ℚ) < D := Nat.cast_pos.mpr hD
  have hpow : D ≤ 2 ^ b := by
    change (∏ e, (c e).den) ≤ 2 ^ ∑ e, (c e).den.size
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod fun e _ => (Nat.lt_size_self _).le
  obtain ⟨z, hz⟩ := hGrid
  have hq' : q = (z : ℚ) / D := (eq_div_iff hDCast.ne').mpr (by rw [hz, mul_comm])
  obtain ⟨hden, hnum⟩ := reduced_fraction_size q z D hD hq'
  have hpos : 0 ≤ c e := hq.trans hle
  have hn : 0 ≤ (c e).num := Rat.num_nonneg.mpr hpos
  have hcap : c e ≤ ((c e).num.natAbs : ℚ) := by
    calc
      c e = ((c e).num : ℚ) / (c e).den := (Rat.num_div_den _).symm
      _ ≤ ((c e).num : ℚ) := div_le_self (by exact_mod_cast hn) (by exact_mod_cast (c e).pos)
      _ = _ := by
        simpa only [Int.cast_natCast] using congrArg (fun q : ℤ => (q : ℚ)) (Int.natAbs_of_nonneg hn).symm
  have hzpos : 0 ≤ z := by
    have h : (0 : ℚ) ≤ z := hz.symm ▸ mul_nonneg hDCast.le hq
    exact_mod_cast h
  have hmag : z.natAbs ≤ D * (c e).num.natAbs := by
    have h : (z : ℚ) ≤ (D : ℚ) * ((c e).num.natAbs : ℚ) := by
      rw [hz]
      exact mul_le_mul_of_nonneg_left (hle.trans hcap) hDCast.le
    have h' : z ≤ ((D * (c e).num.natAbs : ℕ) : ℤ) := by
      apply (Int.cast_le (R := ℚ)).mp
      simpa only [Int.cast_natCast, Int.cast_mul, Nat.cast_mul] using h
    omega
  have hdenSize := Nat.size_le_size (hden.trans hpow)
  rw [Nat.size_pow] at hdenSize
  have hnPow : q.num.natAbs ≤ 2 ^ (b + (c e).num.natAbs.size) := by
    rw [pow_add]
    exact (hnum.trans hmag).trans (Nat.mul_le_mul hpow (Nat.lt_size_self _).le)
  have hnumSize := Nat.size_le_size hnPow
  rw [Nat.size_pow] at hnumSize
  have hbitsDen : b ≤ bits :=
    sum_le_sum (fun i _ => by rw [rat_word_length]; omega)
  have hbitsNum : (c e).num.natAbs.size ≤ bits := by
    have hWord : (ratWord (c e)).length ≤ bits :=
      single_le_sum (f := fun i : E => (ratWord (c i)).length) (fun _ _ => Nat.zero_le _) (mem_univ e)
    rw [rat_word_length] at hWord
    omega
  rw [rat_word_length]
  change _ ≤ 6 * bits + 7
  omega

/-- The flow and every residual capacity stay within a linear bit bound
in the capacity words, at every prefix of the bounded loop. -/
private theorem residual_flow_prefix_word_bound {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V) (c : E → ℚ) (hc : ∀ e, 0 ≤ c e)
    (arcs : List (E × Bool)) (hall : ∀ a, a ∈ arcs) (source sink : V) (hne : source ≠ sink)
    (fuel : ℕ) :
    let f := runResidualFlows tail head c arcs source sink fuel (fun _ => 0)
    let bound := 6 * (∑ e, (ratWord (c e)).length) + 7
    (∀ e, (ratWord (f e)).length ≤ bound) ∧
      ∀ a, (ratWord (residualCapacity c f a)).length ≤ bound := by
  intro f bound
  have hzero : FeasibleArcFlow tail head c (fun _ => 0) source sink :=
    ⟨fun e => ⟨le_rfl, hc e⟩, fun v _ _ => by simp [flowDivergence]⟩
  obtain ⟨hf, hGrid⟩ := run_residual_flows_preserves_scale tail head c arcs hall source sink hne fuel
    (capacityScale c) (capacity_integral_at_scale c) (fun _ => 0) hzero (fun _ => integral_at_scale_zero _)
  refine ⟨fun e => word_length_on_capacity_scale c e _ (hf.1 e).1 (hf.1 e).2 (hGrid e), fun a => ?_⟩
  have hnon := residual_capacity_nonneg tail head c f source sink hf a
  have hle : residualCapacity c f a ≤ c a.1 := by
    obtain ⟨e, b⟩ := a
    cases b
    · exact sub_le_self _ (hf.1 e).1
    · exact (hf.1 e).2
  exact word_length_on_capacity_scale c a.1 _ hnon hle
    (residual_capacity_integral_at_scale _ c f (capacity_integral_at_scale c) hGrid a)

end BoundedWeights.ExactLP
