module

public import Solution.Flow.ResidualSearch
import all Solution.Flow.ResidualSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The shortest augmenting walk algorithm reaches a minimum cut in polynomially many augmentations.

Adapted from `forest-augmentation/Solution/Flow/Residual.lean` at revision `ff10561`.
-/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights.Flow

open Finset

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
@[expose] def residualFlowStep {V E : Type*} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (c f : E → ℚ) (arcs : List (E × Bool)) (source sink : V) :
    Option (List (E × Bool) × ℚ × (E → ℚ)) :=
  if source ∈ leastResidualShore tail head c f sink then
    (findResidualWalk tail head c f arcs sink (Fintype.card V) source).bind fun P =>
      (P.map (residualCapacity c f)).min?.map fun d => (P, d, fun e => f e + residualWalkDelta d P e)
  else none

theorem residual_flow_step_augments {V E : Type*}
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

@[expose] def residualLayer {V E : Type*} [Fintype E] [DecidableEq V]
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

@[expose] def residualFlowFuel (n m : ℕ) : ℕ := (2 * m + 1) * ((n + 1) * n) + 2 * m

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

@[expose] def runResidualFlows {V E : Type*}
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
@[expose] def shortestAugmentingFlow {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (c : E → ℚ) (arcs : List (E × Bool)) (source sink : V) : E → ℚ :=
  runResidualFlows tail head c arcs source sink
    (residualFlowFuel (Fintype.card V) (Fintype.card E)) fun _ => 0

theorem shortest_augmenting_flow_saturated {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (c : E → ℚ) (hc : ∀ a, 0 ≤ c a)
    (arcs : List (E × Bool)) (hall : ∀ a, a ∈ arcs) (source sink : V) (hne : source ≠ sink) :
    let f := shortestAugmentingFlow tail head c arcs source sink
    FeasibleArcFlow tail head c f source sink ∧ source ∉ leastResidualShore tail head c f sink := by
  have hzero : FeasibleArcFlow tail head c (fun _ => 0) source sink := by
    exact ⟨fun a => ⟨le_rfl, hc a⟩, fun v _ _ => by simp [flowDivergence]⟩
  exact run_residual_flows_correct tail head c arcs hall source sink hne _ _ hzero
    (residual_flow_budget_bound tail head c (fun _ => 0) sink)

theorem flow_value_le_cut {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (c f : E → ℚ) (s t : V)
    (hf : FeasibleArcFlow tail head c f s t) (U : Finset V) (htU : t ∈ U) (hsU : s ∉ U) :
    flowDivergence tail head f s ≤ directedCutValue tail head c U := by
  rw [← sub_nonneg, ← residual_cut_gap tail head c f s t hf U htU hsU]
  apply sum_nonneg
  intro a _
  split
  · exact residual_capacity_nonneg tail head c f s t hf a
  · exact le_rfl

theorem shortest_augmenting_flow_optimal {V E : Type*}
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

end BoundedWeights.Flow
