module

public import Solution.Frontier.SegmentRouteSoundness
public import Solution.Frontier.BypassCover
import Mathlib.Tactic

/-! Turn a comparison partition and bypass assignment into an enabled
route. Consecutive runs of a bypass are paid once. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.SegmentRoutes

variable (a : SegmentRoutes)

@[expose] def changeCost (before : a.Memory) : List a.Memory → ℚ
  | [] => 0
  | e :: l => (if before = e then 0 else 2500 * a.label e) + changeCost e l

private lemma walk_prefix (N : RouteNetwork) {A : Finset (Fin N.m)} {u v w : Fin N.n}
    {l r : List (Fin N.m)} (h : N.Walk A u v l) (g : N.Walk A v w r) :
    N.Walk A u w (l ++ r) := by
  induction g with
  | nil => simpa only [List.append_nil] using h
  | snoc i _ ht hi ih =>
    rw [← List.append_assoc]
    exact .snoc i ih ht hi

private lemma singleton_step (j : a.Job) :
    a.network.Walk {a.code (.inl j)} (a.node (a.start j.1) j.2.1) (a.node (a.finish j.1) j.2.2)
      [a.code (.inl j)] := by
  have ht : a.network.tail (a.code (.inl j)) = a.node (a.start j.1) j.2.1 := by
    change a.rawTail (a.code.symm (a.code (.inl j))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hh : a.network.head (a.code (.inl j)) = a.node (a.finish j.1) j.2.2 := by
    change a.rawHead (a.code.symm (a.code (.inl j))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [← hh]
  exact RouteNetwork.Walk.snoc (a := a.network) (a.code (.inl j)) (.nil _) ht (mem_singleton_self _)

private lemma terminal_step (e : a.Memory) :
    a.network.Walk {a.code (.inr (.inl e))} (a.node (Fin.last a.width) e) a.sink [a.code (.inr (.inl e))] := by
  have ht : a.network.tail (a.code (.inr (.inl e))) = a.node (Fin.last a.width) e := by
    change a.rawTail (a.code.symm (a.code (.inr (.inl e)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hh : a.network.head (a.code (.inr (.inl e))) = a.sink := by
    change a.rawHead (a.code.symm (a.code (.inr (.inl e)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [← hh]
  exact RouteNetwork.Walk.snoc (a := a.network) (a.code (.inr (.inl e))) (.nil _) ht (mem_singleton_self _)

private lemma append_step_price (j : a.Job) (L : List a.Transition) :
    ((a.code (.inl j) :: L).map a.network.spend).sum =
      a.stepCharge j + (L.map a.network.spend).sum := by
  rw [List.map_cons,List.sum_cons]
  congr 1
  change a.rawPrice (a.code.symm (a.code (.inl j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private lemma segment_stop {lo hi : a.StopId → ℕ} {p q : ℕ}
    (h : SegmentWalk lo hi p q []) : p = q := by
  cases h
  rfl

private lemma segment_next {lo hi : a.StopId → ℕ} {p q : ℕ} {i : a.StopId} {l : List a.StopId}
    (h : SegmentWalk lo hi p q (i::l)) : lo i = p ∧ p < hi i ∧ SegmentWalk lo hi (hi i) q l := by
  cases h with
  | cons _ hp hlt hRest => exact ⟨hp,hlt,hRest⟩

private theorem plan (l : List a.StopId) {p : a.LeafPos}
    (hWalk : SegmentWalk (fun i => (a.start i).val) (fun i => (a.finish i).val) p.val a.width l)
    (hAllow : ∀ i ∈ l, a.available i = true)
    (assigned : List (a.StopId × a.Memory)) (hCover : assigned.map Prod.fst = l.filter a.demand)
    (hWorks : ∀ x ∈ assigned, a.works x.1 x.2 = true)
    (prev : a.Memory) :
    ∃ (e : a.Memory) (L : List a.Transition), a.network.Walk L.toFinset (a.node p prev) (a.node (Fin.last a.width) e) L ∧
      (∀ j ∈ L, a.network.enabled j = true ∧ j ≠ a.fallback) ∧
      (L.map a.network.spend).sum = (l.map a.base).sum + a.changeCost prev (assigned.map Prod.snd) := by
  induction l generalizing p assigned prev with
  | nil =>
    have hp : p = Fin.last a.width := Fin.ext (a.segment_stop hWalk)
    have hA : assigned = [] := List.map_eq_nil_iff.mp (by simpa only [List.filter_nil] using hCover)
    subst p assigned
    exact ⟨prev,[],.nil _,by simp,by simp [changeCost]⟩
  | cons i l ih =>
    obtain ⟨hStart,hStep,hRest⟩ := a.segment_next hWalk
    have hSt : a.start i = p := Fin.ext hStart
    have hAllow' (j : a.StopId) (hj : j ∈ l) : a.available j = true := hAllow _ (List.mem_cons_of_mem _ hj)
    let extend (e : a.Memory) (L : List a.Transition) : List a.Transition := a.code (.inl (i,prev,e)) :: L
    have hExtend (e z : a.Memory) (L : List a.Transition)
        (hL : a.network.Walk L.toFinset (a.node (a.finish i) e) (a.node (Fin.last a.width) z) L)
        (hs : a.stepEnabled (i,prev,e) = true) (hOn : ∀ j ∈ L, a.network.enabled j = true ∧ j ≠ a.fallback) :
        a.network.Walk (extend e L).toFinset (a.node p prev) (a.node (Fin.last a.width) z) (extend e L) ∧
          (∀ j ∈ extend e L, a.network.enabled j = true ∧ j ≠ a.fallback) := by
      let j : a.Job := (i,prev,e)
      have hFirst := a.singleton_step j
      have hMono₁ : {a.code (.inl j)} ⊆ (extend e L).toFinset := by simp [extend,j]
      have hMono₂ : L.toFinset ⊆ (extend e L).toFinset := by simp [extend]
      have hWalk' := walk_prefix a.network (hFirst.mono a.network hMono₁) (hL.mono a.network hMono₂)
      change a.network.Walk _ (a.node (a.start i) prev) _ ([a.code (.inl j)] ++ L) at hWalk'
      rw [hSt] at hWalk'
      refine ⟨hWalk',?_⟩
      intro s hs'
      rcases List.mem_cons.mp hs' with hEq | hIn
      · subst s
        refine ⟨?_,fun h => ?_⟩
        · change a.rawEnabled (a.code.symm (a.code (.inl j))) = true
          rw [Equiv.symm_apply_apply]
          exact hs
        · have hEq := a.code.injective h
          cases hEq
      · exact hOn s hIn
    by_cases hDemand : a.demand i = true
    · cases assigned with
      | nil => simp [hDemand] at hCover
      | cons h t =>
        simp only [List.map_cons,List.filter_cons,hDemand,ite_true,List.cons.injEq] at hCover
        have hEq : h = (i,h.2) := Prod.ext hCover.1 rfl
        obtain ⟨z,L,hL,hOn,hCost⟩ := ih hRest hAllow' t hCover.2
          (fun v hv => hWorks v (List.mem_cons_of_mem _ hv)) h.2
        have hStepOK : a.stepEnabled (i,prev,h.2) = true := by
          have hh := hWorks h List.mem_cons_self
          rw [hEq] at hh
          simp [stepEnabled,hAllow i List.mem_cons_self,hDemand,hh]
        obtain ⟨hRoute,hEnd⟩ := hExtend h.2 z L hL hStepOK hOn
        refine ⟨z,extend h.2 L,hRoute,hEnd,?_⟩
        dsimp only [extend]
        rw [a.append_step_price,hCost]
        simp only [List.map_cons,List.sum_cons,stepCharge,increment,changeCost]
        ring
    · have hFalse : a.demand i = false := Bool.eq_false_of_not_eq_true hDemand
      have hC : assigned.map Prod.fst = l.filter a.demand := by simpa only [List.filter_cons,hFalse,Bool.false_eq_true,ite_false] using hCover
      obtain ⟨z,L,hL,hOn,hCost⟩ := ih hRest hAllow' assigned hC hWorks prev
      have hStepOK : a.stepEnabled (i,prev,prev) = true := by
        simp [stepEnabled,hAllow i List.mem_cons_self,hFalse]
      obtain ⟨hRoute,hEnd⟩ := hExtend prev z L hL hStepOK hOn
      refine ⟨z,extend prev L,hRoute,hEnd,?_⟩
      dsimp only [extend]
      rw [a.append_step_price,hCost]
      simp only [stepCharge,increment,ite_true,add_zero,List.map_cons,List.sum_cons,add_assoc]

theorem comparison_route (l : List a.StopId)
    (hWalk : SegmentWalk (fun i => (a.start i).val) (fun i => (a.finish i).val) 0 a.width l)
    (hAllow : ∀ i ∈ l, a.available i = true)
    (assigned : List (a.StopId × a.Memory)) (hCover : assigned.map Prod.fst = l.filter a.demand)
    (hWorks : ∀ x ∈ assigned, a.works x.1 x.2 = true) :
    ∃ U L, a.fallback ∉ U ∧ a.network.Walk U a.source a.sink L ∧ (∀ j ∈ U, a.network.enabled j = true) ∧
      (∑ j ∈ U,a.network.spend j) ≤ (l.map a.base).sum + a.changeCost (Fin.last a.labels) (assigned.map Prod.snd) := by
  obtain ⟨e,R,hR,hOn,hCost⟩ := a.plan l (p := 0) hWalk hAllow assigned hCover hWorks (Fin.last a.labels)
  let t := a.code (.inr (.inl e))
  let L := R ++ [t]
  have hMo : R.toFinset ⊆ L.toFinset := by rw [show L = R ++ [t] from rfl,List.toFinset_append]; exact subset_union_left
  have hMo' : {t} ⊆ L.toFinset := by simp [L,List.toFinset_append]
  have ht : t ≠ a.fallback := by
    intro h
    have he := a.code.injective h
    cases he
  have hF : a.fallback ∉ L.toFinset := by
    rw [List.mem_toFinset,List.mem_append]
    exact fun h => h.elim (fun h => (hOn _ h).2 rfl) (fun h => ht (List.mem_singleton.mp h).symm)
  refine ⟨L.toFinset,L,hF,walk_prefix a.network (hR.mono a.network hMo) ((a.terminal_step e).mono a.network hMo'),?_,?_⟩
  · intro j hj
    rcases List.mem_append.mp (List.mem_toFinset.mp hj) with h | h
    · exact (hOn _ h).1
    · rw [List.mem_singleton.mp h]
      change a.rawEnabled (a.code.symm (a.code (.inr (.inl e)))) = true
      rw [Equiv.symm_apply_apply]
      rfl
  · have hPrice : a.network.spend t = 0 := by
      change a.rawPrice (a.code.symm (a.code (.inr (.inl e)))) = 0
      rw [Equiv.symm_apply_apply]
      rfl
    change (a.rawPrice ∘ a.code.symm) t = 0 at hPrice
    have hL : (L.map a.network.spend).sum =
        (l.map a.base).sum + a.changeCost (Fin.last a.labels) (assigned.map Prod.snd) := by
      simp only [L,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,hCost,hPrice,add_zero]
    rw [← hL]
    generalize L = xs
    induction xs with
    | nil => simp
    | cons j xs ih =>
      rw [List.toFinset_cons,List.map_cons,List.sum_cons]
      by_cases hm : j ∈ xs.toFinset
      · rw [insert_eq_of_mem hm]
        exact ih.trans (le_add_of_nonneg_left (a.network.nonneg j))
      · rw [sum_insert hm]
        exact add_le_add (le_refl _) ih

end WeightedECSS.Frontier.SegmentRoutes
