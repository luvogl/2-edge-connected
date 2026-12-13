module

public import Solution.Frontier.SegmentRoutes
import Mathlib.Tactic

/-! Recover the ordered stops and their installed bypasses from a
successful route. The stored transition mask suffices for both outputs. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.SegmentRoutes

variable (a : SegmentRoutes)

inductive Visits : a.LeafPos → a.Memory → List a.Job → Prop
  | start : Visits 0 (Fin.last a.labels) []
  | next {p : a.LeafPos} {e : a.Memory} {l : List a.Job} (before : Visits p e l)
      (j : a.Job) (hp : a.start j.1 = p) (he : j.2.1 = e) (hOn : a.stepEnabled j = true) :
      Visits (a.finish j.1) j.2.2 (l ++ [j])

@[expose] def jobOf (i : a.Transition) : Option a.Job :=
  match a.code.symm i with
  | .inl j => some j
  | .inr _ => none

@[expose] def chosenJobs (U : Finset a.Transition) : Finset a.Job :=
  univ.filter (fun j => a.code (.inl j) ∈ U)

@[expose] def visited (U : Finset a.Transition) : Finset a.StopId := (a.chosenJobs U).image Prod.fst

@[expose] def changes (l : List a.Job) : List a.Memory :=
  (l.filter (fun j => decide (j.2.1 ≠ j.2.2))).map (fun j => j.2.2)

@[expose] def installed (U : Finset a.Transition) : Finset a.Memory :=
  ((a.chosenJobs U).filter (fun j => j.2.1 ≠ j.2.2)).image (fun j => j.2.2)

theorem decode_walk {U : Finset a.Transition} {t : a.Node} {l : List a.Transition}
    (h : a.network.Walk U a.source t l) (hEnabled : ∀ i ∈ U, a.network.enabled i = true)
    (hNo : a.fallback ∉ U) :
    (∃ p e, t = a.node p e ∧ a.Visits p e (l.filterMap a.jobOf)) ∨
      (t = a.sink ∧ ∃ e, a.Visits (Fin.last a.width) e (l.filterMap a.jobOf)) := by
  let P (v : a.Node) (xs : List a.Transition) : Prop :=
    (∃ p e, v = a.node p e ∧ a.Visits p e (xs.filterMap a.jobOf)) ∨
      (v = a.sink ∧ ∃ e, a.Visits (Fin.last a.width) e (xs.filterMap a.jobOf))
  refine @RouteNetwork.Walk.rec a.network U a.source (fun v xs _ => P v xs) ?_ ?_ t l h
  · exact Or.inl ⟨0,Fin.last a.labels,rfl,.start⟩
  · intro v l i prev ht hi ih
    dsimp only [P] at ih ⊢
    rw [List.filterMap_append]
    rcases hType : a.code.symm i with j | (e | d)
    · have hTail : a.network.tail i = a.node (a.start j.1) j.2.1 := by
        change a.rawTail (a.code.symm i) = _
        rw [hType]
        rfl
      have hHead : a.network.head i = a.node (a.finish j.1) j.2.2 := by
        change a.rawHead (a.code.symm i) = _
        rw [hType]
        rfl
      have hOn := hEnabled i hi
      change a.rawEnabled (a.code.symm i) = true at hOn
      rw [hType] at hOn
      have hList : [i].filterMap a.jobOf = [j] := by simp [jobOf,hType]
      rcases ih with ⟨p,e,hNode,hSeq⟩ | ⟨hSink,_⟩
      · have heq : (a.start j.1,j.2.1) = (p,e) := a.node_injective (hTail.symm.trans (ht.trans hNode))
        change (a.rawHead ∘ a.code.symm) i = _ at hHead
        rw [hHead,hList]
        exact Or.inl ⟨_,_,rfl,.next hSeq j (congrArg Prod.fst heq) (congrArg Prod.snd heq) hOn⟩
      · exact (a.node_ne_sink _ _ (hTail.symm.trans (ht.trans hSink))).elim
    · have hTail : a.network.tail i = a.node (Fin.last a.width) e := by
        change a.rawTail (a.code.symm i) = _
        rw [hType]
        rfl
      have hHead : a.network.head i = a.sink := by
        change a.rawHead (a.code.symm i) = _
        rw [hType]
        rfl
      have hList : [i].filterMap a.jobOf = [] := by simp [jobOf,hType]
      rcases ih with ⟨p,e',hNode,hSeq⟩ | ⟨hSink,_⟩
      · have heq : (Fin.last a.width,e) = (p,e') := a.node_injective (hTail.symm.trans (ht.trans hNode))
        cases heq
        change (a.rawHead ∘ a.code.symm) i = _ at hHead
        rw [hHead,hList,List.append_nil]
        exact Or.inr ⟨rfl,e,hSeq⟩
      · exact (a.node_ne_sink _ _ (hTail.symm.trans (ht.trans hSink))).elim
    · have hCode : a.code (a.code.symm i) = i := a.code.apply_symm_apply i
      rw [hType,show d = 0 from Subsingleton.elim _ _] at hCode
      change a.fallback = i at hCode
      exact (hNo (hCode.symm ▸ hi)).elim

lemma jobs_eq {U : Finset a.Transition} {l : List a.Transition} (h : l.toFinset = U) :
    (l.filterMap a.jobOf).toFinset = a.chosenJobs U := by
  ext j
  simp only [chosenJobs,List.mem_toFinset,mem_filter,mem_univ,true_and,List.mem_filterMap,← h]
  refine ⟨?_,fun h => ?_⟩
  · rintro ⟨i,hi,hj⟩
    have hCode : a.code (a.code.symm i) = i := a.code.apply_symm_apply i
    rcases hType : a.code.symm i with k | k
    · have hk : k = j := by simpa only [jobOf,hType,Option.some.injEq] using hj
      rw [hType,hk] at hCode
      exact hCode.symm ▸ hi
    · simp [jobOf,hType] at hj
  · exact ⟨a.code (.inl j),h,by simp [jobOf]⟩

private lemma append_segment {lo hi : a.StopId → ℕ} {p q : ℕ} {l : List a.StopId}
    (h : SegmentWalk lo hi p q l) (i : a.StopId) (hLo : lo i = q) (hHi : q < hi i) :
    SegmentWalk lo hi p (hi i) (l ++ [i]) := by
  induction h with
  | nil => exact .cons i hLo hHi (.nil _)
  | cons j hA hB rest ih => exact .cons j hA hB (ih hLo hHi)

lemma Visits.segments {p : a.LeafPos} {e : a.Memory} {l : List a.Job} (h : a.Visits p e l) :
    SegmentWalk (fun i => (a.start i).val) (fun i => (a.finish i).val) 0 p.val (l.map Prod.fst) := by
  induction h with
  | start => exact .nil _
  | next before j hp he hOn ih =>
    have hAvail : a.available j.1 = true := (Bool.and_eq_true_iff.mp hOn).1
    rw [List.map_append,List.map_singleton]
    exact a.append_segment ih j.1 (congrArg Fin.val hp) (hp ▸ a.advances _ hAvail)

lemma Visits.legal {p : a.LeafPos} {e : a.Memory} {l : List a.Job} (h : a.Visits p e l)
    {j : a.Job} (hj : j ∈ l) : a.stepEnabled j = true := by
  induction h with
  | start => exact (List.not_mem_nil hj).elim
  | next h i hp he hOn ih =>
    rcases List.mem_append.mp hj with h | h
    · exact ih h
    · exact (List.mem_singleton.mp h).symm ▸ hOn

lemma Visits.remembers {p : a.LeafPos} {e : a.Memory} {l : List a.Job} (h : a.Visits p e l) :
    e = Fin.last a.labels ∨ e ∈ a.changes l := by
  induction h with
  | start => exact Or.inl rfl
  | next h j hp he hOn ih =>
    by_cases hEq : j.2.1 = j.2.2
    · have eq : j.2.2 = _ := hEq.symm.trans he
      simp only [changes,List.filter_append,List.map_append,List.mem_append]
      rw [eq]
      exact ih.elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact Or.inr (by simp [changes,hEq])

lemma Visits.bypass {p : a.LeafPos} {e : a.Memory} {l : List a.Job} (h : a.Visits p e l)
    {j : a.Job} (hj : j ∈ l) (hNeed : a.demand j.1 = true) :
    a.works j.1 j.2.2 = true ∧ j.2.2 ∈ a.changes l := by
  have hOn := h.legal a hj
  have hWorks : a.works j.1 j.2.2 = true := by
    have hh := (Bool.and_eq_true_iff.mp hOn).2
    simpa only [stepEnabled,hNeed,ite_true] using hh
  refine ⟨hWorks,?_⟩
  induction h with
  | start => exact (List.not_mem_nil hj).elim
  | next h i hp he hOn' ih =>
    rcases List.mem_append.mp hj with hi | hi
    · simp only [changes,List.filter_append,List.map_append,List.mem_append]
      exact Or.inl (ih hi)
    · obtain rfl := List.mem_singleton.mp hi
      by_cases hEq : j.2.1 = j.2.2
      · have eq : j.2.2 = _ := hEq.symm.trans he
        have hR := h.remembers a
        have hNot : j.2.2 ≠ Fin.last a.labels := fun hLast => by
          rw [hLast,a.no_empty] at hWorks
          contradiction
        have hMem := hR.resolve_left (fun hm => hNot (eq.trans hm))
        simp only [changes,List.filter_append,List.map_append,List.mem_append]
        exact Or.inl (eq.symm ▸ hMem)
      · simp [changes,hEq]

lemma changes_eq {U : Finset a.Transition} {l : List a.Transition} (h : l.toFinset = U) :
    (a.changes (l.filterMap a.jobOf)).toFinset = a.installed U := by
  simp only [changes,installed]
  rw [← a.jobs_eq h]
  ext e
  simp only [List.mem_toFinset,List.mem_map,List.mem_filter,mem_image,mem_filter,decide_eq_true_eq]

theorem successful_route {U : Finset a.Transition} (hNo : a.fallback ∉ U)
    (hWalk : ∃ l, a.network.Walk U a.source a.sink l ∧ l.toFinset = U)
    (hEnabled : ∀ i ∈ U, a.network.enabled i = true) :
    ∃ l : List a.StopId, SegmentWalk (fun i => (a.start i).val) (fun i => (a.finish i).val) 0 a.width l ∧
      l.toFinset = a.visited U ∧
      (∀ i ∈ l, a.available i = true) ∧ (∀ i ∈ l, a.demand i = true →
        ∃ e ∈ a.installed U, a.works i e = true) := by
  obtain ⟨L,hL,hU⟩ := hWalk
  rcases a.decode_walk hL hEnabled hNo with ⟨p,e,hn,h⟩ | ⟨_,e,h⟩
  · exact (a.node_ne_sink _ _ hn.symm).elim
  · refine ⟨(L.filterMap a.jobOf).map Prod.fst,h.segments a,?_,?_,?_⟩
    · ext i
      simp only [visited,← a.jobs_eq hU,List.mem_toFinset,List.mem_map,mem_image,Function.comp_apply]
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact (Bool.and_eq_true_iff.mp (h.legal a hj)).1
    · intro i hi hD
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      obtain ⟨hW,hI⟩ := h.bypass a hj hD
      exact ⟨j.2.2,a.changes_eq hU ▸ List.mem_toFinset.mpr hI,hW⟩

end WeightedECSS.Frontier.SegmentRoutes
