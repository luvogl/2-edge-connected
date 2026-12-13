module

public import Model
import Mathlib.Tactic

/-! Partition an ordered set of leaves by visiting consecutive nonempty
intervals. A path through interval endpoints and a covering frontier
provide equivalent descriptions. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier

structure SegmentCover (ι : Type) [DecidableEq ι] where
  width : ℕ
  stops : Finset ι
  start : ι → ℕ
  finish : ι → ℕ
  inside : ∀ i ∈ stops, start i < finish i ∧ finish i ≤ width
  covers : ∀ k < width, ∃ i ∈ stops, start i ≤ k ∧ k < finish i
  disjoint : ∀ i ∈ stops, ∀ j ∈ stops, i ≠ j → finish i ≤ start j ∨ finish j ≤ start i

variable {ι : Type} [DecidableEq ι]

inductive SegmentWalk (lo hi : ι → ℕ) : ℕ → ℕ → List ι → Prop
  | nil (n : ℕ) : SegmentWalk lo hi n n []
  | cons {a b : ℕ} (i : ι) (hlo : lo i = a) (hlt : a < hi i) {l : List ι}
    (rest : SegmentWalk lo hi (hi i) b l) : SegmentWalk lo hi a b (i :: l)

namespace SegmentWalk

variable {lo hi : ι → ℕ} {a b : ℕ} {l : List ι}

lemma forward (h : SegmentWalk lo hi a b l) : a ≤ b := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ ht _ ih => exact ht.le.trans ih

lemma contains (h : SegmentWalk lo hi a b l) {i : ι} (hiL : i ∈ l) : a ≤ lo i ∧ lo i < hi i ∧ hi i ≤ b := by
  induction h with
  | nil => exact (List.not_mem_nil hiL).elim
  | cons j hLo hLt rest ih =>
    rcases List.mem_cons.mp hiL with rfl | hI
    · exact ⟨hLo.ge,hLo ▸ hLt,rest.forward⟩
    · obtain ⟨h₁,h₂,h₃⟩ := ih hI
      exact ⟨hLt.le.trans h₁,h₂,h₃⟩

lemma indices_disjoint (h : SegmentWalk lo hi a b l) : l.Pairwise (fun i j => hi i ≤ lo j) := by
  induction h with
  | nil => exact .nil
  | cons j _ _ rest ih => exact List.pairwise_cons.mpr ⟨fun i hiL => (rest.contains hiL).1,ih⟩

lemma nodup (h : SegmentWalk lo hi a b l) : l.Nodup := by
  apply h.indices_disjoint.imp_of_mem
  intro i j hiL _ hLe hEq
  exact ((h.contains hiL).2.1.not_ge (hEq.symm ▸ hLe)).elim

lemma cover (h : SegmentWalk lo hi a b l) {k : ℕ} (ha : a ≤ k) (hb : k < b) : ∃ i ∈ l, lo i ≤ k ∧ k < hi i := by
  induction h with
  | nil => omega
  | cons j hlo hlt rest ih =>
    by_cases h : k < hi j
    · exact ⟨j,List.mem_cons_self,hlo.symm ▸ ha,h⟩
    · obtain ⟨i,hiL,hi⟩ := ih (le_of_not_gt h) hb
      exact ⟨i,List.mem_cons.mpr (Or.inr hiL),hi⟩

end SegmentWalk

namespace SegmentCover

variable (c : SegmentCover ι)

private lemma walk_from (x : ℕ) (hX : x ≤ c.width)
    (hPast : ∀ i ∈ c.stops, c.start i < x → c.finish i ≤ x) :
    ∃ l, SegmentWalk c.start c.finish x c.width l ∧ ∀ i ∈ l, i ∈ c.stops := by
  have solve (n : ℕ) : ∀ k, c.width - k = n → k ≤ c.width →
      (∀ i ∈ c.stops, c.start i < k → c.finish i ≤ k) →
      ∃ l, SegmentWalk c.start c.finish k c.width l ∧ ∀ i ∈ l, i ∈ c.stops := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k heq hk hPast
      by_cases hDone : k = c.width
      · subst k
        exact ⟨[],.nil _,by simp⟩
      · have hk' : k < c.width := lt_of_le_of_ne hk hDone
        obtain ⟨i,hi,hStart,hEnd⟩ := c.covers k hk'
        have hStart' : c.start i = k := le_antisymm hStart (le_of_not_gt (fun h => hEnd.not_ge (hPast i hi h)))
        have hNext (j : ι) (hj : j ∈ c.stops) (hb : c.start j < c.finish i) : c.finish j ≤ c.finish i := by
          by_cases hEq : j = i
          · rw [hEq]
          · exact ((c.disjoint j hj i hi hEq).resolve_right (fun h => hb.not_ge h)).trans (c.inside i hi).1.le
        obtain ⟨tail,ht,hMembers⟩ := ih (c.width - c.finish i) (by have := (c.inside i hi).2; omega)
          (c.finish i) rfl (c.inside i hi).2 hNext
        refine ⟨i::tail,.cons i hStart' hEnd ht,fun j hj => ?_⟩
        exact (List.mem_cons.mp hj).elim (fun h => h.symm ▸ hi) (hMembers j)
  exact solve (c.width-x) x rfl hX hPast

theorem to_walk : ∃ l, SegmentWalk c.start c.finish 0 c.width l ∧ l.toFinset = c.stops := by
  obtain ⟨l,hWalk,hM⟩ := c.walk_from 0 (Nat.zero_le _) (fun _ _ h => (Nat.not_lt_zero _ h).elim)
  refine ⟨l,hWalk,?_⟩
  ext i
  rw [List.mem_toFinset]
  refine ⟨hM i,fun hi => ?_⟩
  obtain ⟨hStart,hWidth⟩ := c.inside i hi
  obtain ⟨j,hj,hStart',hEnd⟩ := hWalk.cover (Nat.zero_le (c.start i)) (hStart.trans_le hWidth)
  by_cases h : j = i
  · rwa [← h]
  · exact ((c.disjoint i hi j (hM j hj) (Ne.symm h)).elim
      (fun hh => hStart.not_ge (hh.trans hStart')) (fun hh => hEnd.not_ge hh)).elim

end SegmentCover
end WeightedECSS.Frontier
