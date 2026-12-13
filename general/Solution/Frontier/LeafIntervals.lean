module

public import Solution.Frontier.LaminarLeafOrder
public import Solution.Frontier.IntervalCover
import Mathlib.Tactic

/-! Express the laminar blocks as intervals in the finite order of leaves.
A complete walk through interval endpoints gives a partition by its stops. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.LaminarLeafOrder

variable {α ι : Type} [DecidableEq α] [DecidableEq ι] [Fintype α] [Fintype ι] (A : LaminarLeafOrder α ι)

@[expose] def rankFin (v : α) : Fin (Fintype.card α) := ⟨A.rank v,A.rank_lt_card v⟩

lemma rankFin_bijective : Function.Bijective A.rankFin :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => A.rank_injective (congrArg Fin.val h),by simp⟩

lemma every_rank {k : ℕ} (h : k < Fintype.card α) : ∃ v, A.rank v = k := by
  obtain ⟨v,hv⟩ := A.rankFin_bijective.2 ⟨k,h⟩
  exact ⟨v,congrArg Fin.val hv⟩

@[expose] def rangeOf (i : ι) := (A.node i).image A.rank

@[expose] def start (i : ι) : ℕ :=
  if h : (A.rangeOf i).Nonempty then (A.rangeOf i).min' h else 0

@[expose] def finish (i : ι) : ℕ :=
  if h : (A.rangeOf i).Nonempty then (A.rangeOf i).max' h + 1 else 0

lemma interval_of_member {i : ι} {v : α} (hv : v ∈ A.node i) :
    A.start i ≤ A.rank v ∧ A.rank v < A.finish i := by
  have h := mem_image_of_mem A.rank hv
  have hn : (A.rangeOf i).Nonempty := ⟨A.rank v,h⟩
  rw [start,finish,dite_eq_left hn,dite_eq_left hn]
  exact ⟨min'_le _ _ h,Nat.lt_succ_of_le (le_max' _ _ h)⟩

lemma interval_bounds {i : ι} (hi : (A.node i).Nonempty) : A.start i < A.finish i ∧ A.finish i ≤ Fintype.card α := by
  obtain ⟨v,hv⟩ := hi
  have h := A.interval_of_member hv
  have hn : (A.rangeOf i).Nonempty := ⟨A.rank v,mem_image_of_mem _ hv⟩
  obtain ⟨w,_,hMax⟩ := mem_image.mp (max'_mem (A.rangeOf i) hn)
  have he : A.finish i = A.rank w+1 := by rw [finish,dite_eq_left hn,hMax]
  exact ⟨h.1.trans_lt h.2,he.symm ▸ Nat.succ_le_of_lt (A.rank_lt_card w)⟩

lemma membership_interval {i : ι} (hi : (A.node i).Nonempty) (v : α) :
    v ∈ A.node i ↔ A.start i ≤ A.rank v ∧ A.rank v < A.finish i := by
  refine ⟨A.interval_of_member,?_⟩
  intro h
  have hn : (A.rangeOf i).Nonempty := hi.image _
  obtain ⟨x,hx,hMin⟩ := mem_image.mp (min'_mem (A.rangeOf i) hn)
  obtain ⟨y,hy,hMax⟩ := mem_image.mp (max'_mem (A.rangeOf i) hn)
  have hLeft : A.start i = A.rank x := by rw [start,dite_eq_left hn,hMin]
  have hRight : A.finish i = A.rank y+1 := by rw [finish,dite_eq_left hn,hMax]
  have h₂ := h.2
  rw [hRight] at h₂
  exact A.interval i hx hy (hLeft ▸ h.1) (Nat.le_of_lt_succ h₂)

theorem disjoint_intervals {i j : ι} (hi : (A.node i).Nonempty) (hj : (A.node j).Nonempty)
    (h : Disjoint (A.node i) (A.node j)) : A.finish i ≤ A.start j ∨ A.finish j ≤ A.start i := by
  by_contra! hBad
  let k := max (A.start i) (A.start j)
  have hI : k < A.finish i := max_lt (A.interval_bounds hi).1 hBad.1
  have hJ : k < A.finish j := max_lt hBad.2 (A.interval_bounds hj).1
  obtain ⟨v,hv⟩ := A.every_rank (hI.trans_le (A.interval_bounds hi).2)
  have hVi : v ∈ A.node i := (A.membership_interval hi v).mpr ⟨hv.symm ▸ le_max_left _ _,hv.symm ▸ hI⟩
  have hVj : v ∈ A.node j := (A.membership_interval hj v).mpr ⟨hv.symm ▸ le_max_right _ _,hv.symm ▸ hJ⟩
  exact disjoint_left.mp h hVi hVj

@[reducible, expose] def segmentCover (I : Finset ι) (hNon : ∀ i ∈ I, (A.node i).Nonempty)
    (hCover : ∀ v, ∃ i ∈ I, v ∈ A.node i)
    (hDis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A.node i) (A.node j)) : SegmentCover ι := by
  refine ⟨Fintype.card α,I,A.start,A.finish,fun i hi => A.interval_bounds (hNon i hi),?_,?_⟩
  · intro k hk
    obtain ⟨v,hv⟩ := A.every_rank hk
    obtain ⟨i,hi,hvI⟩ := hCover v
    exact ⟨i,hi,hv ▸ A.interval_of_member hvI⟩
  · exact fun i hi j hj h => A.disjoint_intervals (hNon i hi) (hNon j hj) (hDis i hi j hj h)

theorem covered_by_walk {l : List ι} (hWalk : SegmentWalk A.start A.finish 0 (Fintype.card α) l)
    (hN : ∀ i ∈ l, (A.node i).Nonempty) :
    (∀ v, ∃ i ∈ l, v ∈ A.node i) ∧ l.Pairwise (fun i j => Disjoint (A.node i) (A.node j)) := by
  refine ⟨fun v => ?_,?_⟩
  · obtain ⟨i,hi,hR⟩ := hWalk.cover (Nat.zero_le (A.rank v)) (A.rank_lt_card v)
    exact ⟨i,hi,(A.membership_interval (hN i hi) v).mpr hR⟩
  · apply hWalk.indices_disjoint.imp_of_mem
    intro i j _ _ hSep
    apply disjoint_left.mpr
    intro v hi hj
    exact (A.interval_of_member hi).2.not_ge ((hSep.trans (A.interval_of_member hj).1))

end WeightedECSS.Frontier.LaminarLeafOrder
