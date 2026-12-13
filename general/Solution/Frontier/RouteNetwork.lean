module

public import Solution.Optimization.RootedPurchase
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! Reduce a cheapest source-to-target route to a rooted cut purchase.
Zero-price arcs from the target reach the remaining vertices. A second
purchase minimizes the number of transition labels inside the first
answer so its physical mask is the label set of a route. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier

structure RouteNetwork where
  n : ℕ
  m : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n
  source : Fin n
  target : Fin n
  enabled : Fin m → Bool
  spend : Fin m → ℚ
  nonneg : ∀ i, 0 ≤ spend i

namespace RouteNetwork

variable (a : RouteNetwork)

inductive Walk (A : Finset (Fin a.m)) : Fin a.n → Fin a.n → List (Fin a.m) → Prop
  | nil (s : Fin a.n) : Walk A s s []
  | snoc {s t : Fin a.n} {l : List (Fin a.m)} (i : Fin a.m)
    (h : Walk A s t l) (ht : a.tail i = t) (hi : i ∈ A) : Walk A s (a.head i) (l ++ [i])

lemma Walk.mono {A B : Finset (Fin a.m)} (hAB : A ⊆ B) {s t : Fin a.n} {l : List (Fin a.m)}
    (h : a.Walk A s t l) : a.Walk B s t l := by
  induction h with
  | nil => exact .nil _
  | snoc i _ ht hi ih => exact .snoc i ih ht (hAB hi)

lemma Walk.labels_subset {A : Finset (Fin a.m)} {s t : Fin a.n} {l : List (Fin a.m)}
    (h : a.Walk A s t l) : l.toFinset ⊆ A := by
  induction h with
  | nil => exact empty_subset _
  | snoc i _ _ hi ih => rw [List.toFinset_append]; simpa using union_subset ih (singleton_subset_iff.mpr hi)

lemma Walk.restrict_labels {A : Finset (Fin a.m)} {s t : Fin a.n} {l : List (Fin a.m)}
    (h : a.Walk A s t l) : a.Walk l.toFinset s t l := by
  induction h with
  | nil => exact .nil _
  | snoc i _ ht _ ih =>
    rw [List.toFinset_append]
    exact .snoc i (Walk.mono a subset_union_left ih) ht (mem_union_right _ (by simp))

lemma Walk.enters {A : Finset (Fin a.m)} {s t : Fin a.n} {l : List (Fin a.m)}
    (h : a.Walk A s t l) {S : Finset (Fin a.n)} (hs : s ∉ S) (ht : t ∈ S) :
    ∃ i ∈ A, a.tail i ∉ S ∧ a.head i ∈ S := by
  induction h with
  | nil => exact (hs ht).elim
  | @snoc u _ i _ he hi ih =>
    by_cases hu : u ∈ S
    · exact ih hu
    · exact ⟨i,hi,fun h => hu (he ▸ h),ht⟩

@[reducible, expose] def rooted (pay : Fin a.m → ℚ) (ok : Fin a.m → Bool) : RootedPurchaseNetwork where
  n := a.n
  m := a.m+a.n
  tail := Fin.addCases a.tail (fun _ => a.target)
  head := Fin.addCases a.head id
  root := a.source
  demand := 1
  enabled := Fin.addCases ok (fun _ => true)
  price := Fin.addCases pay (fun _ => 0)

@[expose] def support (p : Fin (a.m+a.n) → ℚ) : Finset (Fin a.m) :=
  univ.filter fun i => 0 < p (i.castAdd a.n)

@[expose] def lift (A : Finset (Fin a.m)) (j : Fin (a.m+a.n)) : ℚ :=
  Fin.addCases (fun i => if i ∈ A then 1 else 0) (fun _ => 1) j

lemma support_enabled {p : Fin (a.m+a.n) → ℚ} {pay : Fin a.m → ℚ} {ok : Fin a.m → Bool}
    (hp : (a.rooted pay ok).feasible p) {i : Fin a.m} (hi : i ∈ a.support p) : ok i = true := by
  have h := (hp.1 (i.castAdd a.n)).2
  have hPos := (mem_filter.mp hi).2
  change p (i.castAdd a.n) ≤ (if (Fin.addCases ok (fun _ => true) (i.castAdd a.n) : Bool) then 1 else 0) at h
  rw [Fin.addCases_left] at h
  cases he : ok i
  · simp [he] at h
    exact (hPos.not_ge h).elim
  · rfl

lemma support_has_walk {p : Fin (a.m+a.n) → ℚ} {pay : Fin a.m → ℚ} {ok : Fin a.m → Bool}
    (hp : (a.rooted pay ok).feasible p) : ∃ l, a.Walk (a.support p) a.source a.target l := by
  by_contra hn
  let S : Finset (Fin a.n) := univ.filter fun v => ¬ ∃ l, a.Walk (a.support p) a.source v l
  have ht : a.target ∈ S := mem_filter.mpr ⟨mem_univ _,hn⟩
  have hs : a.source ∉ S := fun h => (mem_filter.mp h).2 ⟨[],.nil _⟩
  let N := a.rooted pay ok
  have hcut := hp.2 S ⟨a.target,ht⟩ hs
  have hz : directedCutValue N.tail N.head p S = 0 := by
    unfold directedCutValue
    apply sum_eq_zero
    intro j _
    split
    · rename_i hEnter
      have hN := (hp.1 j).1
      refine le_antisymm ?_ hN
      by_contra! hPos
      refine Fin.addCases ?_ ?_ j hEnter hPos
      · intro i hEntry hPositive
        have hi : i ∈ a.support p := mem_filter.mpr ⟨mem_univ _,hPositive⟩
        have hsrc : a.tail i ∉ S := by
          have hTail := hEntry.1
          change (Fin.addCases a.tail (fun _ => a.target) (i.castAdd a.n)) ∉ S at hTail
          rwa [Fin.addCases_left] at hTail
        have hdst : a.head i ∈ S := by
          have hHead := hEntry.2
          change (Fin.addCases a.head id (i.castAdd a.n)) ∈ S at hHead
          rwa [Fin.addCases_left] at hHead
        have hW : ∃ l, a.Walk (a.support p) a.source (a.tail i) l := by
          by_contra h
          exact hsrc (mem_filter.mpr ⟨mem_univ _,h⟩)
        obtain ⟨l,hl⟩ := hW
        exact (mem_filter.mp hdst).2 ⟨l ++ [i],.snoc i hl rfl hi⟩
      · intro i hEntry _
        have hc := hEntry.1
        change Fin.addCases a.tail (fun _ => a.target) (i.natAdd a.m) ∉ S at hc
        rw [Fin.addCases_right] at hc
        exact hc ht
    · rfl
  change (1 : ℚ) ≤ directedCutValue N.tail N.head p S at hcut
  rw [hz] at hcut
  exact (by norm_num : ¬ (1 : ℚ) ≤ 0) hcut

lemma lift_feasible {A : Finset (Fin a.m)} {l : List (Fin a.m)} (h : a.Walk A a.source a.target l)
    (pay : Fin a.m → ℚ) {ok : Fin a.m → Bool} (hA : ∀ i ∈ A, ok i = true) :
    (a.rooted pay ok).feasible (a.lift A) := by
  let N := a.rooted pay ok
  refine ⟨fun i => ?_,fun S hS hs => ?_⟩
  · refine Fin.addCases ?_ ?_ i
    · intro j
      by_cases hm : j ∈ A
      · simp [rooted,lift,Fin.addCases_left,hm,hA]
      · simp only [rooted,lift,Fin.addCases_left,ite_eq_right hm,le_rfl,true_and]
        split <;> norm_num
    · intro j
      simp [rooted,lift,Fin.addCases_right]
  · change (1 : ℚ) ≤ directedCutValue N.tail N.head (a.lift A) S
    have hNon (j : Fin (a.m+a.n)) : 0 ≤ a.lift A j := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [lift,Fin.addCases_left,Fin.addCases_right,apply_ite]
    have hCoin (j : Fin (a.m+a.n)) (hTail : N.tail j ∉ S) (hHead : N.head j ∈ S) (hValue : a.lift A j = 1) :
        (1 : ℚ) ≤ directedCutValue N.tail N.head (a.lift A) S := by
      unfold directedCutValue
      have he := single_le_sum (s := (univ : Finset (Fin (a.m+a.n))))
        (f := fun i => if N.tail i ∉ S ∧ N.head i ∈ S then a.lift A i else 0)
        (fun i _ => by split <;> first | exact hNon i | exact le_refl _) (mem_univ j)
      rwa [ite_eq_left ⟨hTail,hHead⟩,hValue] at he
    by_cases ht : a.target ∈ S
    · obtain ⟨i,hi,hu,hv⟩ := Walk.enters a h hs ht
      exact hCoin (i.castAdd a.n) (by simpa [N,rooted,Fin.addCases_left] using hu)
        (by simpa [N,rooted,Fin.addCases_left] using hv) (by simp [lift,Fin.addCases_left,hi])
    · obtain ⟨i,hi⟩ := hS
      change Fin a.n at i
      refine hCoin (i.natAdd a.m) ?_ ?_ ?_
      · change Fin.addCases a.tail (fun _ => a.target) (i.natAdd a.m) ∉ S
        rwa [Fin.addCases_right]
      · change Fin.addCases a.head id (i.natAdd a.m) ∈ S
        rwa [Fin.addCases_right]
      · rw [lift,Fin.addCases_right]

lemma rooted_price (pay : Fin a.m → ℚ) (ok : Fin a.m → Bool) (p : Fin (a.m+a.n) → ℚ)
    (hBin : ∀ i, p i = 0 ∨ p i = 1) :
    (∑ i, (a.rooted pay ok).price i * p i) = ∑ i ∈ a.support p, pay i := by
  change (∑ i : Fin (a.m+a.n), Fin.addCases pay (fun _ => 0) i * p i) = _
  rw [Fin.sum_univ_add,RouteNetwork.support,sum_filter]
  have hR : (∑ i : Fin a.n, (a.rooted pay ok).price (i.natAdd a.m) * p (i.natAdd a.m)) = 0 := by
    apply sum_eq_zero
    intro i _
    change Fin.addCases pay (fun _ => (0 : ℚ)) (i.natAdd a.m) * p (i.natAdd a.m) = 0
    rw [Fin.addCases_right,zero_mul]
  rw [hR,add_zero]
  apply sum_congr rfl
  intro i _
  rcases hBin (i.castAdd a.n) with h | h <;>
    simp [rooted,Fin.addCases_left,support,h]

lemma lift_binary (A : Finset (Fin a.m)) (j : Fin (a.m+a.n)) : a.lift A j = 0 ∨ a.lift A j = 1 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · by_cases hi : i ∈ A <;> simp [lift,Fin.addCases_left,hi]
  · simp [lift,Fin.addCases_right]

lemma support_lift (A : Finset (Fin a.m)) : a.support (a.lift A) = A := by
  ext i
  by_cases hi : i ∈ A <;> simp [support,lift,Fin.addCases_left,hi]

lemma optimum_route {pay : Fin a.m → ℚ} {ok : Fin a.m → Bool} {p : Fin (a.m+a.n) → ℚ}
    (hp : (a.rooted pay ok).feasible p) (hBin : ∀ i, p i = 0 ∨ p i = 1)
    (hMin : ∀ z, (a.rooted pay ok).feasible z → (∑ i, (a.rooted pay ok).price i * p i) ≤
      ∑ i, (a.rooted pay ok).price i * z i) {A : Finset (Fin a.m)} {l : List (Fin a.m)}
    (h : a.Walk A a.source a.target l) (hA : ∀ i ∈ A, ok i = true) :
    (∑ i ∈ a.support p,pay i) ≤ ∑ i ∈ A,pay i := by
  have hm := hMin _ (a.lift_feasible h pay hA)
  rwa [a.rooted_price pay ok p hBin,a.rooted_price pay ok _ (a.lift_binary A),a.support_lift] at hm

end RouteNetwork
end WeightedECSS.Frontier
