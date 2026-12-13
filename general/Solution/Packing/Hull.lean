module

public import Solution.Packing.HeadCounts
import Solution.Flow.CutDecomposition
import Solution.Flow.RootedPair
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic

/-! The rooted cut mixture, restricted to arc sets of minimum cardinality,
gives the real packing polytope. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

@[expose] def packingRows (r : V G) (y : Arc G → ℝ) : Prop :=
  (∀ a, y a ∈ Set.Icc (0:ℝ) 1) ∧
  (∀ v, (∑ a ∈ G.heads v, y a) = if v = r then 0 else 2) ∧
  ∀ S : Shore G, S.Nonempty → (∑ a ∈ G.insideArcs S, y a) ≤ 2*((S.card : ℝ)-1)

theorem packing_rows_indicator {r : V G} {D : Arcs G} (hD : G.packing r D) :
    G.packingRows r (G.arcIndicator D) := by
  refine ⟨?_,?_,?_⟩
  · intro a
    unfold arcIndicator
    split <;> simp
  · intro v
    rw [G.sum_arcIndicator, G.packing_heads hD]
    split <;> norm_num
  · intro S hs
    have hc := G.twoForests_internal_card (G.packing_twoForests hD) S hs
    have hn : 1 ≤ S.card := card_pos.mpr hs
    rw [G.sum_arcIndicator, ← Nat.cast_one, ← Nat.cast_sub hn, ← Nat.cast_ofNat (R := ℝ),
      ← Nat.cast_mul]
    exact_mod_cast hc

theorem packing_rows_total {r : V G} {y : Arc G → ℝ} (hy : G.packingRows r y) :
    (∑ a, y a) = 2 * ((G.n - 1 : ℕ) : ℝ) := by
  rw [← G.sum_all_heads y]
  simp only [hy.2.1]
  rw [G.sum_except_root univ r (2 : ℝ), nsmul_eq_mul, card_erase_of_mem (mem_univ r), card_univ,
    Fintype.card_fin,mul_comm]

theorem packing_rows_cut {r : V G} {y : Arc G → ℝ} (hy : G.packingRows r y) (S : Shore G)
    (hs : S.Nonempty) (hr : r ∉ S) :
    2 ≤ directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) y S := by
  have he := G.sum_heads y S
  rw [G.headIn_sum_partition] at he
  simp only [hy.2.1] at he
  have hconst : (∑ v ∈ S, if v = r then (0 : ℝ) else 2) = 2 * (S.card : ℝ) := by
    calc
      _ = ∑ _ ∈ S, (2:ℝ) :=
        sum_congr rfl fun v hv => ite_eq_right (show v ≠ r from fun h => hr (h ▸ hv))
      _ = _ := by simp [mul_comm]
  rw [hconst] at he
  linarith only [he,hy.2.2 S hs]

theorem packing_of_entering_card {r : V G} {D : Arcs G}
    (hcut : ∀ S : Shore G, S.Nonempty → r ∉ S → 2 ≤ (enteringArcs G D S).card)
    (hsize : D.card ≤ 2 * (G.n-1)) : G.packing r D := by
  obtain ⟨A,B,hA,hB,hd,hsub⟩ := pack_two_rooted_arborescences G r D hcut
  have he : (A ∪ B).card = 2 * (G.n - 1) := by rw [card_union_of_disjoint hd,hA.1,hB.1,two_mul]
  exact ⟨A,B,hA,hB,hd,(eq_of_subset_of_card_le hsub (hsize.trans_eq he.symm)).symm⟩

private theorem cut_binary_point (r : V G) (z : Arc G → ℝ) (hz : ∀ a, z a = 0 ∨ z a = 1)
    (hcut : ∀ U : Shore G, U.Nonempty → r ∉ U →
      (2 : ℝ) ≤ directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) z U) :
    ∃ D : Arcs G, z = G.arcIndicator D ∧ 2 * (G.n-1) ≤ D.card ∧
      (∀ U : Shore G, U.Nonempty → r ∉ U → 2 ≤ (enteringArcs G D U).card) := by
  classical
  let D := univ.filter (fun a => z a = 1)
  have he : z = G.arcIndicator D := by
    funext a
    rcases hz a with h | h <;> simp [arcIndicator,D,h]
  have hentry (U : Shore G) (hu : U.Nonempty) (hr : r ∉ U) :
      2 ≤ (enteringArcs G D U).card := by
    have h := hcut U hu hr
    rw [he,directedCutValue_eq_sum_entering,G.sum_arcIndicator] at h
    have hs : D ∩ enteringArcs G univ U = enteringArcs G D U := by
      ext a
      simp only [mem_inter,mem_enteringArcs,mem_univ,true_and]
    rw [hs] at h
    exact_mod_cast h
  obtain ⟨A,B,ha,hb,hd,hsub⟩ := pack_two_rooted_arborescences G r D hentry
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd,ha.1,hb.1,← two_mul] at hc
  exact ⟨D,he,hc,hentry⟩

private theorem sum_list_switch {A B : Type} [Fintype B] (l : List A) (f : A → B → ℝ) :
    (l.map (fun a => ∑ b, f a b)).sum = ∑ b, (l.map (fun a => f a b)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]

theorem packing_hull_of_rows {r : V G} {y : Arc G → ℝ} (hy : G.packingRows r y) :
    G.packingHull r y := by
  classical
  obtain ⟨l,_,hl,hbinary,hy'⟩ := exists_rooted_cut_mixture
    (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) r 2 y
    (fun a => hy.1 a) (by simpa using G.packing_rows_cut hy)
  have hD (c : (Arc G → ℝ) × ℝ) (hc : c ∈ l) :
      ∃ D : Arcs G, c.1 = G.arcIndicator D ∧ 2 * (G.n-1) ≤ D.card ∧
        ∀ U : Shore G, U.Nonempty → r ∉ U → 2 ≤ (enteringArcs G D U).card :=
    G.cut_binary_point r c.1 (hbinary c hc).1 (by simpa using (hbinary c hc).2)
  let D (z : Arc G → ℝ) : Arcs G := univ.filter fun a => z a = 1
  have hchoice (c : (Arc G → ℝ) × ℝ) (hc : c ∈ l) :
      c.1 = G.arcIndicator (D c.1) ∧ 2 * (G.n-1) ≤ (D c.1).card ∧
        ∀ U : Shore G, U.Nonempty → r ∉ U → 2 ≤ (enteringArcs G (D c.1) U).card := by
    obtain ⟨A,hA,hsize,hcut⟩ := hD c hc
    have he : A = D c.1 := by ext a; simp [hA,arcIndicator,D]
    exact ⟨he ▸ hA,he ▸ hsize,he ▸ hcut⟩
  let m : ℝ := 2 * ((G.n-1 : ℕ) : ℝ)
  let err (c : (Arc G → ℝ) × ℝ) : ℝ := c.2 * (((D c.1).card : ℝ)-m)
  have hnon (c : (Arc G → ℝ) × ℝ) (hc : c ∈ l) : 0 ≤ err c := by
    apply mul_nonneg (hl.1 c hc)
    apply sub_nonneg.mpr
    dsimp [m]
    exact_mod_cast (hchoice c hc).2.1
  have htot : (l.map fun c => c.2 * ∑ a, c.1 a).sum = ∑ a, y a := by
    simp_rw [mul_sum]
    rw [sum_list_switch]
    exact sum_congr rfl fun a _ => hy' a
  have hsum : (l.map err).sum = 0 := by
    have hterm : ∀ c ∈ l, err c = c.2 * (∑ a, c.1 a) - c.2 * m := by
      intro c hc
      have h := (hchoice c hc).1
      have hc' : (∑ a, c.1 a) = ((D c.1).card : ℝ) := by
        calc
          _ = ∑ a, G.arcIndicator (D c.1) a := sum_congr rfl fun a _ => congrFun h a
          _ = _ := by rw [G.sum_arcIndicator,inter_univ]
      unfold err
      rw [hc']
      ring
    have diff_sum (s : List ((Arc G → ℝ) × ℝ)) :
        (s.map fun c => c.2 * (∑ a, c.1 a) - c.2 * m).sum =
          (s.map fun c => c.2 * (∑ a, c.1 a)).sum - (s.map fun c => c.2 * m).sum := by
      induction s with
      | nil => simp
      | cons c s ih =>
        simp only [List.map_cons,List.sum_cons,ih]
        ring
    rw [List.map_congr_left hterm,diff_sum]
    rw [List.sum_map_mul_right,hl.2,one_mul,htot,G.packing_rows_total hy]
    exact sub_self _
  have hpack (c : (Arc G → ℝ) × ℝ) (hc : c ∈ l) (hp : c.2 ≠ 0) : G.packing r (D c.1) := by
    have hzero : err c = 0 := by
      have hbound : err c ≤ (l.map err).sum :=
        List.single_le_sum (l := l.map err) (by
          intro v hv
          obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
          exact hnon c hc) (err c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
      rw [hsum] at hbound
      exact le_antisymm hbound (hnon c hc)
    have hsize : (((D c.1).card : ℝ) - m) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hp
    have he : ((D c.1).card : ℝ) = 2 * ((G.n-1 : ℕ) : ℝ) := sub_eq_zero.mp hsize
    exact G.packing_of_entering_card (hchoice c hc).2.2 (by exact_mod_cast he.le)
  let p (A : Arcs G) : ℝ := (l.map fun c => if D c.1 = A then c.2 else 0).sum
  refine ⟨p,?_,?_,?_,?_⟩
  · intro A
    apply List.sum_nonneg
    intro v hv
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    split
    · exact hl.1 c hc
    · exact le_rfl
  · unfold p
    rw [← sum_list_switch]
    simpa [sum_ite_eq] using hl.2
  · intro A hne
    by_contra hp
    apply hne
    unfold p
    suffices he : List.map (fun c => if D c.1 = A then c.2 else 0) l = List.map (fun _ => (0 : ℝ)) l by
      rw [he]
      simp
    apply List.map_congr_left
    intro c hc
    by_cases h : D c.1 = A
    · have hz : c.2 = 0 := by
        by_contra hn
        exact hp (h ▸ hpack c hc hn)
      simp [h,hz]
    · simp [h]
  · intro a
    have hflip :
        (∑ A, if a ∈ A then p A else 0) =
          (l.map fun c => ∑ A : Arcs G, if a ∈ A then if D c.1 = A then c.2 else 0 else 0).sum := by
      rw [sum_list_switch]
      apply sum_congr rfl
      intro A _
      by_cases ha : a ∈ A <;> simp [ha,p]
    rw [hflip,← hy' a]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    have hval := congrFun (hchoice c hc).1 a
    rw [hval]
    unfold arcIndicator
    have he (A : Arcs G) : (if a ∈ A then if D c.1 = A then c.2 else 0 else 0) =
        if D c.1 = A then (if a ∈ D c.1 then c.2 else 0) else 0 := by
      by_cases h : D c.1 = A <;> simp [h]
    simp only [he,sum_ite_eq]
    split <;> simp

theorem packing_rows_of_hull {r : V G} {y : Arc G → ℝ} (hy : G.packingHull r y) :
    G.packingRows r y := by
  obtain ⟨p,hp,hpsum,hpack,hy⟩ := hy
  have he (a : Arc G) : y a = ∑ D, p D * G.arcIndicator D a := by
    rw [hy a]
    apply sum_congr rfl
    intro D _
    simp [arcIndicator,mul_ite]
  have hsum (A : Arcs G) :
      (∑ a ∈ A, y a) = ∑ D, p D * ∑ a ∈ A, G.arcIndicator D a := by
    simp_rw [he,mul_sum]
    exact sum_comm
  refine ⟨?_,?_,?_⟩
  · intro a
    rw [hy a]
    constructor
    · exact sum_nonneg fun D _ => by split; exact hp D; exact le_rfl
    · rw [← hpsum]
      exact sum_le_sum fun D _ => by split; exact le_rfl; exact hp D
  · intro v
    rw [hsum]
    have heq : ∑ D, p D * (∑ a ∈ G.heads v, G.arcIndicator D a) =
        ∑ D, p D * (if v = r then 0 else 2) := by
      apply sum_congr rfl
      intro D _
      by_cases h : p D = 0
      · simp [h]
      · rw [(G.packing_rows_indicator (hpack D h)).2.1]
    rw [heq, ← sum_mul,hpsum,one_mul]
  · intro S hS
    have hright : (∑ D, p D * (2 * ((S.card : ℝ)-1))) = 2 * ((S.card : ℝ)-1) := by
      rw [← sum_mul,hpsum,one_mul]
    rw [hsum, ← hright]
    apply sum_le_sum
    intro D _
    by_cases h : p D = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left ((G.packing_rows_indicator (hpack D h)).2.2 S hS) (hp D)

theorem packing_hull_iff_rows (r : V G) (y : Arc G → ℝ) :
    G.packingHull r y ↔ G.packingRows r y :=
  ⟨G.packing_rows_of_hull,G.packing_hull_of_rows⟩

end Graph
end WeightedECSS
