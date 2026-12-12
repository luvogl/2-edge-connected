module

public import Solution.Optimization.ExactLP.TreeCuts
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.TreeCuts

/-! # Blossom inequalities and the pendant-pair bound -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

noncomputable section
open Classical

/-! ### The terminal-cover blossom rows -/

private theorem terminalDemand_le_sum_over {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : Instance) (x : Fin G.m → K) (hx : ∀ i, G.validIndex i → (G.baseRow i).Holds x) (v : Fin G.n) :
    (G.terminalDemand v : K) ≤ (∑ e ∈ G.cutLinks {v}, x e) := by
  unfold Instance.terminalDemand
  by_cases h : (G.cutFree {v}).card ≤ 2
  · rw [Nat.cast_sub h, Nat.cast_ofNat]
    have hc := base_cut_over G x hx {v} (singleton_proper G v)
    linarith
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    exact sum_nonneg fun e _ => (base_boxes_over G x hx e).1

private theorem terminalDemand_le_mass (G : Instance) (x : Point G)
    (hx : G.BaseFeasible x) (v : Fin G.n) :
    (G.terminalDemand v : ℚ) ≤ G.mass x (G.cutLinks {v}) :=
  terminalDemand_le_sum_over G x hx v

private theorem mass_complement_point (G : Instance) (x : Point G) (A : Purchase G) :
    G.mass (fun e => 1 - x e) A = (A.card : ℚ) - G.mass x A := by
  simp [Instance.mass, sum_sub_distrib]

private theorem link_endpoint_count (G : Instance) (U : Shore G) (e : Fin G.m) :
    (U ∩ G.linkEnds e).card =
      2 * (if e ∈ G.internal U then 1 else 0 : ℕ) +
      (if e ∈ G.cutLinks U then 1 else 0 : ℕ) := by
  classical
  have heq : U ∩ G.linkEnds e = (G.linkEnds e).filter (· ∈ U) := by
    ext v
    simp [and_comm]
  rw [heq, ← sum_indicator_nat]
  let a := (G.link e).1
  let b := (G.link e).2
  have hab : a ≠ b := G.link_loopless e
  change (∑ i ∈ ({a,b} : Shore G), (if i ∈ U then 1 else 0 : ℕ)) = _
  rw [sum_insert (notMem_singleton.mpr hab), sum_singleton]
  simp only [cutLinks_mem_crosses]
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
    simp [Instance.crosses, crossesShore, Instance.internal, a, b, ha, hb]

private theorem sum_link_degrees (G : Instance) (U : Shore G) :
    (∑ v ∈ U, (G.cutLinks {v}).card) =
      2 * (G.internal U).card + (G.cutLinks U).card := by
  have h (v : Fin G.n) :
      (G.cutLinks {v}).card = ∑ e : Fin G.m, (if e ∈ G.cutLinks {v} then 1 else 0 : ℕ) := by
    rw [sum_indicator_nat, filter_mem_eq_inter, univ_inter]
  simp only [h]
  rw [sum_comm]
  simp_rw [sum_indicator_nat, singleton_link_filter, link_endpoint_count]
  rw [sum_add_distrib, ← mul_sum]
  simp only [sum_indicator_nat, filter_mem_eq_inter, univ_inter]

private theorem terminal_cover_blossom_over {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : Instance) (x : Fin G.m → K) (hx : G.HalfPolytope x) :
    let y : Fin G.m → K := fun e => 1 - x e
    let D := fun v => (G.cutLinks {v}).card - G.terminalDemand v
    (∀ v, (∑ e ∈ (G.cutLinks {v}), y e) ≤ D v) ∧
    ∀ (U : Shore G) (H : Finset (Fin G.m)), H ⊆ G.cutLinks U →
      let b := (∑ v ∈ U, D v) + H.card
      (∑ e ∈ (G.internal U), y e) + (∑ e ∈ H, y e) ≤ ((b / 2 : ℕ) : K) := by
  classical
  dsimp only
  let D := fun v => (G.cutLinks {v}).card - G.terminalDemand v
  let y : Fin G.m → K := fun e => 1 - x e
  have hb := half_base_over G x hx
  have hfit (v : Fin G.n) : G.terminalDemand v ≤ (G.cutLinks {v}).card := by
    have hm : (∑ e ∈ (G.cutLinks {v}), x e) ≤ ((G.cutLinks {v}).card : K) := by
      have hh : (∑ e ∈ (G.cutLinks {v}), x e) ≤ ∑ e ∈ G.cutLinks {v}, (1 : K) :=
        sum_le_sum fun e _ => (base_boxes_over G x hb e).2
      simpa using hh
    exact_mod_cast (terminalDemand_le_sum_over G x hb v).trans hm
  constructor
  · intro v
    change (∑ e ∈ (G.cutLinks {v}), y e) ≤
      (((G.cutLinks {v}).card - G.terminalDemand v : ℕ) : K)
    simp only [y,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    rw [Nat.cast_sub (hfit v)]
    exact sub_le_sub_left (terminalDemand_le_sum_over G x hb v) _
  · intro U H hH
    let B := G.cutLinks U \ H
    let V := U.filter fun v => 0 < G.terminalDemand v
    let F := V.image (fun v => ({v} : Shore G))
    let I := F.image RowIndex.cut ∪ B.image RowIndex.upper
    let demand := ∑ v ∈ U, G.terminalDemand v
    let b := (∑ v ∈ U, D v) + H.card
    have hF : G.admissibleFamily F := by
      intro W hW
      obtain ⟨v, _, rfl⟩ := mem_image.mp hW
      exact singleton_proper G v
    have hsumF (f : Shore G → ℤ) : (∑ W ∈ F, f W) = ∑ v ∈ V, f {v} := by
      apply sum_image
      intro v _ w _ hh
      exact singleton_injective hh
    have hrhs : (G.halfRow I).rhs = halfCeil ((demand : ℤ) - B.card) := by
      change halfCeil (∑ i ∈ I, (G.baseRow i).rhs) = _
      rw [cutUpper_sum G F B, hsumF]
      have hdeg (v : Fin G.n) (hv : v ∈ V) :
          (G.baseRow (.cut {v})).rhs = (G.terminalDemand v : ℤ) := by
        have h := (mem_filter.mp hv).2
        unfold Instance.terminalDemand at h ⊢
        simp only [Instance.baseRow]
        omega
      rw [sum_congr rfl hdeg]
      have hs : (∑ v ∈ V, (G.terminalDemand v : ℤ)) = (demand : ℤ) := by
        unfold demand
        rw [Nat.cast_sum]
        apply sum_subset (filter_subset _ _)
        intro v hv hv'
        have h : ¬ 0 < G.terminalDemand v := fun h => hv' (mem_filter.mpr ⟨hv, h⟩)
        omega
      rw [hs]
      simp [Instance.baseRow, sub_eq_add_neg]
    have hc (e : Fin G.m) :
        (G.halfRow I).coeff e ≤
          (if e ∈ G.internal U then 1 else 0 : ℤ) + (if e ∈ H then 1 else 0 : ℤ) := by
      change halfCeil (∑ i ∈ I, (G.baseRow i).coeff e) ≤ _
      rw [cutUpper_sum G F B, hsumF]
      simp only [Instance.baseRow]
      have hn : (∑ v ∈ V, (if e ∈ G.cutLinks {v} then 1 else 0 : ℤ)) =
          ((V ∩ G.linkEnds e).card : ℤ) := by
        rw [sum_boole, singleton_link_filter]
      have hu : (∑ j ∈ B, (if e = j then -1 else 0 : ℤ)) =
          if e ∈ B then -1 else 0 := by simp
      rw [hn, hu]
      have hs : V ∩ G.linkEnds e ⊆ U ∩ G.linkEnds e := fun _ h =>
        mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp h).1).1, (mem_inter.mp h).2⟩
      have hd := card_le_card hs
      rw [link_endpoint_count G U e] at hd
      have hcut : e ∈ H → e ∈ G.cutLinks U := fun he => hH he
      unfold halfCeil
      by_cases hi : e ∈ G.internal U <;> by_cases hcut' : e ∈ G.cutLinks U <;> by_cases hh : e ∈ H <;>
        simp only [hi, hcut', ite_true, ite_false] at hd <;>
        simp [hi, hcut', hh, B] at hcut ⊢ <;> omega
    have hineq := hx (G.halfRow I) (Or.inr ⟨I, cutUpper_valid G F hF B, rfl⟩)
    unfold Row.Holds at hineq
    rw [hrhs] at hineq
    have hupper : (∑ e, ((G.halfRow I).coeff e : K) * x e) ≤
        (∑ e ∈ (G.internal U), x e) + (∑ e ∈ H, x e) := by
      rw [matching_sum_univ_indicator (G.internal U) x, matching_sum_univ_indicator H x, ← sum_add_distrib]
      apply sum_le_sum
      intro e _
      have he := mul_le_mul_of_nonneg_right
        (show ((G.halfRow I).coeff e : K) ≤
          (((if e ∈ G.internal U then 1 else 0 : ℤ) +
            (if e ∈ H then 1 else 0 : ℤ) : ℤ) : K) from by exact_mod_cast hc e)
          (base_boxes_over G x hb e).1
      simpa only [Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
        add_mul, ite_mul, zero_mul, one_mul] using he
    have hdeg : (∑ v ∈ U, D v) + demand = 2 * (G.internal U).card + (G.cutLinks U).card := by
      rw [← sum_link_degrees G U, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => Nat.sub_add_cancel (hfit v)
    have hBcard : B.card + H.card = (G.cutLinks U).card := card_sdiff_add_card_eq_card hH
    have hceil : halfCeil ((demand : ℤ) - B.card) =
        ((G.internal U).card : ℤ) + H.card - ((b / 2 : ℕ) : ℤ) := by
      unfold halfCeil
      dsimp only [b]
      omega
    have hres := hineq.trans hupper
    rw [hceil, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast] at hres
    change (∑ e ∈ (G.internal U), y e) + (∑ e ∈ H, y e) ≤ ((b / 2 : ℕ) : K)
    simp only [y,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    linarith

theorem terminal_cover_blossom (G : Instance) (x : Point G) (hx : G.HalfFeasible x) :
    let y : Point G := fun e => 1 - x e
    let D := fun v => (G.cutLinks {v}).card - G.terminalDemand v
    (∀ v, G.mass y (G.cutLinks {v}) ≤ D v) ∧
    ∀ (U : Shore G) (H : Finset (Fin G.m)), H ⊆ G.cutLinks U →
      let b := (∑ v ∈ U, D v) + H.card
      G.mass y (G.internal U) + G.mass y H ≤ ((b / 2 : ℕ) : ℚ) :=
  terminal_cover_blossom_over G x hx

/-! ### The pendant pair bound -/

private theorem delete_leaf_preserves_free_path (G : Instance) {a b v : Fin G.n}
    (hc : G.freeConnected univ a b) (hav : a ≠ v) (hbv : b ≠ v)
    (hv : (G.cutFree {v}).card = 1) :
    G.freeConnected
      (univ.filter fun i => (G.free i).1 ≠ v ∧ (G.free i).2 ≠ v) a b := by
  classical
  intro U ha hb
  by_contra h
  have hsub : G.cutFree U ⊆ G.cutFree {v} := by
    intro i hi
    have hn : ¬ ((G.free i).1 ≠ v ∧ (G.free i).2 ≠ v) := fun hh =>
      h ⟨i, mem_inter.mpr ⟨hi, mem_filter.mpr ⟨mem_univ _, hh⟩⟩⟩
    rw [cutFree_mem_crosses]
    have hl := free_loopless G i
    by_cases h₁ : (G.free i).1 = v <;> by_cases h₂ : (G.free i).2 = v <;>
      simp_all [Instance.crosses, crossesShore]
  have hnon : 0 < (G.cutFree U).card :=
    card_pos.mpr (by simpa using hc U ha hb)
  have heq : G.cutFree U = G.cutFree {v} :=
    eq_of_subset_of_card_le hsub (by omega)
  let W := (U \ {v}) ∪ ({v} \ U)
  have haW : a ∈ W := by simp [W, ha, hav]
  have hbW : b ∉ W := by simp [W, hb, hbv]
  have hz : G.cutFree W = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro i hi
    have hh : G.crosses U (G.free i) ↔ G.crosses {v} (G.free i) := by
      rw [← cutFree_mem_crosses, ← cutFree_mem_crosses, heq]
    rw [cutFree_mem_crosses, crosses_symmetric_difference, hh] at hi
    simp at hi
  simpa [hz] using hc W haW hbW

private theorem internal_pair_iff (G : Instance) (a b : Fin G.n) (hab : a ≠ b)
    (e : Fin G.m) :
    e ∈ G.internal {a,b} ↔ e ∈ G.cutLinks {a} ∧ e ∈ G.cutLinks {b} := by
  have hn := G.link_loopless e
  simp only [Instance.internal, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
    cutLinks_singleton_mem, Instance.linkEnds]
  grind

private theorem pair_cut_cover_on_one_edge_shore (G : Instance) (x : Point G)
    (hx : G.HalfFeasible x) (a b : Fin G.n) (hab : a ≠ b)
    (haF : (G.cutFree {a}).card = 1) (hbF : (G.cutFree {b}).card = 1)
    (P : Shore G) (haP : a ∈ P) (hbP : b ∈ P) (hpendant : (G.cutFree P).card = 1) :
    2 ≤ G.mass x (G.cutLinks P ∪ G.cutLinks {a} ∪ G.cutLinks {b}) := by
  classical
  have hP : G.Proper P := by
    refine ⟨⟨a, haP⟩, ?_⟩
    intro hp
    have hpos : 0 < (G.cutFree P).card := by
      change (G.cutFree P).card = 1 at hpendant
      rw [hpendant]
      decide
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    have hh := (cutFree_mem_crosses G P i).mp hi
    simp [hp, Instance.crosses, crossesShore] at hh
  let D : Finset (Shore G) := {P, {a}, {b}}
  let I := D.image RowIndex.cut
  let χ (W : Shore G) (e : Fin G.m) : ℤ := if e ∈ G.cutLinks W then 1 else 0
  have hpne_a : P ≠ {a} := fun h => hab ((mem_singleton.mp (h ▸ hbP)).symm)
  have hpne_b : P ≠ {b} := fun h => hab (mem_singleton.mp (h ▸ haP))
  have hne_ab : ({a} : Shore G) ≠ {b} := fun h => hab (singleton_injective h)
  have hsum (f : RowIndex G → ℤ) :
      (∑ i ∈ I, f i) = f (.cut P) + f (.cut {a}) + f (.cut {b}) := by
    unfold I D
    rw [sum_image (fun _ _ _ _ h => RowIndex.cut.inj h),
      sum_insert (by simp [hpne_a, hpne_b]), sum_insert (notMem_singleton.mpr hne_ab),
      sum_singleton, add_assoc]
  have hrhs : (G.halfRow I).rhs = 2 := by
    change halfCeil (∑ i ∈ I, (G.baseRow i).rhs) = _
    rw [hsum]
    simp [Instance.baseRow, show (G.cutFree P).card = 1 from hpendant, haF, hbF, halfCeil]
  have hv (i : RowIndex G) (hi : i ∈ I) : G.validIndex i := by
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hi
    change G.Proper U
    simp only [D, mem_insert, mem_singleton] at hU
    rcases hU with rfl | rfl | rfl
    · exact hP
    · exact singleton_proper G a
    · exact singleton_proper G b
  let S := G.cutLinks P ∪ G.cutLinks {a} ∪ G.cutLinks {b}
  have hcoef (e : Fin G.m) :
      (G.halfRow I).coeff e = if e ∈ S then 1 else 0 := by
    change halfCeil (∑ i ∈ I, (G.baseRow i).coeff e) = _
    rw [hsum]
    change halfCeil (χ P e + χ {a} e + χ {b} e) = _
    by_cases h₁ : e ∈ G.cutLinks {a} <;> by_cases h₂ : e ∈ G.cutLinks {b}
    · have he := (internal_pair_iff G a b hab e).mpr ⟨h₁,h₂⟩
      have hp : e ∉ G.cutLinks P := by
        have hall : ({a,b} : Shore G) ⊆ P :=
          insert_subset_iff.mpr ⟨haP,singleton_subset_iff.mpr hbP⟩
        have he' := (mem_filter.mp he).2
        rw [cutLinks_mem_crosses, Instance.crosses,crossesShore]
        simp [hall he'.1,hall he'.2]
      simp [S,χ,h₁,h₂,hp,halfCeil]
    · by_cases hp : e ∈ G.cutLinks P <;> simp [S,χ,h₁,h₂,hp,halfCeil]
    · by_cases hp : e ∈ G.cutLinks P <;> simp [S,χ,h₁,h₂,hp,halfCeil]
    · by_cases hp : e ∈ G.cutLinks P <;> simp [S,χ,h₁,h₂,hp,halfCeil]
  have hr := hx (G.halfRow I) (Or.inr ⟨I,hv,rfl⟩)
  unfold Row.Holds at hr
  rw [hrhs,Int.cast_ofNat] at hr
  simp only [hcoef,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul] at hr
  simpa only [← mass_as_sum] using hr

private theorem pair_mass_on_one_edge_shore (G : Instance) (x : Point G)
    (hx : G.HalfFeasible x) (a b : Fin G.n) (hab : a ≠ b)
    (haF : (G.cutFree {a}).card = 1) (hbF : (G.cutFree {b}).card = 1)
    (P : Shore G) (haP : a ∈ P) (hbP : b ∈ P) (hpendant : (G.cutFree P).card = 1) :
    G.mass x (G.internal {a, b}) ≤
      (G.mass x (G.cutLinks {a}) - 1) + (G.mass x (G.cutLinks {b}) - 1) +
        ∑ v ∈ P \ {a, b}, G.mass x (G.cutLinks {v}) := by
  classical
  let V := P \ {a,b}
  let χ (W : Shore G) (e : Fin G.m) : ℤ := if e ∈ G.cutLinks W then 1 else 0
  let τ (e : Fin G.m) : ℤ := if e ∈ G.internal {a,b} then 1 else 0
  let S := G.cutLinks P ∪ G.cutLinks {a} ∪ G.cutLinks {b}
  have hcoef (e : Fin G.m) :
      (if e ∈ S then 1 else 0 : ℤ) ≤ χ {a} e + χ {b} e - τ e + (V ∩ G.linkEnds e).card := by
    have hi := internal_pair_iff G a b hab e
    by_cases h₁ : e ∈ G.cutLinks {a} <;> by_cases h₂ : e ∈ G.cutLinks {b}
    · have he := hi.mpr ⟨h₁, h₂⟩
      have hp : e ∉ G.cutLinks P := by
        obtain ⟨_, ha', hb'⟩ := mem_filter.mp he
        have hall : ({a,b} : Shore G) ⊆ P := by
          intro v hv
          rcases mem_insert.mp hv with rfl | hv
          · exact haP
          · exact mem_singleton.mp hv ▸ hbP
        rw [cutLinks_mem_crosses, Instance.crosses, crossesShore]
        simp [hall ha', hall hb']
      simp [S, χ, τ, he, h₁, h₂, hp]
    · have he : e ∉ G.internal {a,b} := fun h => h₂ (hi.mp h).2
      by_cases hp : e ∈ G.cutLinks P <;> simp [S, χ, τ, he, h₁, h₂, hp]
    · have he : e ∉ G.internal {a,b} := fun h => h₁ (hi.mp h).1
      by_cases hp : e ∈ G.cutLinks P <;> simp [S, χ, τ, he, h₁, h₂, hp]
    · have he : e ∉ G.internal {a,b} := fun h => h₁ (hi.mp h).1
      by_cases hp : e ∈ G.cutLinks P
      · have hnon : (V ∩ G.linkEnds e).Nonempty := by
          have htouch : ∃ v ∈ P, v ∈ G.linkEnds e := by
            rcases (cutLinks_mem_crosses G P e).mp hp with h | h
            · exact ⟨_, h.1, by simp [Instance.linkEnds]⟩
            · exact ⟨_, h.1, by simp [Instance.linkEnds]⟩
          obtain ⟨v, hvP, hvEnds⟩ := htouch
          have hvab : v ∉ ({a,b} : Shore G) := by
            simp only [mem_insert, mem_singleton]
            intro hv
            rcases hv with hv | hv
            · exact h₁ ((cutLinks_singleton_mem G a e).mpr (hv ▸ hvEnds))
            · exact h₂ ((cutLinks_singleton_mem G b e).mpr (hv ▸ hvEnds))
          exact ⟨v, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvP, hvab⟩, hvEnds⟩⟩
        have hn := card_pos.mpr hnon
        simp [S, χ, τ, he, h₁, h₂, hp]
        omega
      · simp [S, χ, τ, he, h₁, h₂, hp]
  have hsumBound : G.mass x S ≤
      G.mass x (G.cutLinks {a}) + G.mass x (G.cutLinks {b}) - G.mass x (G.internal {a,b}) +
        (∑ v ∈ V, G.mass x (G.cutLinks {v})) := by
    rw [sum_singleton_link_mass G x V]
    rw [mass_as_sum G x S, mass_as_sum G x (G.cutLinks {a}), mass_as_sum G x (G.cutLinks {b}),
      mass_as_sum G x (G.internal {a,b}), ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro e _
    have hh : (((if e ∈ S then 1 else 0 : ℤ)) : ℚ) * x e = if e ∈ S then x e else 0 := by
      by_cases he : e ∈ S <;> simp [he]
    rw [← hh]
    have hm := mul_le_mul_of_nonneg_right
      (show (((if e ∈ S then 1 else 0 : ℤ)) : ℚ) ≤
        ((χ {a} e + χ {b} e - τ e + ((V ∩ G.linkEnds e).card : ℤ) : ℤ) : ℚ)
        from by exact_mod_cast hcoef e) (base_boxes G x (half_base G x hx) e).1
    simpa only [χ, τ, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero,
      add_mul, sub_mul, ite_mul, one_mul, zero_mul] using hm
  change G.mass x (G.internal {a,b}) ≤
      (G.mass x (G.cutLinks {a}) - 1) + (G.mass x (G.cutLinks {b}) - 1) +
        (∑ v ∈ V, G.mass x (G.cutLinks {v}))
  have hc := pair_cut_cover_on_one_edge_shore G x hx a b hab haF hbF P haP hbP hpendant
  linarith [hc.trans hsumBound]
theorem pendant_pair_mass (G : Instance) (x : Point G) (hx : G.HalfFeasible x)
    (C : Shore G) (hC : C ∈ G.components) (a b : Fin G.n)
    (ha : a ∈ G.leaves C) (hb : b ∈ G.leaves C) (hab : a ≠ b)
    (hpendant : (G.cutFree (G.freePathVertices a b)).card = 1) :
    G.mass x (G.internal {a, b}) ≤
      (G.mass x (G.cutLinks {a}) - 1) + (G.mass x (G.cutLinks {b}) - 1) +
        G.nonleafIncidence x (G.freePathVertices a b \ {a, b}) := by
  classical
  let P := G.freePathVertices a b
  let V := P \ {a,b}
  have haP : a ∈ P := by simp [P, Instance.freePathVertices]
  have hbP : b ∈ P := by simp [P, Instance.freePathVertices]
  have haF : (G.cutFree {a}).card = 1 := (mem_filter.mp ha).2
  have hbF : (G.cutFree {b}).card = 1 := (mem_filter.mp hb).2
  have hL : V \ G.allFreeLeaves = V := by
    have haC := (mem_filter.mp ha).1
    have hbC := (mem_filter.mp hb).1
    have hc := (freeComponent_eq_iff G a b).mp
      (((component_mem_iff G C hC a).mp haC).symm.trans ((component_mem_iff G C hC b).mp hbC))
    ext v
    constructor
    · exact fun hh => (mem_sdiff.mp hh).1
    · intro hv
      refine mem_sdiff.mpr ⟨hv, ?_⟩
      intro hF
      have hvF : (G.cutFree {v}).card = 1 := (mem_filter.mp hF).2
      have ⟨hvP, hvne⟩ := mem_sdiff.mp hv
      have hva : v ≠ a := fun h => hvne (mem_insert.mpr (Or.inl h))
      have hvb : v ≠ b := fun h => hvne (mem_insert.mpr (Or.inr (mem_singleton.mpr h)))
      have hf := delete_leaf_preserves_free_path G hc hva.symm hvb.symm hvF
      have hh := (mem_filter.mp hvP).2
      exact hh.elim hva (fun h => h.elim hvb (fun hn => hn hf))
  have h := pair_mass_on_one_edge_shore G x hx a b hab haF hbF P haP hbP hpendant
  change _ ≤ _ + G.nonleafIncidence x V
  rw [Instance.nonleafIncidence, hL]
  exact h

end

end BoundedWeights.ExactLP
