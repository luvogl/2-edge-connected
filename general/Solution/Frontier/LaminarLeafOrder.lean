module

public import Model
import Mathlib.Tactic

/-! Read vertices in the lexicographic order of their membership in a
laminar family. Ancestor-first column order makes every member a block. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier

structure LaminarLeafOrder (α ι : Type) [DecidableEq α] where
  node : ι → Finset α
  key : ι → ℕ
  key_injective : Function.Injective key
  laminar : ∀ i j, Disjoint (node i) (node j) ∨ node i ⊆ node j ∨ node j ⊆ node i
  ancestor_first : ∀ i j, node i ⊂ node j → key j < key i
  separates : ∀ v w : α, v ≠ w → ∃ i, v ∈ node i ∧ w ∉ node i

namespace LaminarLeafOrder
variable {α ι : Type} [DecidableEq α] (T : LaminarLeafOrder α ι)

@[expose] def precedes (v w : α) : Prop := ∃ i, v ∈ T.node i ∧ w ∉ T.node i ∧
  ∀ j, T.key j < T.key i → (v ∈ T.node j ↔ w ∈ T.node j)

lemma irrefl (v : α) : ¬ T.precedes v v := fun ⟨_,h,h',_⟩ => h' h

lemma asymm {v w : α} (h : T.precedes v w) : ¬ T.precedes w v := by
  obtain ⟨i,hv,hw,hi⟩ := h
  intro he
  obtain ⟨j,hw',hv',hj⟩ := he
  rcases lt_trichotomy (T.key i) (T.key j) with hl | hEq | hG
  · exact hw ((hj i hl).mpr hv)
  · exact hw ((T.key_injective hEq).symm ▸ hw')
  · exact hv' ((hi j hG).mpr hw')

lemma trans {v w z : α} (h : T.precedes v w) (g : T.precedes w z) : T.precedes v z := by
  obtain ⟨i,hvi,hwi,hi⟩ := h
  obtain ⟨j,hwj,hzj,hj⟩ := g
  rcases lt_trichotomy (T.key i) (T.key j) with hl | hEq | hG
  · refine ⟨i,hvi,fun h => hwi ((hj i hl).mpr h),?_⟩
    exact fun k hk => (hi k hk).trans (hj k (hk.trans hl))
  · exact (hwi ((T.key_injective hEq).symm ▸ hwj)).elim
  · refine ⟨j,(hi j hG).mpr hwj,hzj,?_⟩
    exact fun k hk => (hi k (hk.trans hG)).trans (hj k hk)

lemma member_agree_before {i j : ι} (h : T.key j ≤ T.key i) {v w : α}
    (hv : v ∈ T.node i) (hw : w ∈ T.node i) : v ∈ T.node j ↔ w ∈ T.node j := by
  rcases T.laminar i j with hd | hs | hs
  · exact iff_of_false (fun h => disjoint_left.mp hd hv h) (fun h => disjoint_left.mp hd hw h)
  · exact iff_of_true (hs hv) (hs hw)
  · by_cases he : T.node i = T.node j
    · exact iff_of_true (he ▸ hv) (he ▸ hw)
    · exact (h.not_gt (T.ancestor_first j i (Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm he⟩))).elim

lemma precedes_member {i : ι} {v w x : α} (hv : v ∈ T.node i) (hw : w ∈ T.node i) (hx : x ∉ T.node i) :
    T.precedes v x ↔ T.precedes w x := by
  have move (a b : α) (ha : a ∈ T.node i) (hb : b ∈ T.node i) (h : T.precedes a x) : T.precedes b x := by
    obtain ⟨j,haj,hxj,hj⟩ := h
    have hl : T.key j ≤ T.key i := by
      by_contra! h
      exact hx ((hj i h).mp ha)
    refine ⟨j,(T.member_agree_before hl ha hb).mp haj,hxj,fun k hk => ?_⟩
    exact (T.member_agree_before (hk.le.trans hl) ha hb).symm.trans (hj k hk)
  exact ⟨move v w hv hw,move w v hw hv⟩

variable [Fintype ι] [Fintype α]

lemma total {v w : α} (hn : v ≠ w) : T.precedes v w ∨ T.precedes w v := by
  let differences := (univ : Finset ι).filter fun i => ¬ (v ∈ T.node i ↔ w ∈ T.node i)
  obtain ⟨i,hi,hn'⟩ := T.separates v w hn
  have hNon : differences.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,fun h => hn' (h.mp hi)⟩⟩
  obtain ⟨j,hj,hMin⟩ := exists_min_image differences T.key hNon
  have same (k : ι) (hk : T.key k < T.key j) : v ∈ T.node k ↔ w ∈ T.node k := by
    by_contra h
    exact (not_lt_of_ge (hMin k (mem_filter.mpr ⟨mem_univ _,h⟩))) hk
  have hDiff := (mem_filter.mp hj).2
  by_cases hv : v ∈ T.node j
  · exact Or.inl ⟨j,hv,fun hw => hDiff (iff_of_true hv hw),same⟩
  · have hw : w ∈ T.node j := not_not.mp (fun h => hDiff (iff_of_false hv h))
    exact Or.inr ⟨j,hw,hv,fun k hk => (same k hk).symm⟩

@[expose] def predecessors (v : α) : Finset α := univ.filter (T.precedes · v)

@[expose] def rank (v : α) : ℕ := (T.predecessors v).card

lemma rank_lt_card (v : α) : T.rank v < Fintype.card α := by
  have hS : T.predecessors v ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun h => by
    have hv : v ∈ T.predecessors v := h.symm ▸ mem_univ v
    exact T.irrefl v (mem_filter.mp hv).2⟩
  simpa only [rank,card_univ] using card_lt_card hS

lemma rank_lt_of_precedes {v w : α} (h : T.precedes v w) : T.rank v < T.rank w := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,T.trans (mem_filter.mp hx).2 h⟩
  · intro he
    have hV : v ∈ T.predecessors w := mem_filter.mpr ⟨mem_univ _,h⟩
    have hV' : v ∈ T.predecessors v := he.symm ▸ hV
    exact T.irrefl v (mem_filter.mp hV').2

lemma precedes_iff_rank {v w : α} : T.precedes v w ↔ T.rank v < T.rank w := by
  refine ⟨T.rank_lt_of_precedes,fun h => ?_⟩
  have he : v ≠ w := fun he => h.ne (congrArg T.rank he)
  exact (T.total he).resolve_right (fun he => (T.rank_lt_of_precedes he).asymm h)

lemma rank_injective : Function.Injective T.rank := by
  intro v w h
  by_contra hn
  exact (T.total hn).elim (fun h' => (T.rank_lt_of_precedes h').ne h)
    (fun h' => (T.rank_lt_of_precedes h').ne h.symm)

lemma interval (i : ι) {x y z : α} (hx : x ∈ T.node i) (hz : z ∈ T.node i)
    (hxy : T.rank x ≤ T.rank y) (hyz : T.rank y ≤ T.rank z) : y ∈ T.node i := by
  by_contra hn
  have hxy' : x ≠ y := fun he => hn (he ▸ hx)
  have hyz' : y ≠ z := fun he => hn (he.symm ▸ hz)
  have hA := T.precedes_iff_rank.mpr (lt_of_le_of_ne hxy (fun he => hxy' (T.rank_injective he)))
  have hB := T.precedes_iff_rank.mpr (lt_of_le_of_ne hyz (fun he => hyz' (T.rank_injective he)))
  exact T.asymm hB ((T.precedes_member hx hz hn).mp hA)

/-! The primary column priority is the earliest minimal demand represented
by a node. Columns containing a later demand cannot make that demand
precede an earlier one. -/

theorem representatives_order {δ : Type} (rep : δ → ι) (demandRank : δ → ℕ)
    (priority : ι → ℕ)
    (hPriority : ∀ i j, priority i < priority j → T.key i < T.key j)
    (hSelf : ∀ j, priority (rep j) ≤ demandRank j)
    (hWitness : ∀ i r, priority i ≤ demandRank r → ∃ k, demandRank k ≤ demandRank r ∧ T.node (rep k) ⊆ T.node i)
    (hSeparate : ∀ {i j}, demandRank i < demandRank j → Disjoint (T.node (rep i)) (T.node (rep j)))
    (hBlock : ∀ (i : ι) {a b c}, demandRank a < demandRank b → demandRank b < demandRank c →
      T.node (rep a) ⊆ T.node i → T.node (rep c) ⊆ T.node i → T.node (rep b) ⊆ T.node i)
    (hNon : ∀ j, (T.node (rep j)).Nonempty) (hDistinct : Function.Injective demandRank) {r s : δ} (h : demandRank r < demandRank s)
    {x y : α} (hx : x ∈ T.node (rep r)) (hy : y ∈ T.node (rep s)) : T.rank x < T.rank y := by
  have hn : x ≠ y := fun he => disjoint_left.mp (hSeparate h) hx (he.symm ▸ hy)
  apply T.rank_lt_of_precedes
  refine (T.total hn).resolve_right ?_
  intro hBack
  obtain ⟨i,hyI,hxI,hi⟩ := hBack
  have hKey : T.key i ≤ T.key (rep r) := by
    by_contra! hl
    exact disjoint_left.mp (hSeparate h) ((hi _ hl).mpr hx) hy
  have hPri : priority i ≤ demandRank r := by
    by_contra! h'
    exact hKey.not_gt (hPriority (rep r) i ((hSelf r).trans_lt h'))
  obtain ⟨k,hk,hKI⟩ := hWitness i r hPri
  by_cases hEq : demandRank k = demandRank r
  · have hh := hDistinct hEq
    exact hxI (hKI (hh.symm ▸ hx))
  have hkr : demandRank k < demandRank r := lt_of_le_of_ne hk hEq
  have hks : demandRank k < demandRank s := hkr.trans h
  have hSI : T.node (rep s) ⊆ T.node i := by
    rcases T.laminar (rep s) i with hDis | hh | hh
    · exact (disjoint_left.mp hDis hy hyI).elim
    · exact hh
    · obtain ⟨z,hz⟩ := hNon k
      exact (disjoint_left.mp (hSeparate hks) hz (hh (hKI hz))).elim
  exact hxI (hBlock i hkr h hKI hSI hx)

end LaminarLeafOrder
end WeightedECSS.Frontier
