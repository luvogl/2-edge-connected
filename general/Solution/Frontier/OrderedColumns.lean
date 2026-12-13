module

public import Solution.Frontier.CanonicalQuotient
public import Solution.Frontier.MinimalDemands
public import Solution.Frontier.LeafIntervals
import Mathlib.Tactic

/-! Order columns by the first representative they contain, then by
decreasing cardinality, and then by their encoded index. This single
leaf order works for every frontier compatible with the guess. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

structure RepresentativeRanks {G : Graph} {u : Point G} {C : Shore G} (A : CandidateDemands G u C) where
  rank : A.Rep → ℕ
  rank_inj : Function.Injective rank
  rank_le : ∀ r, rank r ≤ G.n
  block : ∀ F ∈ A.columns, ∀ {r s t : A.Rep}, rank r < rank s → rank s < rank t →
    r.val ⊆ F → t.val ⊆ F → s.val ⊆ F

namespace CandidateDemands
variable {G : Graph} {u : Point G} {C : Shore G} (A : CandidateDemands G u C)

@[reducible, expose] def rankByPivot (pivot : A.Rep) (flip : Bool)
    (hMax : ∀ r b, (A.family.choice r b).right.card ≤ (A.family.choice pivot flip).right.card) :
    RepresentativeRanks A where
  rank := A.rank pivot flip
  rank_inj := A.family.rank_injective pivot flip hMax
  rank_le r := (card_le_card (subset_univ _)).trans_eq (by simp)
  block F hF _ _ _ := A.block pivot flip hMax F hF

def rankWithoutDemands (h : ¬ Nonempty A.Rep) : RepresentativeRanks A where
  rank r := (h ⟨r⟩).elim
  rank_inj r := (h ⟨r⟩).elim
  rank_le r := (h ⟨r⟩).elim
  block _ _ r := (h ⟨r⟩).elim

end CandidateDemands

namespace RepresentativeRanks
variable {G : Graph} {u : Point G} {C : Shore G}
variable {A : CandidateDemands G u C} (R : RepresentativeRanks A)

abbrev Column (_ : RepresentativeRanks A) := Fin A.columns.card
abbrev Leaf (_ : RepresentativeRanks A) := {v // v ∈ C}

@[expose] def shore (i : R.Column) : Shore G := familyMember A.columns i

lemma shore_mem (i : R.Column) : R.shore i ∈ A.columns := familyMember_mem A.columns i
lemma shore_inside (i : R.Column) : R.shore i ⊆ C := A.inside _ (R.shore_mem i)
lemma shore_nonempty (i : R.Column) : (R.shore i).Nonempty := A.nonempty _ (R.shore_mem i)

@[expose] def projected (i : R.Column) : Finset R.Leaf := C.attach.filter fun v => v.val ∈ R.shore i

@[simp] lemma mem_projected (i : R.Column) (v : R.Leaf) : v ∈ R.projected i ↔ v.val ∈ R.shore i := by
  simp [projected]

lemma projected_subset_iff {i j : R.Column} : R.projected i ⊆ R.projected j ↔ R.shore i ⊆ R.shore j := by
  refine ⟨?_,fun h v hv => (R.mem_projected j v).mpr (h ((R.mem_projected i v).mp hv))⟩
  intro h v hv
  let w : R.Leaf := ⟨v,R.shore_inside i hv⟩
  exact (R.mem_projected j w).mp (h ((R.mem_projected i w).mpr hv))

lemma projected_nonempty (i : R.Column) : (R.projected i).Nonempty := by
  obtain ⟨v,hv⟩ := R.shore_nonempty i
  exact ⟨⟨v,R.shore_inside i hv⟩,(R.mem_projected i _).mpr hv⟩

@[expose] def candidates (i : R.Column) : Finset A.Rep := univ.filter fun r => r.val ⊆ R.shore i

@[expose] def priority (i : R.Column) : ℕ :=
  let U := (R.candidates i).image R.rank
  if h : U.Nonempty then U.min' h else G.n+1

lemma priority_of_contains {i : R.Column} {r : A.Rep} (h : r.val ⊆ R.shore i) : R.priority i ≤ R.rank r := by
  have hr : r ∈ R.candidates i := mem_filter.mpr ⟨mem_univ _,h⟩
  let U := (R.candidates i).image R.rank
  have hn : U.Nonempty := ⟨R.rank r,mem_image_of_mem _ hr⟩
  unfold priority
  change (if h : U.Nonempty then U.min' h else G.n+1) ≤ _
  rw [dite_eq_left hn]
  exact min'_le _ _ (mem_image_of_mem _ hr)

lemma priority_witness {i : R.Column} {r : A.Rep} (h : R.priority i ≤ R.rank r) :
    ∃ k : A.Rep, R.rank k ≤ R.rank r ∧ k.val ⊆ R.shore i := by
  let U := (R.candidates i).image R.rank
  change (if h : U.Nonempty then U.min' h else G.n+1) ≤ _ at h
  split at h
  · rename_i hn
    obtain ⟨k,hk,hk'⟩ := mem_image.mp (min'_mem _ hn)
    exact ⟨k,hk'.symm ▸ h,(mem_filter.mp hk).2⟩
  · exact (Nat.not_succ_le_self _ (h.trans (R.rank_le r))).elim

lemma priority_le_of_subset {i j : R.Column} (h : R.shore i ⊆ R.shore j) : R.priority j ≤ R.priority i := by
  let U := (R.candidates i).image R.rank
  change _ ≤ (if h : U.Nonempty then U.min' h else G.n+1)
  split
  · rename_i hn
    obtain ⟨k,hk,hk'⟩ := mem_image.mp (min'_mem _ hn)
    exact hk' ▸ R.priority_of_contains ((mem_filter.mp hk).2.trans h)
  · let V := (R.candidates j).image R.rank
    change (if h : V.Nonempty then V.min' h else G.n+1) ≤ _
    split
    · rename_i hn
      obtain ⟨k,hk,hk'⟩ := mem_image.mp (min'_mem _ hn)
      exact hk' ▸ (R.rank_le k).trans (Nat.le_succ _)
    · exact le_rfl

@[expose] def tie (i : R.Column) : ℕ := G.n - (R.shore i).card
@[expose] def primary (i : R.Column) : ℕ := R.priority i * (G.n+1) + R.tie i
@[expose] def key (i : R.Column) : ℕ := R.primary i * A.columns.card + i.val

private lemma lex_step {a b k i j : ℕ} (h : a < b) (hi : i < k) : a*k+i < b*k+j := by
  calc
    _ < (a+1)*k := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left hi _
    _ ≤ b*k := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

lemma primary_strict {i j : R.Column} (h : R.priority i < R.priority j) : R.primary i < R.primary j :=
  lex_step h ((Nat.sub_le _ _).trans_lt (Nat.lt_succ_self _))

lemma key_strict {i j : R.Column} (h : R.primary i < R.primary j) : R.key i < R.key j :=
  lex_step h i.isLt

lemma key_inj : Function.Injective R.key := by
  intro i j h
  have hVal (v : R.Column) : R.key v % A.columns.card = v.val := by
    rw [key,Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt v.isLt]
  exact Fin.ext ((hVal i).symm.trans ((congrArg (· % A.columns.card) h).trans (hVal j)))

private lemma key_ancestor {i j : R.Column} (h : R.shore i ⊂ R.shore j) : R.key j < R.key i := by
  have hLe := R.priority_le_of_subset h.le
  rcases hLe.lt_or_eq with hLt | hEq
  · exact R.key_strict (R.primary_strict hLt)
  · have hI : (R.shore i).card ≤ G.n := (card_le_card (subset_univ _)).trans_eq (by simp)
    have hJ : (R.shore j).card ≤ G.n := (card_le_card (subset_univ _)).trans_eq (by simp)
    have hCard := card_lt_card h
    have hTie : R.tie j < R.tie i := by unfold tie; omega
    apply R.key_strict
    unfold primary
    rw [hEq]
    exact Nat.add_lt_add_left hTie _

@[reducible, expose] def leafOrder (hSeparates : ∀ v ∈ C, ({v} : Shore G) ∈ A.columns) : LaminarLeafOrder R.Leaf R.Column where
  node := R.projected
  key := R.key
  key_injective := R.key_inj
  laminar i j := by
    rcases A.laminar _ (R.shore_mem i) _ (R.shore_mem j) with hd | hs | hs
    · exact Or.inl (disjoint_left.mpr fun _ h h' =>
        disjoint_left.mp hd ((R.mem_projected i _).mp h) ((R.mem_projected j _).mp h'))
    · exact Or.inr (Or.inl (R.projected_subset_iff.mpr hs))
    · exact Or.inr (Or.inr (R.projected_subset_iff.mpr hs))
  ancestor_first i j h := by
    refine R.key_ancestor (Finset.ssubset_iff_subset_ne.mpr ⟨R.projected_subset_iff.mp h.le,?_⟩)
    intro he
    exact h.ne (by ext v; simp only [mem_projected,he])
  separates v w h := by
    obtain ⟨i,hi⟩ := familyMember_exists A.columns (hSeparates v.val v.property)
    have he : R.shore i = {v.val} := hi
    have hn : w.val ≠ v.val := fun hEq => h (Subtype.ext hEq.symm)
    exact ⟨i,by simp [he],by simp [he,hn]⟩

lemma repColumn_exists (r : A.Rep) : ∃ i : R.Column, R.shore i = r.val :=
  familyMember_exists A.columns (A.tested_columns (A.tested_of_minimal r))

@[expose] def repColumn (r : A.Rep) : R.Column := Classical.choose (R.repColumn_exists r)

lemma repColumn_shore (r : A.Rep) : R.shore (R.repColumn r) = r.val := Classical.choose_spec (R.repColumn_exists r)

theorem ranks_agree (hSeparates : ∀ v ∈ C, ({v} : Shore G) ∈ A.columns) {r s : A.Rep} (h : R.rank r < R.rank s)
    {v w : R.Leaf} (hv : v.val ∈ r.val) (hw : w.val ∈ s.val) :
    (R.leafOrder hSeparates).rank v < (R.leafOrder hSeparates).rank w := by
  refine (R.leafOrder hSeparates).representatives_order R.repColumn R.rank R.priority
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h ?_ ?_
  · exact fun _ _ h => R.key_strict (R.primary_strict h)
  · intro j
    apply R.priority_of_contains
    rw [R.repColumn_shore]
  · intro i j hj
    obtain ⟨k,hk,hsub⟩ := R.priority_witness hj
    refine ⟨k,hk,R.projected_subset_iff.mpr ?_⟩
    rwa [R.repColumn_shore]
  · intro i j h
    have he : i ≠ j := fun he => h.ne (congrArg R.rank he)
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp (A.rep_disjoint he)
      (by simpa only [leafOrder,mem_projected,repColumn_shore] using hx)
      (by simpa only [leafOrder,mem_projected,repColumn_shore] using hy)
  · intro i r s t hrs hst hr ht
    apply R.projected_subset_iff.mpr
    rw [R.repColumn_shore]
    refine R.block (R.shore i) (R.shore_mem i) hrs hst ?_ ?_
    · have h := R.projected_subset_iff.mp hr
      rwa [R.repColumn_shore] at h
    · have h := R.projected_subset_iff.mp ht
      rwa [R.repColumn_shore] at h
  · exact fun j => R.projected_nonempty _
  · exact R.rank_inj
  · exact (R.mem_projected _ _).mpr ((R.repColumn_shore r).symm ▸ hv)
  · exact (R.mem_projected _ _).mpr ((R.repColumn_shore s).symm ▸ hw)

end RepresentativeRanks
end WeightedECSS.Frontier
